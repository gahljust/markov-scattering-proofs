"""Consume the original Lean manifest once and hand verified rows to the event-driven sender."""
import argparse
import csv
import fcntl
import gzip
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import time
import subprocess
from urllib.error import URLError
from urllib.parse import urlencode

from archive_interfaces import WaitingForInterface, publish_interface
from proof_queue import Queue, digest, read, write
from submit_checked import MATHLIB
from verify_catalog import APIError, get_access_token, request

REPO = Path(__file__).resolve().parents[2]
ARCHIVE_COMMIT = '18240441a036a321cbd5009628ec1ff3f990ac4f'
SOURCE_BASE = f'https://github.com/gahljust/markov-scattering-proofs/blob/{ARCHIVE_COMMIT}/original-lean-4.24/'
MANIFEST = REPO / 'catalog/mission-candidates.tsv.gz'
FIRST_MODULES = ('SpacetimeCycle', 'BeamNormalAsymmetry', 'PositiveReturnCertificate',
                 'ParticleSpecies', 'WordGeometry', 'FiniteReturn', 'TraceKernel')


def statement_key(row):
    # Keep all imports, variables, whitespace inside literals, and namespace commands.
    # Only the theorem's own name is interchangeable for this conservative check.
    name = row.get('theorem_name', '')
    statement = row.get('formal_statement', '')
    header = re.search(r'\btheorem\s+' + re.escape(name) +
                       r'(?=[\s:(\[{])', statement)
    if not header:
        return None
    return (row.get('preamble', '').strip(), (statement[:header.start()] + 'theorem _' + statement[header.end():]).strip())


class Backlog:
    def __init__(self, area):
        self.area = area.resolve()
        self.queue = Queue(self.area)
        self.root = self.queue.work.parent / 'preparation'
        self.trigger = self.root / 'requests' / 'archive'
        self.trigger.parent.mkdir(parents=True, exist_ok=True)
        self.db = sqlite3.connect(self.root / 'backlog.sqlite3', timeout=60)
        self.db.row_factory = sqlite3.Row
        self.db.execute('PRAGMA journal_mode=WAL')
        self.db.execute('''CREATE TABLE IF NOT EXISTS items (
            name TEXT PRIMARY KEY, candidate TEXT NOT NULL, compatibility TEXT NOT NULL,
            compiler_note TEXT NOT NULL, priority INTEGER NOT NULL, phase TEXT NOT NULL,
            reason TEXT NOT NULL DEFAULT '', attempts INTEGER NOT NULL DEFAULT 0)''')
        columns = {row[1] for row in self.db.execute('PRAGMA table_info(items)')}
        if 'eligible_after' not in columns:
            self.db.execute('ALTER TABLE items ADD COLUMN eligible_after REAL NOT NULL DEFAULT 0')
        self.db.execute('CREATE INDEX IF NOT EXISTS priority ON items(phase, priority, name)')

    def seed(self):
        catalog = read(REPO / 'catalog/prove2me.json')['entries']
        accepted = {r['platform_name']
                    for r in catalog if r.get('submission_id')}
        with (REPO / 'catalog/compatibility-4331.tsv').open() as f:
            compatibility = {r['module']: r for r in csv.DictReader(f, delimiter='\t')}
        with gzip.open(MANIFEST, 'rt') as f, self.db:
            for r in csv.DictReader(f, delimiter='\t'):
                name = r['declaration']
                module = r['module'].split('.')[-1]
                comp = compatibility[r['module']]
                preferred = FIRST_MODULES.index(
                    module) if module in FIRST_MODULES else 20
                priority = (preferred * 100000 + int(r['topological_rank']) * 1000
                            + int(r['start_line']))
                if comp['status'] != 'pass':
                    priority += 10000000
                receipt = read(self.queue.receipts / (name + '.json'))
                phase = 'accepted' if name in accepted or receipt.get(
                    'proof_status') == 'ACCEPTED' else 'ready_to_prepare'
                self.db.execute('INSERT OR IGNORE INTO items (name,candidate,compatibility,compiler_note,priority,phase) VALUES (?,?,?,?,?,?)',
                                (name, json.dumps(r), comp['status'], comp['first_actionable_error'], priority, phase))
        self.trigger.touch()

    def set(self, name, phase, reason=''):
        with self.db:
            self.db.execute(
                'UPDATE items SET phase=?, reason=?, eligible_after=? WHERE name=?',
                (phase, reason, time.time() + 30 if phase == 'waiting_interface' else 0, name))

    def reconcile(self):
        for row in self.db.execute("SELECT name FROM items WHERE phase='queued'").fetchall():
            name = row['name']
            review = read(self.queue.review / (name + '.json'))
            receipt = read(self.queue.receipts / (name + '.json'))
            if receipt.get('proof_status') == 'ACCEPTED':
                self.set(name, 'accepted', receipt.get('theorem_id', ''))
            elif review:
                self.set(name, 'submission_review', review['reason'])

    def stats(self):
        self.reconcile()
        return dict(self.db.execute('SELECT phase,count(*) FROM items GROUP BY phase'))

    def export_review(self):
        path = self.root / 'review.tsv'
        with path.with_suffix('.writing').open('w') as f:
            w = csv.writer(f, delimiter='\t')
            w.writerow(('theorem', 'stage', 'reason'))
            w.writerows(self.db.execute(
                "SELECT name,phase,reason FROM items WHERE phase IN ('preparation_review','submission_review','module_port') ORDER BY name"))
        path.with_suffix('.writing').replace(path)

    def retry(self, phase):
        with self.db:
            self.db.execute(
                "UPDATE items SET phase='ready_to_prepare',reason='' WHERE phase=?", (phase,))
        self.trigger.touch()


class Matches:
    def __init__(self, area):
        self.known = {}
        self.token = None
        self.refresh_at = 0
        accepted = {r['platform_name'] for r in read(
            REPO / 'catalog/prove2me.json')['entries'] if r.get('submission_id')}
        for path in area.glob('*-release/payloads.json'):
            for row in read(path).get('problems', []):
                k = statement_key(row)
                if k and row['theorem_name'] in accepted:
                    self.known[k] = row['theorem_name']

    def find(self, row):
        key = statement_key(row)
        if key and key in self.known:
            return 'Existing or queued equivalent statement: ' + self.known[key]
        if time.monotonic() >= self.refresh_at:
            self.token = get_access_token()
            self.refresh_at = time.monotonic() + 600
        title = row['theorem_title']
        q = urlencode({'q': ' '.join(title[:48].split()[:6]), 'env': MATHLIB,
                      'view': 'compact', 'limit': 20})
        hits = request('theorems?' + q, self.token)['theorems']
        for hit in hits:
            if hit['theorem_name'] == row['theorem_name'] or hit.get('theorem_title', '').casefold() == title.casefold():
                return 'Existing platform candidate; compare and reuse: ' + hit['theorem_name']
        return None

    def remember(self, row):
        key = statement_key(row)
        if key:
            self.known[key] = row['theorem_name']


def prepare(item, store, porter, matches, metadata):
    r = json.loads(item['candidate'])
    name = r['declaration']
    path = REPO / 'original-lean-4.24' / r['source']
    if hashlib.sha256(path.read_bytes()).hexdigest() != r['source_sha256']:
        raise ValueError(
            'Original Lean source differs from the indexed immutable version')
    try:
        prose = metadata(r, REPO)
    except ValueError as exc:
        if 'Mathlib' in str(exc) or 'source coordinate' in str(exc):
            raise
        prose = None
    try:
        compiled = porter.port(r)
    except ValueError as exc:
        missing = re.fullmatch(r"No hosted module for archived dependency ([\w.']+)", str(exc))
        if not missing or not prose:
            raise
        dependency = missing[1]
        if not (node := porter.graph.get(dependency)) or node['kind'] not in {'def', 'inductive', 'opaque'}:
            raise
        publish_interface(store, porter, dependency, name)
        compiled = porter.port(r)
    if prose is None:
        try:
            from archive_math_text import describe
        except ModuleNotFoundError as exc:
            if exc.name != 'archive_math_text':
                raise
            raise ValueError('Prepare a self-contained description for the checked theorem') from exc
        prose = describe(r, REPO, compiled)
    if compiled['theorem_name'] != name:
        raise ValueError('Validated declaration name differs from manifest')
    row = {field: compiled[field] for field in ('theorem_name', 'preamble', 'formal_statement', 'solution', 'requires')}
    row.update(prose)
    row['source'] = f"{SOURCE_BASE}{r['source']}#L{r['selection_start_line']}-L{r['end_line']}"
    if existing := matches.find(row):
        store.set(name, 'preparation_review', existing)
        return
    # Each candidate has its own checked bundle, including when different namespaces
    # use the same short declaration name. Sender retries reuse the exact same bytes.
    release_id = hashlib.sha256(name.encode()).hexdigest()[:24]
    release = store.area / f'archive-{release_id}-release'
    release.mkdir(exist_ok=True)
    bundle = release / 'payloads.json'
    write(bundle, {'mathlib_revision': MATHLIB, 'problems': [row]})
    (release / (name.rsplit('.', 1)[-1] +
     '.checked')).write_text(digest(row)+'\n')
    store.queue.enqueue(bundle, MANIFEST)
    matches.remember(row)
    store.set(name, 'queued')


def run(store):
    from archive_port import Porter
    from archive_metadata import metadata
    with (store.root/'prepare.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not store.trigger.exists():
            return
        porter = Porter(REPO, store.area, store.root/'lean-cache')
        matches = Matches(store.area)
        store.reconcile()
        with store.db:
            store.db.execute(
                "UPDATE items SET phase='ready_to_prepare' WHERE phase='checking'")
        processed = 0
        while True:
            with store.db:
                store.db.execute("UPDATE items SET phase='ready_to_prepare' WHERE phase='waiting_interface' AND eligible_after <= ?", (time.time(),))
            item = store.db.execute("SELECT * FROM items WHERE phase='ready_to_prepare' ORDER BY priority,name LIMIT 1").fetchone()
            if item is None:
                if store.db.execute("SELECT 1 FROM items WHERE phase='waiting_interface' LIMIT 1").fetchone():
                    time.sleep(15)
                    continue
                break
            name = item['name']
            receipt = read(store.queue.receipts/(name+'.json'))
            if receipt.get('proof_status') == 'ACCEPTED':
                store.set(name, 'accepted', receipt.get('theorem_id', ''))
                continue
            if (store.queue.work/(name+'.json')).exists() or (store.queue.review/(name+'.json')).exists():
                store.set(name, 'queued')
                continue
            with store.db:
                store.db.execute(
                    "UPDATE items SET phase='checking',attempts=attempts+1 WHERE name=?", (name,))
            try:
                prepare(item, store, porter, matches, metadata)
            except WaitingForInterface as exc:
                store.set(name, 'waiting_interface', str(exc))
            except APIError as exc:
                if exc.status in (400, 404, 409, 410, 422):
                    store.set(name, 'preparation_review', 'Platform read or validation rejected: ' + str(exc))
                else:
                    store.set(name, 'ready_to_prepare', str(exc))
                    raise
            except (URLError, ConnectionError, TimeoutError) as exc:
                # Network failures on the catalog read must not discard a local proof.
                store.set(name, 'ready_to_prepare', str(exc))
                raise
            except ValueError as exc:
                message = str(exc)
                if item['compatibility'] != 'pass' and 'module object' in message:
                    store.set(name, 'module_port', message + ': ' + item['compiler_note'])
                else:
                    store.set(name, 'preparation_review', message)
            except (RuntimeError, subprocess.SubprocessError) as exc:
                detail = str(exc)
                if item['compatibility'] != 'pass':
                    detail += '\nCompatibility sweep: ' + item['compiler_note']
                store.set(name, 'preparation_review', detail)
            if store.db.execute("SELECT count(*) FROM items WHERE phase='checking'").fetchone()[0]:
                raise RuntimeError(
                    'Missing terminal preparation state: ' + name)
            processed += 1
            if processed % 20 == 0:
                store.reconcile()
                store.export_review()
        store.reconcile()
        store.export_review()
        store.trigger.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--area', type=Path, required=True)
    parser.add_argument('command', choices=[
                        'seed', 'run', 'status', 'retry-preparation','retry-ports'])
    args = parser.parse_args()
    store = Backlog(args.area)
    if args.command == 'seed':
        store.seed()
    elif args.command == 'run':
        run(store)
    elif args.command == 'retry-ports':
        store.retry('module_port')
    elif args.command == 'retry-preparation':
        store.retry('preparation_review')
    print(json.dumps(store.stats(), sort_keys=True))


if __name__ == '__main__':
    main()
