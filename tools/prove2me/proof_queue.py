"""Durable sender for checked proofs from the pinned Markov-scattering archive."""
import argparse
from contextlib import ExitStack
import csv
import fcntl
import gzip
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
import time
from urllib.parse import urlencode

from submit_checked import MATHLIB, PENDING, proof_upload
from verify_catalog import APIError, get_access_token, request

FIELDS = ('theorem_name', 'theorem_title', 'preamble', 'formal_statement', 'natural_language_statement', 'source')
ARCHIVE = re.compile(r'https://github\.com/gahljust/markov-scattering-proofs/blob/[a-f0-9]{40}/original-lean-4\.24/(.+\.lean)#L\d+(?:-L\d+)?')


def read(path):
    return json.loads(path.read_text()) if path.exists() else {}


def write(path, record):
    with tempfile.NamedTemporaryFile('w', dir=path.parent, delete=False) as f:
        json.dump(record, f, ensure_ascii=False, indent=2)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)


def digest(row):
    return hashlib.sha256(json.dumps(row, sort_keys=True).encode()).hexdigest()


class Queue:
    def __init__(self, area):
        self.area = area.resolve()
        self.work = self.area / 'submission-queue' / 'pending'
        self.review = self.work.parent / 'review'
        self.receipts = self.area / 'release-receipts'
        for path in (self.work, self.review, self.receipts):
            path.mkdir(parents=True, exist_ok=True)

    def enqueue(self, bundle, manifest):
        bundle = bundle.resolve()
        rel = bundle.relative_to(self.area)
        if len(rel.parts) != 2 or not rel.parts[0].endswith('-release'):
            raise ValueError('Select a checked archive release bundle')
        with gzip.open(manifest, 'rt') as inp:
            names = {r['declaration']: r['source'] for r in csv.DictReader(inp, delimiter='\t')}
        data = read(bundle)
        if data.get('mathlib_revision', MATHLIB) != MATHLIB:
            raise ValueError('Unsupported Mathlib revision')
        rows = data['problems']
        graph = {p.stem: read(p).get('requires', []) for p in self.work.glob('*.json')}
        graph.update({row['theorem_name']: row.get('requires', []) for row in rows})
        TopologicalSorter(graph).prepare()
        for row in rows:
            name = row['theorem_name']
            source = ARCHIVE.fullmatch(row['source'])
            if not re.fullmatch(r"[\w.']+", name) or not source or names.get(name) != source[1]:
                raise ValueError('Statement is outside the original archive: ' + name)
            marker = bundle.parent / (name.rsplit('.', 1)[-1] + '.checked')
            if marker.read_text().strip() != digest(row):
                raise ValueError('Exact payload needs a matching Lean verification receipt: ' + name)
        for row in rows:
            name = row['theorem_name']
            path = self.work / (name + '.json')
            with (self.receipts / (name + '.lock')).open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                receipt = read(self.receipts / path.name)
                if receipt.get('payload_sha256', digest(row)) != digest(row):
                    raise ValueError('Reconcile changed input for ' + name)
                if receipt.get('proof_status') == 'ACCEPTED' or (self.review / path.name).exists():
                    continue
                if path.exists() and read(path) != row:
                    raise ValueError('Different payload already queued for ' + name)
                if not receipt.get('payload_sha256'):
                    write(self.receipts / path.name, {**receipt, 'name': name, 'payload_sha256': digest(row)})
                if not path.exists():
                    write(path, row)

    def park(self, path, row, receipt, reason):
        write(self.review / path.name, {'reason': reason, 'receipt': receipt, 'payload': row})
        path.unlink(missing_ok=True)

    def step(self, token):
        candidates = []
        for path in sorted(self.work.glob('*.json')):
            with (self.receipts / path.with_suffix('.lock').name).open('a') as lock:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                try:
                    row = read(path)
                    if not row:
                        if path.exists():
                            self.park(path, row, {}, 'Empty queue payload.')
                        continue
                    state = read(self.receipts / path.name)
                    if not isinstance(row, dict) or not isinstance(state, dict) or any(k not in row for k in FIELDS):
                        self.park(path, row, state, 'Invalid queue payload or receipt.')
                    elif state.get('payload_sha256') != digest(row):
                        self.park(path, row, state, 'Missing or mismatched checked payload receipt.')
                    elif state.get('posting'):
                        self.park(path, row, state, 'Unconfirmed POST. Reconcile the recorded action before retrying.')
                    elif state.get('proof_status') == 'ACCEPTED':
                        path.unlink(missing_ok=True)
                    elif state.get('theorem_id') or state.get('job_id'):
                        self.advance(path, row, state, token)
                    else:
                        candidates.append(path)
                except json.JSONDecodeError as exc:
                    self.park(path, {'raw': path.read_text()}, {}, 'Invalid queue or receipt JSON: ' + str(exc))
                except APIError as exc:
                    if exc.status not in (400, 404, 409, 410, 422):
                        raise
                    self.park(path, row, state, str(exc))

        if not candidates:
            return
        used = sum(request('publish-jobs?' + urlencode({'status': s, 'limit': 1}), token)['total']
                   for s in ('PENDING', 'COMPILING'))
        capacity = max(0, 100 - used)
        if not capacity:
            return
        fresh = []
        with ExitStack() as locks:
            for path in candidates:
                if len(fresh) >= capacity:
                    break
                lock = (self.receipts / path.with_suffix('.lock').name).open('a')
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    lock.close()
                    continue
                try:
                    row = read(path)
                    state = read(self.receipts / path.name)
                    if (row and state.get('payload_sha256') == digest(row)
                            and not any(state.get(k) for k in ('posting', 'proof_status', 'theorem_id', 'job_id'))
                            and self.eligible(path, row, state, token)):
                        locks.enter_context(lock)
                        fresh.append((path, row, state))
                        continue
                except json.JSONDecodeError as exc:
                    self.park(path, {'raw': path.read_text()}, {}, 'Invalid queue or receipt JSON: ' + str(exc))
                except APIError as exc:
                    if exc.status not in (400, 404, 409, 410, 422):
                        lock.close()
                        raise
                    self.park(path, row, state, str(exc))
                lock.close()
            if fresh:
                self.batch(fresh, token)

    def eligible(self, path, row, state, token):
        def lookup(name):
            q = urlencode({'theorem_name': name, 'env': MATHLIB, 'view': 'compact'})
            return next((h for h in request('theorems?' + q, token)['theorems'] if h['theorem_name'] == name), {})
        for dep in row.get('requires', []):
            if (self.work / (dep + '.json')).exists():
                return False
            if read(self.receipts / (dep + '.json')).get('proof_status') != 'ACCEPTED' and lookup(dep).get('status') != 'Proved':
                self.park(path, row, state, 'Dependency needs review: ' + dep)
                return False
        match = lookup(row['theorem_name'])
        if match:
            self.park(path, row, state, 'Existing theorem requires a statement match: ' + str(match.get('id')))
            return False
        return True

    def batch(self, items, token):
        if not items:
            return
        jobs = []
        for path, row, state in items:
            state.update(name=row['theorem_name'], payload_sha256=digest(row), posting='submit-problem')
            write(self.receipts / path.name, state)
            jobs.append({**{key: row[key] for key in FIELDS}, 'tags': ['markov-scattering']})
        try:
            reply = request('submit-problem', token, {'env': MATHLIB, 'problems': jobs})
        except APIError as e:
            if e.status in (401, 429):
                for path, _, state in items:
                    state.pop('posting')
                    write(self.receipts / path.name, state)
                raise
            if e.status in (400, 413, 422) and len(items) > 1:
                for path, _, state in items:
                    state.pop('posting')
                    write(self.receipts / path.name, state)
                mid = len(items)//2
                self.batch(items[:mid], token)
                self.batch(items[mid:], token)
                return
            for path, row, state in items:
                self.park(path, row, state, str(e))
            return
        ids = {j['name']: j['job_id'] for j in reply['jobs']}
        for path, row, state in items:
            name = row['theorem_name']
            if name not in ids:
                self.park(path, row, state, 'Missing job ID. Platform response: ' + str(reply.get('errors', [])))
                continue
            state.update(job_id=ids[name], posting=None)
            write(self.receipts / path.name, state)

    def advance(self, path, row, state, token):
        dest = self.receipts / path.name
        if not state.get('theorem_id'):
            job = request('publish-jobs/' + state['job_id'], token)
            if job['status'] in PENDING:
                return
            state['publication_status'] = job['status']
            if job['status'] != 'PUBLISHED':
                state['error'] = job.get('error_message') or job['status']
                write(dest, state)
                self.park(path, row, state, state['error'])
                return
            state['theorem_id'] = job['theorem_id']
            write(dest, state)
        tid = state['theorem_id']
        if not state.get('submission_id'):
            target = request('theorems/' + tid, token)
            if (target['theorem_name'], target['mathlib_rev'], target['status']) != (row['theorem_name'], MATHLIB, 'Open'):
                self.park(path, row, state, 'Existing theorem identity, revision or proof status requires reconciliation.')
                return
            data, mime = proof_upload(row, tid)
            state['posting'] = 'verify'
            write(dest, state)
            try:
                reply = request('verify', token, data, content_type=mime)
            except APIError as e:
                if e.status in (401, 429):
                    state['posting'] = None
                    write(dest, state)
                    raise
                self.park(path, row, state, str(e))
                return
            state.update(submission_id=reply['submission_id'], posting=None)
            write(dest, state)
            return
        verdict = request('verify?submission_id=' + state['submission_id'], token)
        if verdict.get('theorem_id') != tid:
            self.park(path, row, state, 'Receipt theorem ID differs from target.')
            return
        status = verdict['status']
        if status in PENDING:
            return
        state['proof_status'] = status
        if status == 'SKETCH_ACCEPTED':
            state.setdefault('sketch_seen_at', time.time())
            write(dest, state)
            if time.time() - state['sketch_seen_at'] < 300:
                return
        if status == 'ACCEPTED':
            write(dest, state)
            path.unlink()
            return
        state['error'] = verdict.get('error_message') or status
        write(dest, state)
        self.park(path, row, state, state['error'])

    def drain(self):
        with (self.work.parent / 'worker.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            delay = 8
            while any(self.work.glob('*.json')):
                try:
                    self.step(get_access_token())
                    delay = 8
                except (APIError, OSError) as exc:
                    delay = min(300, delay * 2)
                    if isinstance(exc, APIError) and str(exc.retry_after or '').isdigit():
                        delay = max(delay, int(exc.retry_after))
                    print(f'Retrying after {type(exc).__name__} in {delay}s', flush=True)
                if any(self.work.glob('*.json')):
                    time.sleep(delay)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--area', type=Path, required=True)
    commands = parser.add_subparsers(dest='action', required=True)
    put = commands.add_parser('enqueue')
    put.add_argument('bundle', type=Path)
    put.add_argument('--manifest', type=Path, default=Path(__file__).resolve().parents[2] / 'catalog/mission-candidates.tsv.gz')
    commands.add_parser('drain')
    commands.add_parser('status')
    args = parser.parse_args()
    q = Queue(args.area)
    if args.action == 'enqueue':
        q.enqueue(args.bundle, args.manifest)
    elif args.action == 'drain':
        q.drain()
    if args.action != 'drain':
        print(f'Pending: {len(list(q.work.glob("*.json")))}; review: {len(list(q.review.glob("*.json")))}')

if __name__ == '__main__':
    main()
