"""Publish a kernel-checked original definition needed by a queued archive theorem."""
import hashlib
import json
import re
from urllib.parse import urlencode

from proof_queue import ARCHIVE, digest, read, write
from submit_checked import MATHLIB, PENDING
from verify_catalog import APIError, get_access_token, request


class WaitingForInterface(RuntimeError):
    pass


def publish_interface(store, porter, dependency, for_theorem):
    checked = porter.prepare_interface(dependency, for_theorem=for_theorem)
    name = checked['definition_name']
    text = checked['definition']
    doc = ' '.join((checked.get('docstring') or '').split())
    source = ARCHIVE.fullmatch(checked['source'])
    if not source or not re.fullmatch(r'MarkovScattering_ArchiveInterface_\w+', name):
        raise ValueError('Unsupported archive definition path or name: ' + dependency)
    fingerprint = store.db.execute('SELECT candidate FROM items WHERE json_extract(candidate,\'$.source\')=? LIMIT 1', (source[1],)).fetchone()
    if not fingerprint:
        raise ValueError('Definition source is outside the original inventory: ' + dependency)
    if json.loads(fingerprint[0])['source_sha256'] != checked['source_sha256']:
        raise ValueError('Definition source differs from the pinned archive: ' + dependency)
    if not doc or re.search(r'(?im)^\s*(?:(?:private|protected)\s+)?(?:lemma|theorem|axiom|example)\b', text):
        raise ValueError('Definition needs separate metadata or supporting theorem review: ' + dependency)
    leaf = dependency.rsplit('.', 1)[-1]
    title = re.sub(r'(?<=[a-z0-9])(?=[A-Z])',' ',leaf).replace('_',' ')
    row = {'definition_name':name, 'definition':text,'definition_title':title[:1].upper()+title[1:],
           'natural_language_statement':doc,'source':checked['source']}
    key = hashlib.sha256(name.encode()).hexdigest()[:24]
    release = store.area / f'archive-def-{key}-release'
    release.mkdir(exist_ok=True)
    write(release/'payloads.json', {'mathlib_revision':MATHLIB,'definitions':[row],'problems':[]})
    dest = store.queue.receipts / (name+'.json')
    receipt = read(dest) or {'name':name, 'payload_sha256':digest(row)}
    if receipt.get('payload_sha256') != digest(row) or receipt.get('posting'):
        raise ValueError('Definition payload or interrupted POST requires reconciliation: ' + name)
    if receipt.get('publication_status') == 'PUBLISHED':
        porter.load_bundles()
        return
    if receipt.get('error'):
        raise ValueError('Previously refused definition: ' + str(receipt['error']))
    token = get_access_token()
    if not receipt.get('job_id'):
        for params in ({'definition_name':name}, {'q':leaf}):
            hits = request('definitions?' + urlencode({**params,'view':'compact','env':MATHLIB,'limit':30}), token)['definitions']
            if any(r.get('definition_name') == name or r.get('definition_title','').casefold() == row['definition_title'].casefold() for r in hits):
                raise ValueError('Existing public definition needs a source match: ' + dependency)
        used = sum(request('publish-jobs?' + urlencode({'status':s,'limit':1}),token)['total'] for s in ('PENDING','COMPILING'))
        if used >= 100:
            raise WaitingForInterface('Prove2Me publication capacity is full')
        receipt['posting'] = 'submit-definition'
        write(dest, receipt)
        try:
            reply = request('submit-definition',token,{**row,'env':MATHLIB,'tags':['markov-scattering']})
        except APIError as exc:
            if exc.status in (401,429):
                receipt['posting'] = None
                write(dest, receipt)
                raise
            receipt['error'] = str(exc)
            write(dest, receipt)
            raise ValueError('Definition submission needs review: ' + str(exc)) from exc
        receipt.update(job_id=reply['job_id'],posting=None)
        write(dest, receipt)
    job = request('publish-jobs/'+receipt['job_id'],token)
    receipt['publication_status'] = job['status']
    if job['status'] in PENDING:
        write(dest, receipt)
        raise WaitingForInterface('Waiting for definition publication: '+name)
    if job['status'] != 'PUBLISHED' or job.get('theorem_name', name) != name:
        receipt['error'] = job.get('error_message') or job['status']
        write(dest, receipt)
        raise ValueError('Definition failed verification: '+str(receipt['error']))
    receipt['theorem_id'] = job.get('theorem_id') or job['definition_id']
    write(dest, receipt)
    porter.load_bundles()
