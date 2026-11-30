"""Publish one checked theorem from a release bundle and persist its server receipts."""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import re
import time
from urllib.parse import urlencode
from uuid import uuid4

from verify_catalog import get_access_token, request

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PENDING = {"PENDING", "COMPILING", "RUNNING", "VERIFYING"}


def poll(path, token):
    while True:
        result = request(path, token)
        if result["status"] not in PENDING:
            return result
        time.sleep(8)


def proof_upload(row, theorem_id):
    boundary = uuid4().hex
    parts = []
    for key, value in {"theorem_id": theorem_id, "proof_type": "prove",
                       "explanation": row["explanation"]}.items():
        parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{key}"\r\n\r\n{value}\r\n')
    parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="solution.lean"\r\n')
    parts.append('Content-Type: text/plain; charset=utf-8\r\n\r\n' + row["solution"] + f'\r\n--{boundary}--\r\n')
    return "".join(parts).encode(), f"multipart/form-data; boundary={boundary}"


def publish(row, path, env):
    name = row["theorem_name"]
    token = get_access_token()
    receipt = json.loads(path.read_text()) if path.exists() else {"name": name}

    def save(**fields):
        receipt.update(fields)
        tmp = path.with_suffix(".writing")
        tmp.write_text(json.dumps(receipt, indent=2) + "\n")
        tmp.replace(path)

    digest = hashlib.sha256(json.dumps(row, sort_keys=True).encode()).hexdigest()
    if receipt.get("payload_sha256", digest) != digest:
        raise ValueError("Bundle changed since submission. Reconcile it with the saved receipt.")
    if receipt.get("posting"):
        raise RuntimeError(f"An earlier {receipt['posting']} POST has no recorded response. Reconcile the server job before retrying.")
    if "job_id" not in receipt and "theorem_id" not in receipt:
        query = urlencode({"theorem_name": name, "env": env, "view": "compact"})
        matches = request("theorems?" + query, token)["theorems"]
        if any(hit["theorem_name"] == name for hit in matches):
            raise ValueError("The name already exists. Use the original theorem ID and check its statement.")
        body = {k: row[k] for k in ("theorem_name", "theorem_title", "natural_language_statement",
                                     "preamble", "formal_statement", "source")}
        save(posting="submit-problem", payload_sha256=digest)
        result = request("submit-problem", token, {**body, "env": env, "tags": ["markov-scattering"]})
        if isinstance(result, list):
            result = result[0]
        elif "jobs" in result:
            result = result["jobs"][0]
        save(job_id=result["job_id"], posting=None)
    if "theorem_id" not in receipt:
        job = poll("publish-jobs/" + receipt["job_id"], token)
        save(publication_status=job["status"])
        if job["status"] != "PUBLISHED":
            save(error=job.get("error_message", ""))
            raise RuntimeError(f"Publication ended with {job['status']}. See the receipt.")
        save(theorem_id=job["theorem_id"])
    tid = receipt["theorem_id"]
    target = request("theorems/" + tid, token)
    if target["theorem_name"] != name or target["mathlib_rev"] != env:
        raise ValueError("The live theorem or Lean environment differs from the release.")
    if "submission_id" not in receipt:
        if target["status"] != "Open":
            raise RuntimeError(f"Target status is {target['status']}. Verify the existing proof before submitting.")
        data, mime = proof_upload(row, tid)
        save(posting="verify")
        result = request("verify", token, data, content_type=mime)
        save(submission_id=result["submission_id"], posting=None)
    verdict = poll("verify?submission_id=" + receipt["submission_id"], token)
    if verdict.get("theorem_id") != tid:
        raise ValueError("The proof receipt points to a different theorem.")
    save(proof_status=verdict["status"])
    if verdict["status"] != "ACCEPTED":
        save(error=verdict.get("error_message", ""))
        raise RuntimeError(f"Proof status {verdict['status']}. See the receipt.")
    print(f"ACCEPTED https://prove2.me/theorems/{tid}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("theorem")
    parser.add_argument("--receipts", required=True, type=Path)
    args = parser.parse_args()
    if not re.fullmatch(r"[\w.']+", args.theorem):
        parser.error("Expected a qualified Lean theorem name")
    bundle = json.loads(args.bundle.read_text())
    rows = [row for row in bundle["problems"] if row["theorem_name"] == args.theorem]
    if len(rows) != 1 or not rows[0].get("solution"):
        parser.error("Select exactly one checked solution in the bundle")
    args.receipts.mkdir(parents=True, exist_ok=True)
    path = args.receipts / (args.theorem + ".json")
    with path.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        publish(rows[0], path, bundle.get("mathlib_revision", MATHLIB))


if __name__ == "__main__":
    main()
