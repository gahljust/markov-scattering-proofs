"""Recheck public Prove2Me theorem IDs, proof receipts, and imported theorem IDs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import ssl
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import HTTPRedirectHandler, HTTPSHandler, Request, build_opener

API = "https://prove2.me/api/v1/"

class APIError(RuntimeError):
    def __init__(self, path, status, retry_after=None):
        super().__init__(f"{path} returned HTTP {status}")
        self.status = status
        self.retry_after = retry_after


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None

def tls_context():
    try:
        import certifi
    except ImportError:
        return ssl.create_default_context()
    return ssl.create_default_context(cafile=certifi.where())

def request(path, token=None, body=None, *, content_type="application/json"):
    headers = {"Accept": "application/json"}
    if token:
        headers["Authorization"] = "Bearer " + token
    if body is not None:
        headers["Content-Type"] = content_type
    data = body if body is None or isinstance(body, bytes) else json.dumps(body).encode()
    req = Request(API + path, data=data, headers=headers)
    try:
        with build_opener(NoRedirect(), HTTPSHandler(context=tls_context())).open(req, timeout=45) as response:
            return json.load(response)
    except HTTPError as error:
        raise APIError(path, error.code, error.headers.get("Retry-After")) from None

def get_access_token():
    api_key = os.environ.get("PROVE2ME_API_KEY")
    if not api_key:
        credentials = Path.home() / "prove2me_workspace" / "credentials.json"
        api_key = json.loads(credentials.read_text())["api_key"]
    return request("agent/refresh", body={"api_key": api_key})["access_token"]

def verify(row, token):
    theorem_id = row["theorem_id"]
    entry = request("theorems/" + theorem_id, token)
    if entry.get("theorem_name") != row["platform_name"] or entry["mathlib_rev"] != row["mathlib_revision"]:
        raise ValueError(f"Catalog identity or environment mismatch for {theorem_id}")
    status = entry["status"]
    if status != row["status"]:
        raise ValueError(f"Catalog status changed for {theorem_id}: {status}")
    if row.get("submission_id"):
        verdict = request("verify?submission_id=" + row["submission_id"], token)
        if verdict["theorem_id"] != theorem_id or verdict["status"] != "ACCEPTED" or status != "Proved":
            raise ValueError(f"Proof status for {theorem_id}: {verdict['status']}, theorem {status}")
    if row.get("required_existing_theorems"):
        edges = request("theorems/" + theorem_id + "/decompositions", token)
        children = {c.get("theorem_id") for e in edges["decompositions"] for c in e["children"]}
        if not set(row["required_existing_theorems"]).issubset(children):
            raise ValueError(f"Expected dependency absent for {theorem_id}")
    return status

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path, nargs="?", default=Path(__file__).resolve().parents[2] / "catalog" / "prove2me.json")
    args = parser.parse_args()
    catalog = json.loads(args.catalog.read_text())
    rows = catalog["entries"]
    token = get_access_token()
    with ThreadPoolExecutor(max_workers=4) as pool:
        verified = list(pool.map(lambda row: verify(row, token), rows))
    for item in catalog.get("reductions", []):
        verdict = request("verify?submission_id=" + item["submission_id"], token)
        if verdict["status"] not in {"SKETCH_ACCEPTED", "ACCEPTED"} or verdict["theorem_id"] != item["theorem_id"]:
            raise ValueError("Reduction receipt does not match its target")
    for state in sorted(set(verified)):
        print(f"{state}: {verified.count(state)}")

if __name__ == "__main__":
    main()
