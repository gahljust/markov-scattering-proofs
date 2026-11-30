# Original archive submission queue

`prepare_archive.py seed` indexes the pinned original Lean declarations and signals the local preparation worker. It preserves earlier decisions on restart. The worker verifies source hashes, replays proofs against available hosted definitions, checks the resulting type and axioms, and passes successful entries to `proof_queue.py`. The sender batches available independent statements, submits proofs by theorem ID and records the server’s verdict. The two macOS agents watch nonempty work directories and exit when their work is exhausted.

To read the preparation counts from this checkout, run:

```sh
python3 -B tools/prove2me/prepare_archive.py --area ../markov-scattering/contributions/prove2me status
```

The same area holds `submission-queue/preparation/backlog.sqlite3` with one row per original declaration, `submission-queue/preparation/review.tsv` with preparation issues, `submission-queue/review/` with rejected or ambiguous submissions and `release-receipts/` with platform IDs. A queued item becomes accepted only when it has a matching proof receipt. `retry-preparation` and `retry-ports` revisit their respective preparation outcomes after the underlying issue has been repaired. The sender preserves uncertain POSTs for reconciliation instead of posting them again.

The preparation worker uses a pinned Lean 4.33.1 toolchain (`ARCHIVE_LEAN_BIN`), its Mathlib checkout (`ARCHIVE_LAKE_PROJECT`) and compatible archived module objects (`ARCHIVE_BUILD_ROOT`). Public sources point at the original archived revision. Both the candidate list and admissible source links are restricted to that archive. Mission proposals are managed separately.
