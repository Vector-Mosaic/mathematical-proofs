# Optional independent proof check

On Linux, use Python 3.10 or later and the pinned Lean 4.36.0 distribution
with `leanexport`, `lake`, `leanchecker` and `nanoda_bin`. Lake’s sandbox also
needs `bwrap` and working user namespaces. The Python script uses only the
standard library. Allow several GiB of free temporary disk space and time
for two kernel checks.

Run these commands in `lean/` from a clean checkout. If the build has
already passed and the sources are unchanged, run only the second command.

```sh
sh verify.sh
python3 -I recheck.py
```

The script exports the eleven theorems in `roots.txt` from `Verify` with
their transitive dependencies. It checks the named proof records, prints
a SHA-256 digest, and runs Lean and the independent Rust checker Nanoda on
the same file. Both must accept. The only allowed axioms are `propext`,
`Quot.sound` and `Classical.choice`. Inspect the printed statements and
compare them with the paper. Kernel acceptance establishes the exported
formal statements. It cannot decide whether the definitions capture the
intended mathematics.

Nanoda runs on its main thread to avoid its smaller worker stacks. The
script raises its soft stack limit to 512 MiB if needed. A lower hard
limit must be raised outside the script. If Nanoda is unavailable,
`python3 -I recheck.py --skip-nanoda` checks with Lean alone and explicitly
reports the skipped check.

## Separate export and replay

To keep the export, choose an unused filename. The first command only
creates and inspects the file. For the second command replace `HEX` with
the first command’s 64-digit digest.

```sh
python3 -I recheck.py --export-only proofs.ndjson
python3 -I recheck.py --from-export proofs.ndjson --sha256 HEX
```

The second command needs the pinned tools, this script and its adjacent
`roots.txt`, with no compiled project or mathlib imports. It checks a
private temporary copy. If the export comes from another machine, obtain
the expected digest from a trusted source. A matching digest identifies
the file, without establishing that it came from a particular checkout.
