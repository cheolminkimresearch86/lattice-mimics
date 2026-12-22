#!/usr/bin/env bash
# Run from the checkout with lake env bash scripts/recheck.sh after building.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
export LEAN_NUM_THREADS=1
python3 scripts/verify.py
out="$PWD/.recheck"
mkdir "$out"
mkdir "$out/logs"
for x in Reader15 Apply15;do
 lean -j1 -s65536 "checks/$x.lean" >"$out/logs/$x.log" 2>&1
 cmp "$out/logs/$x.log" "verification/logs/$x.log"
done
python3 checks/controls15.py >"$out/logs/controls.log"
mapfile -t modules < checks/modules.txt
mapfile -t roots < checks/roots.txt
lean -j1 -s65536 --run checks/Replay436.lean "${modules[@]}" >"$out/logs/replay.log"
grep 'skipped=0 ' "$out/logs/replay.log"
grep '^KERNEL REPLAY PASS safe=8485 theorems=6945 modules=685$' "$out/logs/replay.log"
diff <(grep '^ALREADY_IDENTICAL ' verification/logs/Replay.log | sort) <(grep '^ALREADY_IDENTICAL ' "$out/logs/replay.log" | sort)
leanexport "${modules[@]}" -- "${roots[@]}" >"$out/terms.ndjson"
(cd "$out"; sha256sum terms.ndjson >STREAM.sha256)
for tool in leanchecker nanoda conron;do bash checks/check_stream.sh "$out" "$tool";done
python3 checks/export_inventory.py "$out/terms.ndjson" "$out/inventory"
python3 checks/rawroots55.py "$out/terms.ndjson" "$out/inventory" "$out/records.json" >"$out/logs/raw.log"
python3 checks/closure55.py "$out"
cmp verification/STREAM.sha256 "$out/STREAM.sha256"
cmp verification/records.json "$out/records.json"
cmp verification/inventory/roots.tsv "$out/inventory/roots.tsv"
cmp <(gzip -dc verification/inventory/declarations.tsv.gz) "$out/inventory/declarations.tsv"
echo "PASS matching stream and inventory"
