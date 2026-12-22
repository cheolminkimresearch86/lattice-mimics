#!/usr/bin/env bash
# Adapted from Cheolmin Kim W17 independent-terminals.sh and raw_kernel.sh.
# Each verifier reads the identical uncompressed file.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LEAN_NUM_THREADS=1
base="$(cd "$(dirname "$0")/.." && pwd)"
out="$(cd "$1" && pwd)"
file="$out/terms.ndjson"
test -s "$file"
cd "$base"
python3 - "$file" "$out" "$2" <<'PY'
import hashlib,json,shutil,sys
p,out,cmd=sys.argv[1:]
name={'nanoda':'nanoda_bin','conron':'con-ron','leanchecker':'leanchecker','inventory':'leanexport'}[cmd]
with open(shutil.which(name),'rb') as f:
    if hashlib.file_digest(f,'sha256').hexdigest()!=json.load(open('lock.json'))['tools'][name]['sha256']:
        raise SystemExit('Wrong binary '+name)
if cmd=='nanoda':
    json.dump(dict(export_file_path=p,permitted_axioms=['propext','Classical.choice','Quot.sound'],
         unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
         print_success_message=True,pp_to_stdout=True,print_axioms=True),open(out+'/nanoda.json','w'))
PY
{
  sha256sum "$file" | cut -d' ' -f1
  echo "CHECK $2"
  case "$2" in
    inventory) python3 checks/export_inventory.py "$file" "$out/inventory";;
    leanchecker) leanchecker --from-export "$file";;
    nanoda) nanoda_bin "$out/nanoda.json";;
    conron) con-ron --jobs=2 --verified "$file";;
    *) exit 2;;
  esac
  echo "PASS $2 exit=0"
} >"$out/logs/$2.log" 2>&1
tail -3 "$out/logs/$2.log"
