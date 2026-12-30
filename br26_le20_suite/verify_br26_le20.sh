#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR="$work" CLANG_MODULE_CACHE_PATH="$work/cache"
for x in "18,13,4,6 59" "19,18,5,6 10000" "17,12,3,6 10000" "17,13,4,6 55" "17,11,3,6 51" "16,9,2,6 10000"; do
  python3 verifier.py cert rect20.json --target "${x% *}" --val "${x#* }"
done
for x in triples two rect; do
  "${CXX:-clang++}" -std=c++20 -O3 -march=native "$x.cpp" -o "$work/$x"
  "$work/$x" | sed 's/[[:space:]]*$//' | tee "$work/$x.log"
done
python3 - "$work" <<'PY'
from pathlib import Path
import sys
def lines(name):
    return iter((Path(sys.argv[1]) / (name + '.log')).read_text().splitlines())
def check(ok):
    if not ok:
        sys.exit("Unexpected search result")
s = lines('triples')
for e in range(59, 62):
    for f in range((e - 54)//2 + 1):
        q = e - 54 - 2*f
        t = 18 - f - q
        check(next(s) == f'case {e} f={f} q={q}')
        for d in range((3*t+12)//13, 7):
            v = list(map(int, next(s).split()))
            check(len(v) == 22 and v[:3] == [t,d,0] and v[3+d] == 1 and v[-1] == 0)
check(next(s,None) is None)
check(list(lines('two')) == ['6 0 11840661','7 0 480','8 0 480'])
s = lines('rect')
for e in range(61,58,-1):
    for a in range(2):
        for f in range(4):
            b = e-54+a-2*f
            c = 18-a-b-f
            if b < 0 or 6*b+10*f+3*c+a > 78:
                continue
            check(next(s) == f'case {e} {f} {b} {c} {a}')
            v = next(s).split()
            check(len(v) == 21 and v[:3] == ['0','nodes','1'] and v[-1] == '0')
check(next(s,None) is None)
print("PASS: six flow targets and two exhaustive strategies (three programs)")
PY
