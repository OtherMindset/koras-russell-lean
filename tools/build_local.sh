#!/bin/bash
# Compile the repo's Lean files with `lean -o`, one at a time, against the Mathlib oleans in /opt/mathlib
# (Lean 4.35.0 in /opt/lean435).  No Lake.  Output goes to .lake-local/ (git-ignored).
#
# usage: tools/build_local.sh [Module ...]
#   Module = e.g. AMS.Final, Cert.KRFinal, Coord.CoordLemma (the part after `KorasRussell.`).
#   With no argument every file is built.  The given modules are built together with everything
#   they import inside this repo, in dependency order (manifest.json lists the files in that order).
#
# - Posted files that say `import Mathlib` (Coord.KorasIdentities, Coord.CertExample) are compiled from a
#   copy in .lake-local/src with a short list of targeted imports instead; the repo file is not changed.
# - A file whose Mathlib imports are not built in /opt/mathlib (the Complex-analysis ones, i.e. Cert.KRTools
#   and everything above it, and Coord.CertExample) is reported SKIP, not built.
# - Every `lean` call runs under `flock /home/claude/s5/ams/lean.lock` (one compile at a time).
# Results: .lake-local/results.txt (one line per file), per-file logs in .lake-local/logs/.
set -u
REPO=$(cd "$(dirname "$0")/.." && pwd)
ML=/opt/mathlib/.lake
LOCAL=$REPO/.lake-local
export PATH=/opt/lean435/bin:$PATH
export LEAN_PATH=$ML/packages/Cli/.lake/build/lib/lean:$ML/packages/batteries/.lake/build/lib/lean:$ML/packages/Qq/.lake/build/lib/lean:$ML/packages/aesop/.lake/build/lib/lean:$ML/packages/proofwidgets/.lake/build/lib/lean:$ML/packages/importGraph/.lake/build/lib/lean:$ML/packages/LeanSearchClient/.lake/build/lib/lean:$ML/packages/plausible/.lake/build/lib/lean:$ML/build/lib/lean:/opt/lean435/lib/lean:$LOCAL/lib
LOCK=/home/claude/s5/ams/lean.lock
MATHLIB_OLEANS=$ML/build/lib/lean
mkdir -p "$LOCAL/src" "$LOCAL/lib" "$LOCAL/logs"
: > "$LOCAL/results.txt"

# targeted imports for the files posted with `import Mathlib`
TARGETED_KorasRussell_Coord_KorasIdentities='import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith'

# build list: modules in dependency order, restricted to the closure of the arguments
LIST=$(python3 - "$REPO" "$@" <<'PY'
import json, sys
repo, want = sys.argv[1], sys.argv[2:]
files = json.load(open(repo + '/manifest.json'))['files']
by = {f['module']: f for f in files}
if want:
    need = set()
    def add(m):
        if m in need: return
        need.add(m)
        for d in by[m]['imports_in_repo']: add(d)
    for w in want:
        add(w if w.startswith('KorasRussell.') else 'KorasRussell.' + w)
else:
    need = set(by)
for f in files:
    if f['module'] in need:
        print(f['module'], f['path'])
PY
)

declare -A STATUS
total_s=0
while read -r mod path; do
  [ -z "$mod" ] && continue
  rel=${mod//./\/}
  src=$LOCAL/src/$rel.lean
  out=$LOCAL/lib/$rel.olean
  mkdir -p "$(dirname "$src")" "$(dirname "$out")"
  cp "$REPO/$path" "$src"
  v=TARGETED_${mod//./_}
  if grep -qx 'import Mathlib' "$src"; then
    if [ -n "${!v:-}" ]; then
      python3 - "$src" "${!v}" <<'PY'
import sys
p, imps = sys.argv[1], sys.argv[2]
s = open(p, encoding='utf-8').read().replace('import Mathlib\n', imps + '\n', 1)
open(p, 'w', encoding='utf-8').write(s)
PY
    else
      echo "$mod SKIP (posted with 'import Mathlib'; the full Mathlib is not built here)" | tee -a "$LOCAL/results.txt"; STATUS[$mod]=skip; continue
    fi
  fi
  # every Mathlib import must be built; every repo import must have compiled
  missing=$(grep -E '^import ' "$src" | sed 's/^import //' | while read -r i; do
    case "$i" in
      Mathlib*|Batteries*|Lean*|Init*|Std*|Aesop*|Qq*) [ -f "$MATHLIB_OLEANS/${i//./\/}.olean" ] || [ -f "/opt/lean435/lib/lean/${i//./\/}.olean" ] || echo "$i";;
      KorasRussell.*) [ "${STATUS[$i]:-}" = ok ] || echo "$i";;
    esac
  done | tr '\n' ' ')
  if [ -n "$missing" ]; then
    echo "$mod SKIP (not built here: $missing)" | tee -a "$LOCAL/results.txt"; STATUS[$mod]=skip; continue
  fi
  s=$(date +%s.%N)
  flock "$LOCK" lean --root="$LOCAL/src" -o "$out" "$src" < /dev/null > "$LOCAL/logs/$mod.txt" 2>&1
  rc=$?
  e=$(date +%s.%N)
  secs=$(echo "$e - $s" | bc)
  nerr=$(grep -c ': error' "$LOCAL/logs/$mod.txt")
  if [ $rc -eq 0 ]; then STATUS[$mod]=ok; else STATUS[$mod]=fail; fi
  echo "$mod rc=$rc errors=$nerr secs=$secs ${STATUS[$mod]}" | tee -a "$LOCAL/results.txt"
done <<< "$LIST"
echo "ok: $(grep -c ' ok$' "$LOCAL/results.txt")  failed: $(grep -c ' fail$' "$LOCAL/results.txt")  skipped: $(grep -c ' SKIP' "$LOCAL/results.txt")"
