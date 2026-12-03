# Koras-Russell LINW certificates: Lean files (certfiles)

progress: DONE. Compression 1,284,186 -> 1,240,881 rendered chars (-3.4%, certs_small.json in /home/claude/s5/certs; verify.py and
gen_cert.py --check both pass, 483/483). Files below use certs_small.json.

## Layers (63 + 8 + 1 + 1 = 73 .lean files, each with a .card.json)
- KRTools.lean (namespace KRTools): hornerC, hornerPoly, hornerPoly_eval, hornerPoly_degree, exists_root_horner. Imports
  Mathlib.Analysis.Complex.Polynomial.Basic (Complex.exists_root is defined there), Mathlib.Tactic.LinearCombination/NormNum/Ring (all exist in /opt/mathlib).
- KRB01..KRB63 (namespace KRBnn, `import LongTable.KRTools`, `open KRTools`): 483 `crit_<l0>_<l1>` theorems (430 cert + 53 origin) in census
  class order, rendered by gen_cert.theorem; each file <= 23,000 chars after normalisation (NFC, no trailing spaces, blank runs cut, ends trimmed); greedy packing.
- KRAgg1..KRAgg8 (namespace KRAggK, imports `LongTable.P_mx717ciw_pzqgxn` + <= 9 batches): `notCoord_<l0>_<l1>` per class via
  `KorasRussell.LinwCrit.not_isCoord KRBnn.crit_...`; `partK` (chunks `partKa`, `partKb`, ... of <= 25 entries when K has > 25, each with `_length` by rfl and
  `_not_coord`), `partK_length`, `partK_not_coord`. The chunking is because one `exact <91 terms>` hit the 200000-heartbeat limit (KRAgg3 in a first try).
- KRFinal.lean: imports the 8 aggregators; `linwCritReps := KRAgg1.part1 ++ ... ++ KRAgg8.part8`, `linwCritReps_length : ... = 483`,
  `linw_critical_reps_not_coord`. Header states the list's link to the census (classes.py) is not a Lean statement.
- Generators: gen_files.py (writes everything), cards.py, manifest.py, local.py (local copies), compile.sh. layout.json: which classes are in which batch/aggregator.

## Local check (Lean 4.35.0 / Mathlib at /opt/mathlib; Analysis and Data.Complex are not built here)
Local copies in local/LongTable/*.lean: complex numbers replaced by a generic field K with [CharZero K], and `exists_root_horner` takes the fundamental
theorem of algebra for K as a hypothesis `hfta` that is passed through every theorem (the stand-in KRTools; the real KRTools was not compiled, so
`Complex.exists_root` usage is unchecked here). `LongTable.P_mx717ciw_pzqgxn` is the posted CoordLemma.lean copied. Everything else compiles with no errors, warnings or sorry
(compile_results.txt; earlier passes in compile_results_pass1/2.txt, which include the failing first aggregator attempts). One Lean job at a time.
Timing: KRB files 6-30 s each (slowest KRB07, 29.5 s), aggregators 3-5 s, KRFinal 1.5 s, KRTools 1.5 s, CoordLemma 6.7 s.
No sorry/axiom/native_decide/unsafe/implemented_by/extern/run_cmd/#eval in any file (manifest.py asserts it).
Cards of KRB21, KRB23, KRB61, KRB62 trimmed to their first 20 theorems (site limit); full cards kept as *.card.json.full.
