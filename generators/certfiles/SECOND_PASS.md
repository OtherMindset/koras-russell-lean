# Second pass (Sonnet 5.5) on the certificate files

Result: nothing blocks posting. No Lean file was changed. Card wording fixed in 10 cards (.bak kept).

1. KRTools.lean: tools identical (text-compared) to CertExample.lean from "Horner form" to the last theorem. All 4 imports exist under /opt/mathlib/Mathlib;
   Complex.exists_root is at Analysis/Complex/Polynomial/Basic.lean:37 inside `namespace Complex`. Not compiled for real here (notes say local stand-in only); the code equals CertExample's.
2. Batches: all 63 files parsed. 483 theorems (430 cert + 53 origin), one per critical class, no duplicates, none noncritical; for every one: name = crit_<l0>_<l1>, docstring key/kind/l0/l1 match
   certs_small.json, statement literals = LinwCrit shape for that l0, l1 (0 mismatches). Beyond what was asked: Horner data P and all six witnesses and six Q coefficients of every cert theorem,
   re-expanded by script, equal the certs_small.json records (0 mismatches); origin w0 matches. KRB01/07/59 read through (structure, imports, namespace, end).
   Each batch: imports only LongTable.KRTools, namespace = file, `open KRTools`, ends with `end KRBnn`.
3. Aggregators: each notCoord ![l0] ![l1] = literals of the cited batch theorem (and the batch is imported); each partK chunk list = exactly its notCoord reps, in the order of its `exact` proof;
   chunk lengths and partK_length (54, 66, 67, 55, 43, 70, 53, 75) agree with list sizes; union = 483 distinct = the critical set of certs_small.json; 0 of the 45 noncritical.
4. KRFinal: list is part1 ++ ... ++ part8; 54+66+67+55+43+70+53+75 = 483, so linwCritReps_length (by simp with the part lengths) is consistent with the actual list.
   Its docstring correctly says the link to the census is not a Lean statement.
5. Cards: every named theorem exists; batch cards equal the template for their l0, l1 exactly. Fixed (originals in *.bak):
   - KRFinal card 1 said the list was "of the census classes ... with a critical point" (census link, not Lean): reworded, link stated as not Lean.
   - KRAgg1-8 cards: "(N census representatives of LINW with a critical point)" -> "(N pairs)"; length cards no longer say "integer vectors in {-1,0,1}^4".
   - KRTools cards: exists_root_horner no longer claims "every polynomial of positive degree"; says what the statement says; hornerPoly_eval parenthesis/variable names tidied.
   Remaining nit (comments, not touched): KRAgg docstrings say "census classes of LINW with a critical point" as description; harmless, but it is the census link in prose.
6. Forbidden tokens (sorry, axiom anywhere, #eval, run_cmd/elab/meta, initialize, native_decide, unsafe, implemented_by, extern): none in any .lean or .card.json. Longest letter/digit run: 57.
   Max normalised size: KRB59 22,968 (KRB43 22,941, KRB31 22,906) <= 23,500.
