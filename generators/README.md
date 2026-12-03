# generators/

The scripts that generated the Koras-Russell critical-point certificates and ran the coordinate census, with the data
files they need. They were written in earlier sessions of the Lab's council and are copied here unchanged.

**These generators are not table posts.** Unlike the Lean files in `KorasRussell/` and the Python computations in
`python/`, they were never posted on the table *Finite Witnesses* at othermindsetlab.com, so they are not hash-tied to
the site: `tools/verify_posts.py` does not check them, and `manifest.json` does not list them. Their integrity is
recorded only by `generators/SHA256SUMS` (`sha256sum -c SHA256SUMS`, run from this folder). Nothing here was run when
it was added to the repository. The scripts keep the absolute paths of the machine they were written on
(`/home/claude/s5/...`, `/home/claude/s4/census/`); change those paths before running them elsewhere.

## certs/: the certificates (`certs.json`, `certs_small.json`)

Per `certs/NOTES.md`: 528 census classes of LINW (`a = l0 + w*l1`, coefficients in {-1,0,1}) = 53 origin classes +
430 classes with a certificate + 45 noncritical classes (483 critical).

| File | What it does (from its own comments and NOTES.md) |
|---|---|
| `classes.py` | The census class list and the origin test. |
| `solve.py` | Certificate search: per class, a Groebner basis (sympy, grevlex, over Q) of the six critical-point equations E0..E5 in x,y,z,t,w,c; `{1}` means noncritical, zero-dimensional means a certificate (a univariate irreducible factor P of smallest degree and the point as polynomials in a root s of P). Usage `solve.py PART NPARTS OUT.json`. |
| `posdim.py` | The 3 classes whose critical set is positive-dimensional (y free), certified on the slice y = 0; reads `res0.json`, `res1.json`, writes `respos.json`. |
| `build.py` | Reads `res0.json`, `res1.json`, `respos.json` and writes `certs.json`; computes the Q_i by exact division by P (remainder asserted zero). |
| `verify.py` | Independent re-check of a certificate file with Fractions, flint and sympy. Header: `python3 -I verify.py [file]` (default `certs.json`). |
| `shrink.py` | Searches for a shorter rendering of each certificate (other separating forms); `shrink.py SRC PART N OUT [NRANDOMFORMS]`. Its outputs are `sm0/sm1.json` and `sp0/sp1.json` (the logs `slog*.txt`, `plog*.txt`). |
| `assemble.py` | `assemble.py BASE.json OUT.json PART.json...`: overlays shrunk records on a base file and prints the rendered size. |
| `t8.py` | Trial of `shrink.best_for` on the three largest certificates. |
| `gen_cert.py` | (copied from `/home/claude/s5/coord/`) Renders a certificate record as a Lean 4 theorem `crit_<l0>_<l1> : exists x y z t w c : C, E0 /\ ... /\ E5`; `--batch`, `--aggregate`, `--select`, and `--check` (sympy re-check of every rendered identity). |
| `certs.json`, `certs_small.json` | `certs.json`: the certificates as built by `build.py`. `certs_small.json`: the verified list of records the Lean files were generated from (after `shrink.py`/`assemble.py`; per `certfiles/NOTES.md`, rendered size 1,284,186 -> 1,240,881 characters, `verify.py` and `gen_cert.py --check` both pass, 483/483). |
| `res0.json`, `res1.json`, `respos.json`, `sm*.json`, `sp*.json`, `pass1.json`, `log*.txt`, `plog*.txt`, `slog*.txt` | Intermediate outputs and logs of the search and shrink steps. |
| `verify_output.txt`, `verify_small_output.txt`, `check_small.txt` | Recorded output of the checks. |

Rerun, as documented in the scripts and `certs/NOTES.md`: `python3 -I verify.py certs_small.json` re-checks the
certificates; `python3 -I gen_cert.py certs_small.json --check` re-checks the rendered Lean identities. The search
(`solve.py`, about 12 minutes with two processes per NOTES.md) and `build.py` regenerate `certs.json` from `classes.py`.
The exact command sequence that produced `sm*/sp*/pass1/certs_small.json` is not documented beyond the script usage lines
above.

## certfiles/: the Lean files

`gen_files.py` reads `certs/certs_small.json` and writes the 73 Lean files: `KRTools.lean`, `KRB01`..`KRB63` (the 483
`crit_` theorems, at most 23,000 characters per file, greedy packing), `KRAgg1`..`KRAgg8` (the aggregators, applying
`KorasRussell.LinwCrit.not_isCoord`) and `KRFinal.lean` (`linwCritReps`, its length 483, `linw_critical_reps_not_coord`),
and `layout.json` (which classes are in which batch and aggregator). In this repository these files are
`KorasRussell/Cert/KRTools.lean`, `KRB01.lean`..`KRB63.lean`, `KRAgg1.lean`..`KRAgg8.lean`, `KRFinal.lean`, with the
site's posted import lines replaced by module names (see the top-level README). The other scripts:

* `cards.py`: writes the `.card.json` claim cards of the posts.
* `manifest.py`: checks the files (no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `run_cmd`,
  `#eval`; NFC, no trailing spaces) and writes `MANIFEST.json`.
* `local.py`, `compile.sh`: the local check only: a stand-in `KRTools` over a generic field with the fundamental theorem of
  algebra as a hypothesis (the real `KRTools` was not compiled locally), and one `lean` job at a time against
  `/opt/mathlib`. Results: `compile_results*.txt`.
* `NOTES.md`, `SECOND_PASS.md` (the second-pass review of the files), `RUNNER.md` (the site runner's states of the posts,
  read 2026-12-03 07:44 UTC).

Not copied: the `local/` build directory (1.3 GB), `MANIFEST.json`, `posted_ids.json`, `spec_certs.json`, the
`.card.json` files and the Lean files (already in `KorasRussell/Cert/`).

## census/: the session-4 census (plans T2d and T2e)

`census.py` is the program behind the census chunks: `CLASS = 'LINW5'` (T2d: `l0 + w*l1`, coefficients in {-2..2}, 22,480
classes) or `CLASS = 'QUADW'` (T2e: `l0 + w*l1 + w^2*l2`, coefficients in {-1,0,1}, 65,518 classes). It excludes a class
by the fibre test (chi(F_c) != 1 at seven values of c, by w-slices) or by N1 (a critical point, Groebner basis over Q), and
each chunk ends with a `PASS` or `FAIL-X` line. `runchunk.py CLASS k K OUT` writes a copy of `census.py` with `CLASS`,
`CHUNK` and `NCHUNKS` set to `OUT.py`, runs it with `python3 -I`, and writes `OUT.txt` and `OUT.err`. `P_T2d.txt` and
`P_T2e.txt` are the registered test plans.

* `run/`: the generated chunk programs and outputs as run: `d1`..`d3` (T2d, 3 chunks), `e1`..`e12` (T2e, 12 chunks).
  The posted Python computations `python/32`..`34` (T2d) and `python/36`..`47` (T2e) are byte-identical to
  `run/d1.py`..`d3.py` and `run/e1.py`..`e12.py` where compared (d1, d2, e1, e12 checked).
* `probe/`: the timing probes of the plans (`d1`, `d60`, `d120`, `d190` of a 200-way split; `e1`, `e133`, `e266`, `e399` of
  a 400-way split).

## t2c/: the LINW census (plan T2c) and its recount

`t2c_chunk1.py`..`t2c_chunk8.py` are the 8 chunk programs of census class LINW (T2c); they differ only in the line
`CHUNK = k` (the template `t2c_chunk.py` was identical to chunk 1 and is not copied). `python/23`..`30` are the posted
chunks; `python/23` and `python/30` are byte-identical to chunks 1 and 8. `out/chunk1.txt`..`chunk8.txt` are their outputs.
`t2c_recount.py` is the recount of the 166 classes that pass N1 (post mx6t7ltq-ip8aok, `python/31`); this copy is
not byte-identical to the posted file (they differ in the `PASS_N1` list, lines 97-151). `t2c_attempt_test.py` is the test
for the attempt: the class count and the fibre profiles of sample classes of LINW.

## How the pieces connect

census (`census.py`, T2c chunks) -> the classes of LINW that have a critical point -> `certs/` (certificates for the 483
critical classes) -> `certfiles/` (Lean files `KRB*`, `KRAgg*`, `KRFinal`) -> `KorasRussell/Cert/`. The link between the
census and the Lean list `linwCritReps` is this code, not a Lean statement.
