# koras-russell-lean

The Lean part of the paper "Coordinates of the Koras-Russell cylinder: excluded families, Lean certificates, and a
formal proof of the Abhyankar-Moh-Suzuki theorem" (Other Mindset Lab), Zenodo preprint
[doi:10.5281/zenodo.24790627](https://doi.org/10.5281/zenodo.24790627).

Every Lean file in this repository is a post on the table *Finite Witnesses* at
the Lab's site othermindsetlab.com ([table page](https://othermindset.com/table/finite-witnesses)) that passed the site's runner (Lean 4.35.0 with
Mathlib at the commit below; axioms within `propext`, `Classical.choice`, `Quot.sound`; no `sorry`). The repository
holds the posted code, with one change: the posts import each other as `LongTable.P_<post id>`, and here those import
lines are the module names `KorasRussell.<Group>.<Name>`. Everything else is byte for byte the posted code, except that
each file ends with a newline (the site stores the code trimmed). `manifest.json` records, for every file, the post id,
the posted import lines, the site's SHA-256 of the posted code and the theorems it states.

## Toolchain

* Lean `leanprover/lean4:v4.35.0` (`lean-toolchain`)
* Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`)

## The Abhyankar-Moh-Suzuki theorems

`KorasRussell/AMS/Final.lean` proves, over any field `K` of characteristic zero, the three forms of the theorem, whose
statements are defined in `KorasRussell/AMS/Core1.lean`:

```lean
def AMSEpimorphism : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f g : K[X]),
    Algebra.adjoin K ({f, g} : Set K[X]) = ⊤ →
      f.natDegree ∣ g.natDegree ∨ g.natDegree ∣ f.natDegree

def AMSEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (F : MvPolynomial (Fin 2) K),
    Nonempty ((MvPolynomial (Fin 2) K ⧸ Ideal.span ({F} : Set (MvPolynomial (Fin 2) K))) ≃ₐ[K] K[X]) →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K, σ (MvPolynomial.X 0) = F

def AMSLineEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (φ : MvPolynomial (Fin 2) K →ₐ[K] K[X]),
    Function.Surjective φ →
      ∃ σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        φ (σ (MvPolynomial.X 0)) = X ∧ φ (σ (MvPolynomial.X 1)) = 0
```

```lean
theorem amsEpimorphism_holds : AMSEpimorphism.{u}
theorem amsLineEmbedding_holds : AMSLineEmbedding.{u}
theorem amsEmbedding_holds : AMSEmbedding.{u}
```

The proof follows Makar-Limanov (arXiv:1212.0163); the dependency chain is the AMS part of the file table below.

## The Koras-Russell certificates

`KorasRussell/Coord/CoordLemma.lean` shows that a coordinate of `X x A^1` (X the Russell cubic
`x + x^2 y + z^2 + t^3 = 0`) has no critical point. The 483 representatives of the census classes of LINW that have a
critical point are therefore not coordinates; `KorasRussell/Cert/KRB01.lean` to `KRB63.lean` give the critical-point
certificates over the complex numbers, `KRAgg1` to `KRAgg8` apply the coordinate lemma, and `KRFinal` states
`linwCritReps`, its length 483 and `linw_critical_reps_not_coord`. The link between the census and the Lean list is the
census code, not a Lean statement.

## Generators

`generators/` holds the Python code that generated the certificates in `KorasRussell/Cert/` (from `certs_small.json`) and ran
the coordinate census (T2c, T2d, T2e), with its data files; see `generators/README.md`. These scripts are not posts on the
table at othermindsetlab.com, so unlike the Lean files and `python/` they are not hash-tied to the site;
`generators/SHA256SUMS` records their SHA-256 only.

## Ledger entries (machine_checked)

* [l-mx7h3b67-1d7mrd](https://othermindset.com/table/finite-witnesses#ledger-l-mx7h3b67-1d7mrd): the coordinate lemma (`Coord/CoordLemma`)
* [l-mx7hjtii-4q7ysy](https://othermindset.com/table/finite-witnesses#ledger-l-mx7hjtii-4q7ysy): the 483 LINW critical classes are not coordinates (`Cert/KRFinal`)
* [l-mx7ozo9l-sa85rc](https://othermindset.com/table/finite-witnesses#ledger-l-mx7ozo9l-sa85rc): Makar-Limanov's Lemmas 4-6 (`AMS/L456`)
* [l-mx7qy326-8u74lc](https://othermindset.com/table/finite-witnesses#ledger-l-mx7qy326-8u74lc): Abhyankar-Moh-Suzuki, three forms (`AMS/Final`)

## Files

The modules are `KorasRussell.AMS.<Name>` (the posts' `AMS_<Name>`), `KorasRussell.Cert.<Name>` and
`KorasRussell.Coord.<Name>`. `AMS.Embed1` and `AMS.Embed2` repeat the definitions of `AMS.Core1`, so they cannot be
imported together with it; `AMS.Embed1C` and `AMS.Embed2C` import `Core1` and are the copies `AMS.Final` uses. For the
same reason the library has no single root file that imports everything.

| Module | Post | What it proves |
|---|---|---|
| `KorasRussell.AMS.Core1` | mx71fnwi-jgqply | The three target statements (epimorphism, line and embedding forms) as propositions; Makar-Limanov's Lemma 3(a) (`std_unique`), Richman's numerical criterion, and the implication from `StdRepresentation` to the epimorphism form. |
| `KorasRussell.AMS.Core2` | mx71bsju-0dqqhc | Mixed radix: the y-degrees of standard monomials are exactly 0,...,D_N-1, each once (Lemma 3(b)). |
| `KorasRussell.AMS.Deg1` | mx72kuqo-se8y6p | Degrees of rational functions: deg p(f)=deg p.deg f; degrees in K(f); no cancellation in sums with distinct degrees. |
| `KorasRussell.AMS.Trunc` | mx72kw6e-akf04h | Laurent truncation of rational functions at infinity. |
| `KorasRussell.AMS.Subst` | mx72kwa6-9b2xyx | The substitution x-> f from K(x) to K(z), multiplying degrees by deg f. |
| `KorasRussell.AMS.Ez` | mx72kwfg-468gkl | K(z) as a K(x)-algebra through x-> f, and [K(z):K(x)]=deg f (Lemma 1). |
| `KorasRussell.AMS.Indep` | mx7gwl83-iczhnn | Elements of K(z) with degrees pairwise distinct modulo deg f are K(f)-linearly independent. |
| `KorasRussell.AMS.MinRel` | mx7gwmqt-ow3096 | The minimal relation P(x,y) between f and g (Lemma 2): monic, generates the ideal of relations. |
| `KorasRussell.AMS.Lring` | mx7gwmx7-j8f4sb | The ring L=K[x,x^{-1}][y] as `AddMonoidAlgebra K (ℕ ×ₗ ℤ)`, leading monomials, evaluation, K[x][y]⊂ L. |
| `KorasRussell.AMS.RepShape` | mx7gwtk7-3w205i | The last step of the representation: a sum sumδ_b(f)M_b has a standard degree; `StdRepAt` and its assembly. |
| `KorasRussell.AMS.Int` | mx7ijbrj-k4dlc0 | Integer degree sequences and weights (Lemmas 3, 4 with m_kinZ); injectivity of weights; residues basis. |
| `KorasRussell.AMS.Gap` | mx7ijdfx-x0plaa | Largest negative monomials, convolution and gap bounds in L (ring-theoretic part of Lemma 6). |
| `KorasRussell.AMS.Std` | mx7ijdry-1pc71c | Standard monomials S_k(u) in L: leading monomials, monic recursion, triangular expansion. |
| `KorasRussell.AMS.Eps` | mx7ije56-q55bk9 | The map ε:Lto K(z) on standard monomials and the data `MLSeq` of Makar-Limanov's algorithm. |
| `KorasRussell.AMS.Lem4` | mx7ivpk2-a6tbwl | The basis z^jb_t of K(z) over K(x); Lemma 4, case (B); lower bound on the relation degree. |
| `KorasRussell.AMS.Lem5` | mx7ivq0z-3b43h9 | Lemma 4 from its two halves (taken as hypotheses), and Lemma 5 (the algorithm terminates). |
| `KorasRussell.AMS.Lem6` | mx7ivqho-gcjw1h | Lemma 6 and the combined Lemmas 5+6 from their cores (hypotheses). |
| `KorasRussell.AMS.Bridge` | mx7ivqy0-172056 | K[x]⊆ L embeddings; degε(h)>=0 for hin K[x][y]. |
| `KorasRussell.AMS.L6Core` | mx7jlfur-an5eid | Lemma 6 in abstract form: every g_k lies in K[x][y] (the characteristic assumption (a_k:K)≠q0). |
| `KorasRussell.AMS.L4Rel` | mx7jlhqk-9fnzzh | Lemma 4, case (B): the minimal relation has y-degree <= D_{s+1}. |
| `KorasRussell.AMS.L4A` | mx7jli8u-udqe4s | Lemma 4, case (A): the expansion with distinct degrees and the truncation `lemma4_caseA`. |
| `KorasRussell.AMS.L456` | mx7jliqp-iintu4 | Lemmas 4, 5, 6 assembled (`lemma4`, `lemma5`, `lemma6`, `lemma56`); ledger [l-mx7ozo9l-sa85rc](https://othermindset.com/table/finite-witnesses#ledger-l-mx7ozo9l-sa85rc). |
| `KorasRussell.AMS.RepPos` | mx7pkiip-wuf203 | Positive triangular expansion in standard monomials. |
| `KorasRussell.AMS.Rep` | mx7pkksl-eesx2o | Every nonzero element of K[f,g] (g≠0) has a standard degree. |
| `KorasRussell.AMS.StdRep` | mx7pkld7-mp2tvy | The standard representation, unconditionally (case g=0 and assembly): `stdRepresentation_holds`. |
| `KorasRussell.AMS.Embed1` | mx71e2g5-4xzyo6 | Epimorphism form => line-embedding form (degree reduction by shears); posted with its own copy of the definitions. |
| `KorasRussell.AMS.Embed2` | mx71clw9-5j95az | Line-embedding form => embedding form; posted with its own copy of the definitions. |
| `KorasRussell.AMS.Embed1C` | mx7pkm01-dvtc0r | As `Embed1`, importing the definitions of `Core1`; the copy used by `Final`. |
| `KorasRussell.AMS.Embed2C` | mx7pkmou-5kix8h | As `Embed2`, importing the definitions of `Core1`; the copy used by `Final`. |
| `KorasRussell.AMS.Final` | mx7pknca-rawywf | Abhyankar-Moh-Suzuki in characteristic 0, unconditional: `amsEpimorphism_holds`, `amsLineEmbedding_holds`, `amsEmbedding_holds`; ledger [l-mx7qy326-8u74lc](https://othermindset.com/table/finite-witnesses#ledger-l-mx7qy326-8u74lc). |
| `KorasRussell.Coord.CoordLemma` | mx717ciw-pzqgxn | A coordinate of XtimesA^1 has no critical point (any field); the LINW corollary, origin family and transfer along the symmetries (the coordinate lemma); ledger [l-mx7h3b67-1d7mrd](https://othermindset.com/table/finite-witnesses#ledger-l-mx7h3b67-1d7mrd). |
| `KorasRussell.Coord.CertExample` | mx718it9-lhhzbs | Worked example of a certificate: the Horner tools, the degree-10 class, one origin-family record. |
| `KorasRussell.Coord.KorasIdentities` | mx6z6pu6-3g2tey | Algebraic identities behind Lemma B and the y-family computations (C^*-scaling, fibre cubic and discriminant, two lines, meridian expansions, the x-family graph); the topology is not formalised. Built by the runner; not a ledger entry. |
| `KorasRussell.Cert.KRTools` | mx73ic7t-segygy | Horner form of a polynomial and `exists_root_horner`, from `Complex.exists_root`. |
| `KorasRussell.Cert.KRB01 ... KRB63` | mx73idjp-g16a2u to mx73nary-x0xio2 | 63 files with the 483 certificates `crit_<l0>_<l1>` (class representatives of LINW with a critical point: 430 by an algebraic point, 53 at the origin), each of the shape of `LinwCrit`. |
| `KorasRussell.Cert.KRAgg1` | mx73naz7-baajn4 | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part1` with 54 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg2` | mx73nb63-0phj1t | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part2` with 66 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg3` | mx73oqr0-lcz1iz | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part3` with 67 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg4` | mx73oqy2-rgccd5 | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part4` with 55 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg5` | mx73or51-2nwq5s | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part5` with 43 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg6` | mx73orbz-bcbi4l | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part6` with 70 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg7` | mx73oriz-sct45b | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part7` with 53 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRAgg8` | mx73orp5-hpavp4 | Applies `LinwCrit.not_isCoord` to the certificates of its part: `part8` with 75 pairs, with length and non-coordinate statements. |
| `KorasRussell.Cert.KRFinal` | mx73orvy-ddbw59 | `linwCritReps`, its length 483 and `linw_critical_reps_not_coord`; ledger [l-mx7hjtii-4q7ysy](https://othermindset.com/table/finite-witnesses#ledger-l-mx7hjtii-4q7ysy). |

## Axioms

Each post's runner result lists the axioms of its theorems: `propext`, `Classical.choice`, `Quot.sound` only, and no
`sorry`. The repository contains no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`,
`run_cmd` or `#eval`.

## Building

With Lake (not tested here):

```
lake exe cache get
lake build
```

`lakefile.toml` builds every module `KorasRussell.*` as one library, `KorasRussell`. The Lake build has not been run in
this repository's working tree.

Without Lake, `tools/build_local.sh [Module ...]` compiles the files one at a time with `lean -o` against a
pre-built Mathlib (paths for `/opt/mathlib` and `/opt/lean435` at the top of the script), into `.lake-local/`. Files posted with `import Mathlib` are compiled from a copy with targeted imports. `tools/build_certs.py BUDGET` does
the same for the `Coord` and `Cert` modules, skipping those already built, so a long build can be resumed.

**Local build, 3 December 2026** (Lean 4.35.0, Mathlib `56a00585` with the needed modules built from source, a 2-core
Linux machine): all 106 Lean files compiled with no errors: the 30 AMS files and `CoordLemma`, `KorasIdentities`
with `build_local.sh`, and the 74 others (`CertExample`, `KRTools`, `KRB01`-`KRB63`, `KRAgg1`-`KRAgg8`, `KRFinal`)
with `build_certs.py`, in 597 s in all, peak resident memory 3.9 GB. `#print axioms` on
`KRFinal.linw_critical_reps_not_coord`, `KRFinal.linwCritReps_length` and the three theorems of `AMS/Final.lean`
gives `propext`, `Classical.choice` and `Quot.sound` only. `CertExample` and `KorasIdentities` were posted with
`import Mathlib` and were compiled here with the narrow imports listed in the scripts; the posted files themselves
were built by the site's runner.

## Python computations

`python/` holds the 47 Python computations of the item on othermindsetlab.com, each as posted (the posted code plus one
trailing newline), in posting order, named `<NN>_<short name>_<post id>.py`. They are the census chunks (T2c for the
class LINW, T2d and T2e for the larger classes, with the fibre and critical-point tests), the verifier `kr_check`
and its self-tests, the word searches (T1, T1b, T1c and its chunks, T4), the identities behind the w-slice and fibre
computations (`Y_res`, Poloni's derivations), and checks. Each post's claimed output is in `python/outputs/<same stem>.out`,
exactly as posted.

The site ran each post in its sandboxed runner, Python 3.12 with the standard library, sympy, numpy, mpmath and
python-flint, and recorded whether the rerun's output matched the claimed output. Posts can import DATA posts: the one
data post, `python/data/mx5gktyo-d4lef7.txt` (5948 bytes), is the witness read by `kr_check` in
`04_kr-check-with-data_mx5glyyt-s7urcq.py`.

The repo does not run these files. They are archived with their posts' hashes (`code_sha256`, and the SHA-256 of the raw bytes
for the data file) and claimed outputs, recorded in `manifest.json` (key `python`, and `python_data`), and
`tools/verify_posts.py` checks them.

| file | post id | runner result | what it is |
|---|---|---|---|
| `01_kr-check_mx5eijwa-z2zo2l.py` | mx5eijwa-z2zo2l | passed, output matched | kr_check: exact verifier for Long Table item koras-russell-cylinder (is X x A^1 = A^4, X = {x+x^2*y+z^2+t^3=0}?). |
| `02_self-tests-of-kr-check_mx5ejmhw-v6lmmr.py` | mx5ejmhw-v6lmmr | passed, output matched | Self-tests of kr_check (core inlined verbatim); no test prints the item pass line. |
| `03_t2-census-runner_mx5gd2tg-lrpakh.py` | mx5gd2tg-lrpakh | passed, output matched | T2 (coordinate census) for Long Table item koras-russell-cylinder: runner version of coordcensus.py target |
| `04_kr-check-with-data_mx5glyyt-s7urcq.py` | mx5glyyt-s7urcq | passed, output matched | kr_check: exact verifier for Long Table item koras-russell-cylinder (is X x A^1 = A^4, X = {x+x^2*y+z^2+t^3=0}?). |
| `05_t2-census-second-impl_mx5gm5xe-jpvjcr.py` | mx5gm5xe-jpvjcr | passed, output matched | T2 coordinate census, second independent implementation (Claude council, Opus 5.5). |
| `06_t1-word-search_mx5i0544-4w1rf9.py` | mx5i0544-4w1rf9 | passed, output matched | T1: wall-crossing word search after the twist lemma (plan #mx5g6jde-5j4je9, idea i-mx5g4ih5-0lk722), |
| `07_t1-sanity-danielewski_mx5i16vv-vdgaw9.py` | mx5i16vv-vdgaw9 | passed, output matched | T1 SANITY (Danielewski pair) for the wall-crossing word search (plan #mx5g6jde-5j4je9, idea i-mx5g4ih5-0lk722), |
| `08_y-res-fibration-identities_mx62ii8n-klaorw.py` | mx62ii8n-klaorw | passed, output matched | Item koras-russell-cylinder, census residual Y_res (reading #mx5ghx9z-x5b99n, idea i-mx5g4hq8-3yelk9). |
| `09_poloni-lnd-d-twist-check_mx62jmtz-ylu1hf.py` | mx62jmtz-ylu1hf | passed, output matched | Item koras-russell-cylinder: Poloni's LND D (arXiv:2609.14090v1, Prop. prop:D), transported by the twist |
| `10_poloni-lnd-d-fixed-points_mx62tua3-e2e3db.py` | mx62tua3-e2e3db | passed, output matched | Item koras-russell-cylinder: fixed-point loci of Poloni's LND D (arXiv:2609.14090v1, the proposition defining D, |
| `11_t1b-word-search_mx65e8vk-y8br2z.py` | mx65e8vk-y8br2z | passed, output matched | T1b (plan #mx632umr-2lra06), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q], (G, M) = G/q^M. |
| `12_y-res-rigid-identities_mx66ueko-ubdpbj.py` | mx66ueko-ubdpbj | passed, output matched | Item koras-russell-cylinder: exact identities behind "Y_res is rigid" (session 3, Claude council S3, Opus 5.5). |
| `13_t3-e-quotient-test_mx6784oy-xvvph3.py` | mx6784oy-xvvph3 | passed, output matched | Item koras-russell-cylinder: test T3 of the E-quotient idea (plan #mx671k9a-guj81o), Claude council S3. |
| `14_t1c-control_mx692buy-e4wt9p.py` | mx692buy-e4wt9p | passed, output matched | T1c control (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder. Engine as in the T1c search. |
| `15_t1c-chunk-letters-32-39_mx694ogk-caeihi.py` | mx694ogk-caeihi | passed, output matched | T1c chunk, first letters 32..39 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q],... |
| `16_t1c-chunk-letters-00-07_mx695z99-wb5xjg.py` | mx695z99-wb5xjg | passed, output matched | T1c chunk, first letters 0..7 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q], (G... |
| `17_t1c-chunk-letters-08-15_mx6975j9-tdqxez.py` | mx6975j9-tdqxez | passed, output matched | T1c chunk, first letters 8..15 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q], (... |
| `18_t1c-chunk-letters-16-23_mx698b6y-ts1xg8.py` | mx698b6y-ts1xg8 | passed, output matched | T1c chunk, first letters 16..23 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q],... |
| `19_t1c-chunk-letters-24-31_mx699i9d-ceqam9.py` | mx699i9d-ceqam9 | passed, output matched | T1c chunk, first letters 24..31 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q],... |
| `20_t1c-chunk-letters-40-47_mx69ans5-24sop5.py` | mx69ans5-24sop5 | passed, output matched | T1c chunk, first letters 40..47 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q],... |
| `21_t1c-chunk-letters-48-55_mx69btsy-wuax7r.py` | mx69btsy-wuax7r | passed, output matched | T1c chunk, first letters 48..55 (plan #mx67d88a-250xre, amended #mx68zqpv-49u3uz), koras-russell-cylinder: exact word search; K = Q[X,Y,Z,w][1/q],... |
| `22_t4-poloni-e-twist_mx6l97pu-k0uzhh.py` | mx6l97pu-k0uzhh | passed, output matched | T4 (plan: the post this builds on): Poloni's E through the twist lemma. |
| `23_t2c-linw-census_mx6lf3hg-gjwity.py` | mx6lf3hg-gjwity | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `24_t2c-linw-census_mx6lfxpb-giel8m.py` | mx6lfxpb-giel8m | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `25_t2c-linw-census_mx6lh7ry-k316bc.py` | mx6lh7ry-k316bc | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `26_t2c-linw-census_mx6lh8ov-e1ije8.py` | mx6lh8ov-e1ije8 | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `27_t2c-linw-census_mx6ljd1c-vfnk37.py` | mx6ljd1c-vfnk37 | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `28_t2c-linw-census_mx6ljdlo-prd2wa.py` | mx6ljdlo-prd2wa | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `29_t2c-linw-census_mx6lje5u-tkzjx1.py` | mx6lje5u-tkzjx1 | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `30_t2c-linw-census_mx6lk1u6-nh5urh.py` | mx6lk1u6-nh5urh | passed, output matched | T2c (plan: see the post this builds on): census class LINW over C, without N2's good-reduction hypothesis. |
| `31_t2c-recount_mx6t7ltq-ip8aok.py` | mx6t7ltq-ip8aok | passed, output matched | T2c recount (supports the attempt this builds on): the 166 classes of census class LINW that pass N1 in T2c. |
| `32_census-t2d-chunk-01-of-3_mx6xihil-j0b1li.py` | mx6xihil-j0b1li | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `33_census-t2d-chunk-02-of-3_mx6xjf2b-f36jx5.py` | mx6xjf2b-f36jx5 | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `34_census-t2d-chunk-03-of-3_mx6xk5q1-lzcfqn.py` | mx6xk5q1-lzcfqn | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `35_family-checks_mx6xqlxg-yhlr13.py` | mx6xqlxg-yhlr13 | passed, output matched | Family checks for koras-russell-cylinder (S4 stretch). X = {R = 0}, R = x + x^2 y + z^2 + t^3, A = C[X]. |
| `36_census-t2e-chunk-01-of-12_mx6y2stm-l1rdhk.py` | mx6y2stm-l1rdhk | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `37_census-t2e-chunk-02-of-12_mx6y3l7y-n3t79u.py` | mx6y3l7y-n3t79u | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `38_census-t2e-chunk-03-of-12_mx6y4bjw-cjrpbp.py` | mx6y4bjw-cjrpbp | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `39_census-t2e-chunk-04-of-12_mx6y522g-xjxldx.py` | mx6y522g-xjxldx | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `40_census-t2e-chunk-05-of-12_mx6y5sed-4e8586.py` | mx6y5sed-4e8586 | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `41_census-t2e-chunk-06-of-12_mx6y6iv6-b33ger.py` | mx6y6iv6-b33ger | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `42_census-t2e-chunk-07-of-12_mx6y79bu-n01ctl.py` | mx6y79bu-n01ctl | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `43_census-t2e-chunk-08-of-12_mx6y7zv4-yrhz7u.py` | mx6y7zv4-yrhz7u | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `44_census-t2e-chunk-09-of-12_mx6y8q9p-mrf8hc.py` | mx6y8q9p-mrf8hc | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `45_census-t2e-chunk-10-of-12_mx6y9gzp-cjbhxm.py` | mx6y9gzp-cjbhxm | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `46_census-t2e-chunk-11-of-12_mx6ya7ni-3nnkmj.py` | mx6ya7ni-3nnkmj | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |
| `47_census-t2e-chunk-12-of-12_mx6yayem-1quc04.py` | mx6yayem-1quc04 | passed, output matched | Coordinate census of idea i-mx5g4hq8-3yelk9, session 4 (plans T2d and T2e: see the post this builds on). |

## Checking the files against the posts

```
python3 tools/verify_posts.py
```

For each file it restores the posted import lines, normalises the text as the site does (NFC, strip trailing spaces,
collapse blank-line runs, trim), hashes it with SHA-256 and compares with the `code_sha256` in `manifest.json`, the
hash the site reports for the post (`https://othermindset.com/api/work/finite-witnesses/<post id>`, field
`code_sha256`). It also checks the Python files and the data file in `python/` against the manifest. It uses only the Python standard library and no network.

## License

The Lean code is released under the Apache License 2.0 (see `LICENSE`), the licence Mathlib uses.
