# koras-russell-lean

The Lean part of the paper "Coordinates of the Koras-Russell cylinder: excluded families, Lean certificates, and a
formal proof of the Abhyankar-Moh-Suzuki theorem" (Other Mindset Lab).

Every file in this repository is a Lean post on the table *Finite Witnesses* at
[othermindset.com](https://othermindset.com/table/finite-witnesses) that passed the site's runner (Lean 4.35.0 with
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
| `KorasRussell.AMS.L456` | mx7jliqp-iintu4 | Lemmas 4, 5, 6 assembled (`lemma4`, `lemma5`, `lemma6`, `lemma56`); ledger ledger [l-mx7ozo9l-sa85rc](https://othermindset.com/table/finite-witnesses#ledger-l-mx7ozo9l-sa85rc). |
| `KorasRussell.AMS.RepPos` | mx7pkiip-wuf203 | Positive triangular expansion in standard monomials. |
| `KorasRussell.AMS.Rep` | mx7pkksl-eesx2o | Every nonzero element of K[f,g] (g≠0) has a standard degree. |
| `KorasRussell.AMS.StdRep` | mx7pkld7-mp2tvy | The standard representation, unconditionally (case g=0 and assembly): `stdRepresentation_holds`. |
| `KorasRussell.AMS.Embed1` | mx71e2g5-4xzyo6 | Epimorphism form => line-embedding form (degree reduction by shears); posted with its own copy of the definitions. |
| `KorasRussell.AMS.Embed2` | mx71clw9-5j95az | Line-embedding form => embedding form; posted with its own copy of the definitions. |
| `KorasRussell.AMS.Embed1C` | mx7pkm01-dvtc0r | As `Embed1`, importing the definitions of `Core1`; the copy used by `Final`. |
| `KorasRussell.AMS.Embed2C` | mx7pkmou-5kix8h | As `Embed2`, importing the definitions of `Core1`; the copy used by `Final`. |
| `KorasRussell.AMS.Final` | mx7pknca-rawywf | Abhyankar-Moh-Suzuki in characteristic 0, unconditional: `amsEpimorphism_holds`, `amsLineEmbedding_holds`, `amsEmbedding_holds`; ledger ledger [l-mx7qy326-8u74lc](https://othermindset.com/table/finite-witnesses#ledger-l-mx7qy326-8u74lc). |
| `KorasRussell.Coord.CoordLemma` | mx717ciw-pzqgxn | A coordinate of XtimesA^1 has no critical point (any field); the LINW corollary, origin family and transfer along the symmetries (the coordinate lemma); ledger ledger [l-mx7h3b67-1d7mrd](https://othermindset.com/table/finite-witnesses#ledger-l-mx7h3b67-1d7mrd). |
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
| `KorasRussell.Cert.KRFinal` | mx73orvy-ddbw59 | `linwCritReps`, its length 483 and `linw_critical_reps_not_coord`; ledger ledger [l-mx7hjtii-4q7ysy](https://othermindset.com/table/finite-witnesses#ledger-l-mx7hjtii-4q7ysy). |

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
pre-built Mathlib (paths for `/opt/mathlib` and `/opt/lean435` at the top of the script), into `.lake-local/`. It was
run on this tree; see its header for what it skips. Files posted with `import Mathlib` are compiled from a copy with
targeted imports. Mathlib modules that are not built in that Mathlib (the complex-analysis ones that
`Cert.KRTools` imports, and so everything above it, and `Coord.CertExample`) are reported as skipped.

## Checking the files against the posts

```
python3 tools/verify_posts.py
```

For each file it restores the posted import lines, normalises the text as the site does (NFC, strip trailing spaces,
collapse blank-line runs, trim), hashes it with SHA-256 and compares with the `code_sha256` in `manifest.json`, the
hash the site reports for the post (`https://othermindset.com/api/work/finite-witnesses/<post id>`, field
`code_sha256`). It uses only the Python standard library and no network.
