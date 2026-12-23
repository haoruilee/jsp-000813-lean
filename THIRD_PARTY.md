# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000813**
([Erdős Problem #980](https://www.erdosproblems.com/980): asymptotic mean value of the least
prescribed $k$-th power nonresidue over prime moduli $p \equiv 1 \pmod k$ for all $k \ge 2$,
together with Erdős's explicit $k = 2$ evaluation $\sum_{i=0}^\infty p_i / 2^{i+1}$).

## Upstream Lean Libraries

1. **`google-deepmind/formal-papers` (`PaperLib` — minimal vendored slice)**
   - URL: https://github.com/google-deepmind/formal-papers
   - Commit: `91adefe6461210c45db016e24d90cbff62062886`
   - License: Apache License 2.0 (Copyright 2026 Google LLC / The PaperLib contributors)
   - Vendoring: On the `palomar-v4.36.0` branch, the minimal unmodified transitive `PaperLib/`
     closure (65 `.lean` files under `PaperLib/` plus the empty `PaperLib.lean` module root, 3.4 MB) is vendored directly so verification
     does not pull the full `FormalPapers` monorepo (`cslib` / `cslib-frontier`). All vendored
     modules are verified under standard Lean 4 axioms `propext`, `Classical.choice`, `Quot.sound`
     only, with zero `@[megatheorem]` axioms. Key entry modules:
     - `PaperLib.NumberTheory.LFunctions.BurgessPrimeBound` (Burgess prime character sum sub-quarter power saving)
     - `PaperLib.NumberTheory.Analytic.LargeSieve.Inequality` (Montgomery–Vaughan multiplicative large sieve inequality)
     - `PaperLib.NumberTheory.Sieve.ProgressionAsymptotic` (unconditional Siegel–Walfisz theorem for primes in arithmetic progressions)
     - `PaperLib.NumberTheory.Prime.PowerResidueDensity.RelativePrimeDensity` and `CyclotomicKummer` (relative prime density calculus and cyclotomic power descent)
     - `PaperLib.NumberTheory.NumberField.KummerDiscriminant` and `DegreeOneDensity` (Kummer extension cyclicity, relative discriminant divisibility, and degree-1 prime density)
     - `PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroPerron`, `PaperLib.NumberTheory.Analytic.PolyaVinogradov`, and `PaperLib.Analysis.SpecialFunctions.VerticalStirling` (Cesàro Perron kernel, Pólya–Vinogradov bound, and vertical Stirling growth)
     - `PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter`, `DedekindZeta`, `DedekindZetaZero`, `HeckeIntegral`, `SiegelLowerBound`, `StarkZeroBound`, `TatuzawaBound`, `HeckeAnalytic.ContourShift`, and `PaperLib.NumberTheory.RiemannHypothesis.Dedekind` (Dedekind zeta meromorphic continuation, zero-free region / Stark real-zero bounds, and contour-shift infrastructure)

2. **`TauCetiProject/TauCeti`** (pinned directly via Lake)
   - URL: https://github.com/TauCetiProject/TauCeti
   - Revision: `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`)
   - License: Apache License 2.0
   - Modules used include `TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely` (Frobenius complete-splitting natural density), `TauCeti.NumberTheory.Multiquadratic.Galois.Group` (multiquadratic Galois group $(\mathbb{Z}/2\mathbb{Z})^j$), `TauCeti.FieldTheory.Kummer.Cyclic`, `TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip`, and `TauCeti.NumberTheory.ArithmeticDirichletSeries.*`.

3. **`leanprover-community/mathlib4`** (pinned directly via Lake)
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/980.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0 (Copyright 2026 The Formal Conjectures Authors)
  - Used as the reference specification for the formal definitions and theorem statements
    (`Erdos980.leastNonresidue`, `Erdos980.residueSum`, `Erdos980.leastNonresidue_two_three`,
    `Erdos980.erdos_980`, and `Erdos980.erdos_980.variants.erdos_two`).

## Mathematical Sources Credited

- **P. Erdős** (`[Er61e]`), *Remarks on number theory. I* (in Hungarian), Mat. Lapok **12** (1961),
  10–17; and *Some recent advances and current problems in number theory* (`[Er65b]`), Lectures on
  Modern Mathematics, Vol. III (1965), 196–244. Proved the $k = 2$ theorem with explicit constant
  $c_2 = \sum_{j=1}^\infty p_j / 2^j$ and posed the general $k \ge 2$ problem.
- **P. D. T. A. Elliott** (`[El67b]`), *A problem of Erdős concerning power residue sums*,
  Acta Arith. **13** (1967/68), 131–149. Proved the general $k \ge 2$ theorem
  $\sum_{p < x,\, p \equiv 1 \pmod k} n_k(p) \sim c_k \frac{x}{\log x}$ with $c_k > 0$.
- **G. Martin and P. Pollack** (`[MaPo11]`), *The average least character nonresidue and further
  variations on a theme of Erdős*, J. London Math. Soc. (2) **87** (2013), 22–42
  ([arXiv:1112.1175](https://arxiv.org/abs/1112.1175)). Reference for the explicit $k = 2$
  indexing formulation (1.1).

### Vendored `TauCeti` Minimal Slice (`palomar-v4.36.0`)

- **Source**: `https://github.com/TauCetiProject/TauCeti` at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
- **License**: Apache License 2.0 (full license text copied to `licenses/TauCeti-Apache-2.0.txt`)
- **Scope**: **2,076** unmodified `.lean` files forming the exact transitive `TauCeti` import closure of `Solution` / `JSP000813` / `verification.SemanticBridge` (eliminating the full 33,922-file `TauCeti` repository dependency).
