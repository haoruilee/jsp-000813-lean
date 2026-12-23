module

public import PaperLib.NumberTheory.NumberField.SelmerResidue
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import PaperLib.NumberTheory.ClassFieldHecke.BrauerAssembly
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.DedekindZeta

/-!
# The Brauer–Siegel Theorem, Dedekind Zeta Residues, and Siegel's Lower Bound

This module develops the logarithmic Brauer–Siegel ratio of an algebraic number field, proves its
unconditional analytic equivalence with the Dedekind zeta residue asymptotic and the sharp upper
half of the quadratic Brauer–Siegel bound under standard Lean axioms, proves the Brauer–Siegel
theorem for Galois
number fields under standard Lean axioms, and derives its standard consequences including
Heilbronn's finiteness
theorem and Siegel's lower bound on $L(1, \chi_D)$:

1. **Foundations (under standard Lean axioms) and analytic-residue equivalence**:
   For any number field $K$, the Brauer–Siegel ratio is
   $\log(h_K R_K) / \log \sqrt{|d_K|}$. Whenever $|d_K| > 1$, the analytic class number formula
   rewrites this ratio minus $1$ explicitly in terms of $\log \kappa_K$, $r_1$, $r_2$, $w_K$, and
   $\log |d_K|$. Along any sequence $(K_n)$ with $|d_{K_n}| \to \infty$ and
   $[K_n : \mathbb{Q}] / \log |d_{K_n}| \to 0$, convergence of the Brauer–Siegel ratio to $1$ is
   equivalent to $\log \kappa_{K_n} / \log |d_{K_n}| \to 0$.
2. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   - Every quadratic field $K$ satisfies $\kappa_K \le 2 + \log |d_K|$, yielding the unconditional
     upper half $\limsup \log(h_{K_n} R_{K_n}) / \log \sqrt{|d_{K_n}|} \le 1$ as
     $|d_{K_n}| \to \infty$.
   - Exact and sign evaluations on $\mathbb{Q}$ ($0$), $\mathbb{Q}(i)$ ($0$),
     $\mathbb{Q}(\sqrt{5})$ ($< 0$), and $\mathbb{Q}(\sqrt{-5})$ ($> 0$).
   - Sharpness counterexamples on constant sequences of $\mathbb{Q}$ and $\mathbb{Q}(i)$ showing
     that $|d_{K_n}| \to \infty$ cannot be omitted even for Galois extensions with $|d_K| > 1$.
3. **The Brauer–Siegel theorem**:
   `NumberField.brauerSiegel` proves the uniform $(\varepsilon, \delta, D_0)$ Brauer–Siegel
   theorem (Siegel 1935; Brauer 1947) for Galois number fields $K / \mathbb{Q}$ in Lean with
   standard axioms.
4. **Standard consequences**:
   - Sequence Brauer–Siegel limit, Dedekind zeta residue asymptotic, and two-sided power envelopes
     $|d_{K_n}|^{1/2 - \varepsilon} \le h_{K_n} R_{K_n} \le |d_{K_n}|^{1/2 + \varepsilon}$.
   - Fixed-degree Galois Brauer–Siegel, imaginary quadratic logarithmic class-number growth, and
     divergence $h_{K_n} \to \infty$.
   - Heilbronn's finiteness theorem: for every $H \in \mathbb{N}$, only finitely many imaginary
     quadratic fields $\mathbb{Q}(\sqrt{-d})$ ($d \in \mathbb{N}_+$ squarefree) have class number
     at most $H$.
   - Siegel's lower bound on $L(1, \chi_D)$ for all fundamental discriminants $D \neq 1$, in both
     real-part and complex-norm forms.

## Main declarations

* `NumberField.brauerSiegelRatio`, `NumberField.brauerSiegelRatio_def`,
  `NumberField.brauerSiegelRatio_sub_one_eq`,
  `NumberField.tendsto_brauerSiegelRatio_one_iff_tendsto_log_dedekindZeta_residue`: proved under
  standard Lean axioms, definition, class-number-formula identity, and analytic-residue equivalence.
* `NumberField.dedekindZeta_residue_le_two_add_log_discr_of_finrank_eq_two`,
  `NumberField.eventually_brauerSiegelRatio_le_one_add_of_finrank_eq_two`: proved in Lean with
  standard axioms, sharp upper half of quadratic Brauer–Siegel.
* `NumberField.brauerSiegelRatio_rat`, `NumberField.brauerSiegelRatio_cyclotomicFour`,
  `NumberField.brauerSiegelRatio_eq_of_minpoly_X_sq_sub_X_sub_one`,
  `NumberField.brauerSiegelRatio_sqrt_five_lt_zero`,
  `NumberField.brauerSiegelRatio_sqrt_neg_five_eq`,
  `NumberField.brauerSiegelRatio_sqrt_neg_five_pos`: proved under standard Lean axioms, explicit
  evaluations and sign witnesses.
* `NumberField.not_tendsto_brauerSiegelRatio_const_rat`,
  `NumberField.not_tendsto_brauerSiegelRatio_const_cyclotomicFour`: proved in Lean with standard
  axioms, hypothesis-sharpness counterexamples.
* `NumberField.brauerSiegel`: the Brauer–Siegel theorem for Galois number fields.
* `NumberField.tendsto_brauerSiegelRatio_one`,
  `NumberField.tendsto_log_dedekindZeta_residue_div_log_discr`,
  `NumberField.eventually_rpow_le_classNumber_mul_regulator_le`,
  `NumberField.tendsto_brauerSiegelRatio_one_of_finrank_eq`,
  `NumberField.tendsto_log_classNumber_div_log_sqrt_discr_of_isTotallyComplex`,
  `NumberField.tendsto_classNumber_atTop_of_isTotallyComplex`,
  `QuadraticAlgebra.finite_setOf_squarefree_neg_classNumber_le`,
  `TauCeti.Multiquadratic.exists_pos_mul_rpow_le_LFunction_one_fundamentalDiscriminantChar`,
  `TauCeti.Multiquadratic.exists_pos_mul_rpow_le_norm_LFunction_one_fundamentalDiscriminantChar`:
  standard consequences under standard Lean axioms.
-/

public section

open Filter NumberField.InfinitePlace Polynomial
open scoped NumberField PaperLib.NumberField Topology

namespace NumberField

/-! ### Part 1: Foundations (under standard Lean axioms) and Analytic-Residue Equivalence -/

/-- The logarithmic Brauer–Siegel ratio `log(h_K * R_K) / log(√|d_K|)` of an algebraic number
field `K`, comparing the product of the class number `h_K` and unit regulator `R_K` against the
square root of the absolute discriminant `|d_K|`. -/
noncomputable def brauerSiegelRatio (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log ((classNumber K : ℝ) * Units.regulator K) /
    Real.log (Real.sqrt ((discr K).natAbs : ℝ))

/-- Defining formula for `NumberField.brauerSiegelRatio`. -/
theorem brauerSiegelRatio_def (K : Type*) [Field K] [NumberField K] :
    brauerSiegelRatio K =
      Real.log ((classNumber K : ℝ) * Units.regulator K) /
        Real.log (Real.sqrt ((discr K).natAbs : ℝ)) := by
  rfl

/-- Analytic class-number-formula decomposition of `brauerSiegelRatio K - 1` for any number field
`K` with `1 < (discr K).natAbs`, expressing the deviation from `1` in terms of
`Real.log (dedekindZeta_residue K)`, the torsion unit order `w_K`, the signature `(r₁, r₂)`, and
`Real.log ((discr K).natAbs : ℝ)`. -/
theorem brauerSiegelRatio_sub_one_eq (K : Type*) [Field K] [NumberField K]
    (hD : 1 < (discr K).natAbs) :
    brauerSiegelRatio K - 1 =
      2 * (Real.log (dedekindZeta_residue K) + Real.log (Units.torsionOrder K : ℝ) -
        (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)) /
        Real.log ((discr K).natAbs : ℝ) := by
  have hD_gt_one : (1 : ℝ) < ((discr K).natAbs : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) := zero_lt_one.trans hD_gt_one
  have hlogD_pos : 0 < Real.log ((discr K).natAbs : ℝ) := Real.log_pos hD_gt_one
  have hsqrt_pos : 0 < Real.sqrt ((discr K).natAbs : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hlog_sqrt : Real.log (Real.sqrt ((discr K).natAbs : ℝ)) =
      Real.log ((discr K).natAbs : ℝ) / 2 := Real.log_sqrt hD_pos.le
  have hlog_sqrt_ne : Real.log (Real.sqrt ((discr K).natAbs : ℝ)) ≠ 0 := by
    rw [hlog_sqrt]
    exact (half_pos hlogD_pos).ne'
  have hR_pos : 0 < Units.regulator K := Units.regulator_pos K
  have hh_pos : (0 : ℝ) < (classNumber K : ℝ) := Nat.cast_pos.mpr (classNumber_pos K)
  have hw_pos : (0 : ℝ) < (Units.torsionOrder K : ℝ) :=
    Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have habs_discr : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlog_res :
      Real.log (dedekindZeta_residue K) =
        (nrRealPlaces K : ℝ) * Real.log 2 +
          (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) +
          Real.log ((classNumber K : ℝ) * Units.regulator K) -
          Real.log (Units.torsionOrder K : ℝ) -
          Real.log (Real.sqrt ((discr K).natAbs : ℝ)) := by
    rw [dedekindZeta_residue_def, habs_discr]
    have hnum_ne : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) ≠ 0 := by positivity
    have hden_ne : (Units.torsionOrder K : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) ≠ 0 := by
      positivity
    rw [Real.log_div hnum_ne hden_ne, Real.log_mul hw_pos.ne' hsqrt_pos.ne']
    have hmul_eq : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) =
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) *
        ((classNumber K : ℝ) * Units.regulator K) := by ring
    rw [hmul_eq, Real.log_mul (by positivity) (mul_pos hh_pos hR_pos).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [brauerSiegelRatio_def, div_sub_one hlog_sqrt_ne]
  have hnum : Real.log ((classNumber K : ℝ) * Units.regulator K) -
      Real.log (Real.sqrt ((discr K).natAbs : ℝ)) =
      Real.log (dedekindZeta_residue K) + Real.log (Units.torsionOrder K : ℝ) -
        (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) := by linarith
  rw [hnum, hlog_sqrt]
  field_simp [hlogD_pos.ne']

private lemma abs_torsion_signature_term_le (K : Type*) [Field K] [NumberField K] :
    |Real.log (Units.torsionOrder K : ℝ) - (nrRealPlaces K : ℝ) * Real.log 2 -
      (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)| ≤
      (4 + Real.log 2 + Real.log (2 * Real.pi)) * (Module.finrank ℚ K : ℝ) := by
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd_ge_one : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_pos
  have hw_ge : (2 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by
    exact_mod_cast PaperLib.NumberField.Units.two_le_torsionOrder K
  have hw_le : (Units.torsionOrder K : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) ^ 2 := by
    exact_mod_cast PaperLib.NumberField.Units.torsionOrder_le_two_mul_finrank_sq K
  have hlogw_nonneg : 0 ≤ Real.log (Units.torsionOrder K : ℝ) :=
    Real.log_nonneg (by linarith)
  have hlogw_le : Real.log (Units.torsionOrder K : ℝ) ≤ 4 * (Module.finrank ℚ K : ℝ) := by
    have h1 : Real.log (Units.torsionOrder K : ℝ) ≤
        Real.log (2 * (Module.finrank ℚ K : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) hw_le
    have h2 : Real.log (2 * (Module.finrank ℚ K : ℝ) ^ 2) =
        Real.log 2 + 2 * Real.log (Module.finrank ℚ K : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    have hlog2_le : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogd_le : Real.log (Module.finrank ℚ K : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith
  have hsig := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hr1_le : (nrRealPlaces K : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (by omega : nrRealPlaces K ≤ Module.finrank ℚ K)
  have hr2_le : (nrComplexPlaces K : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (by omega : nrComplexPlaces K ≤ Module.finrank ℚ K)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- **Analytic-residue equivalence for Brauer–Siegel (under standard Lean axioms)**: along any
sequence of number
fields `(K n)` with `|d_{K n}| → ∞` and `[K n : ℚ] / log |d_{K n}| → 0`, the Brauer–Siegel ratio
`brauerSiegelRatio (K n)` tends to `1` if and only if
`Real.log (dedekindZeta_residue (K n)) / Real.log |d_{K n}|` tends to `0`. -/
theorem tendsto_brauerSiegelRatio_one_iff_tendsto_log_dedekindZeta_residue
    {K : ℕ → Type*} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun n ↦ (Module.finrank ℚ (K n) : ℝ) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ brauerSiegelRatio (K n)) atTop (𝓝 1) ↔
      Tendsto (fun n ↦ Real.log (dedekindZeta_residue (K n)) /
        Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0) := by
  let C : ℝ := 4 + Real.log 2 + Real.log (2 * Real.pi)
  let err : ℕ → ℝ := fun n ↦
    2 * (Real.log (Units.torsionOrder (K n) : ℝ) -
      (nrRealPlaces (K n) : ℝ) * Real.log 2 -
      (nrComplexPlaces (K n) : ℝ) * Real.log (2 * Real.pi)) /
      Real.log ((discr (K n)).natAbs : ℝ)
  have herr : Tendsto err atTop (𝓝 0) := by
    have hC_lim : Tendsto (fun n ↦ (2 * C) *
        ((Module.finrank ℚ (K n) : ℝ) / Real.log ((discr (K n)).natAbs : ℝ))) atTop (𝓝 0) := by
      simpa using hd.const_mul (2 * C)
    refine squeeze_zero_norm' ?_ hC_lim
    filter_upwards [hD.eventually_gt_atTop 1] with n hn
    have hlogD_pos : 0 < Real.log ((discr (K n)).natAbs : ℝ) := Real.log_pos hn
    rw [Real.norm_eq_abs]
    calc |err n|
        = 2 * |Real.log (Units.torsionOrder (K n) : ℝ) -
            (nrRealPlaces (K n) : ℝ) * Real.log 2 -
            (nrComplexPlaces (K n) : ℝ) * Real.log (2 * Real.pi)| /
            Real.log ((discr (K n)).natAbs : ℝ) := by
          simp only [err, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hlogD_pos]
      _ ≤ 2 * (C * (Module.finrank ℚ (K n) : ℝ)) / Real.log ((discr (K n)).natAbs : ℝ) := by
          gcongr
          exact abs_torsion_signature_term_le (K n)
      _ = (2 * C) * ((Module.finrank ℚ (K n) : ℝ) / Real.log ((discr (K n)).natAbs : ℝ)) := by
          ring
  have hev : ∀ᶠ n in atTop,
      brauerSiegelRatio (K n) - 1 =
        2 * (Real.log (dedekindZeta_residue (K n)) / Real.log ((discr (K n)).natAbs : ℝ)) +
          err n := by
    filter_upwards [hD.eventually_gt_atTop 1] with n hn
    have hD_nat : 1 < (discr (K n)).natAbs := by exact_mod_cast hn
    rw [brauerSiegelRatio_sub_one_eq (K n) hD_nat]
    simp only [err]
    ring
  constructor
  · intro hBS
    have hsub : Tendsto (fun n ↦ brauerSiegelRatio (K n) - 1) atTop (𝓝 0) := by
      simpa using hBS.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 : Tendsto (fun n ↦ 2 * (Real.log (dedekindZeta_residue (K n)) /
        Real.log ((discr (K n)).natAbs : ℝ))) atTop (𝓝 0) := by
      refine (show Tendsto (fun n ↦ (brauerSiegelRatio (K n) - 1) - err n) atTop (𝓝 0) by
        simpa using hsub.sub herr).congr' ?_
      filter_upwards [hev] with n hn
      linarith
    have hhalf := h2.const_mul (2 : ℝ)⁻¹
    simpa [mul_assoc] using hhalf
  · intro hres
    have hsub : Tendsto (fun n ↦ brauerSiegelRatio (K n) - 1) atTop (𝓝 0) := by
      refine (show Tendsto (fun n ↦ 2 * (Real.log (dedekindZeta_residue (K n)) /
          Real.log ((discr (K n)).natAbs : ℝ)) + err n) atTop (𝓝 0) by
        simpa using (hres.const_mul 2).add herr).congr' ?_
      filter_upwards [hev] with n hn
      exact hn.symm
    have hadd := hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using hadd

/-! ### Part 2: Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness
Counterexamples -/

/-- **Logarithmic upper bound on the Dedekind zeta residue of a quadratic field (in Lean with
standard axioms)**:
every quadratic number field `K` (`[K : ℚ] = 2`) satisfies
`dedekindZeta_residue K ≤ 2 + Real.log ((discr K).natAbs : ℝ)`. -/
theorem dedekindZeta_residue_le_two_add_log_discr_of_finrank_eq_two
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    dedekindZeta_residue K ≤ 2 + Real.log ((discr K).natAbs : ℝ) := by
  have hres_pos := dedekindZeta_residue_pos K
  have hχ_ne :
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (discr K)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ) ≠
        1 :=
    TauCeti.Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK
  have hnorm : ‖(dedekindZeta_residue K : ℂ)‖ = dedekindZeta_residue K := by
    rw [Complex.norm_real, Real.norm_of_nonneg hres_pos.le]
  rw [← hnorm, TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hK]
  exact (DirichletCharacter.norm_LFunction_one_le_one_add_log _ hχ_ne).trans (by linarith)

/-- **Sharp upper half of the quadratic Brauer–Siegel theorem (under standard Lean axioms)**: for
any sequence of
quadratic number fields `(K n)` with `|d_{K n}| → ∞` and every `ε > 0`, eventually
`brauerSiegelRatio (K n) ≤ 1 + ε`. -/
theorem eventually_brauerSiegelRatio_le_one_add_of_finrank_eq_two
    {K : ℕ → Type*} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    (hK : ∀ n, Module.finrank ℚ (K n) = 2)
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, brauerSiegelRatio (K n) ≤ 1 + ε := by
  have hlogD : Tendsto (fun n ↦ Real.log ((discr (K n)).natAbs : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hD
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2add : Tendsto (fun n ↦ 2 + Real.log ((discr (K n)).natAbs : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 hlogD
  have hterm1 : Tendsto (fun n ↦
      Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) /
        (2 + Real.log ((discr (K n)).natAbs : ℝ))) atTop (𝓝 0) :=
    hlog_div.comp h2add
  have hterm2 : Tendsto (fun n ↦
      Real.log 6 / Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogD
  have hbound_lim : Tendsto (fun n ↦
      4 * (Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) /
        (2 + Real.log ((discr (K n)).natAbs : ℝ))) +
      2 * (Real.log 6 / Real.log ((discr (K n)).natAbs : ℝ))) atTop (𝓝 0) := by
    simpa using (hterm1.const_mul 4).add (hterm2.const_mul 2)
  filter_upwards [hD.eventually_gt_atTop 1, hlogD.eventually_ge_atTop 2,
    hbound_lim.eventually (gt_mem_nhds hε)] with n hn1 hn2 hbn
  have hD_nat : 1 < (discr (K n)).natAbs := by exact_mod_cast hn1
  have hlogD_pos : 0 < Real.log ((discr (K n)).natAbs : ℝ) := Real.log_pos hn1
  have hres_le := dedekindZeta_residue_le_two_add_log_discr_of_finrank_eq_two (K n) (hK n)
  have hlog_res_le : Real.log (dedekindZeta_residue (K n)) ≤
      Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) :=
    Real.log_le_log (dedekindZeta_residue_pos (K n)) hres_le
  have hw_le6 : (Units.torsionOrder (K n) : ℝ) ≤ 6 := by
    rcases TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six (K := K n)
      (hK n).le with h | h | h <;> rw [h] <;> norm_num
  have hlogw_le : Real.log (Units.torsionOrder (K n) : ℝ) ≤ Real.log 6 :=
    Real.log_le_log (Nat.cast_pos.mpr (Units.torsionOrder_pos (K n))) hw_le6
  have hr_nonneg : 0 ≤ (nrRealPlaces (K n) : ℝ) * Real.log 2 +
      (nrComplexPlaces (K n) : ℝ) * Real.log (2 * Real.pi) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    positivity
  have hlog_2add_nonneg : 0 ≤ Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) :=
    Real.log_nonneg (by linarith)
  have h2add_pos : 0 < 2 + Real.log ((discr (K n)).natAbs : ℝ) := by linarith
  have hratio_le :
      Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) / Real.log ((discr (K n)).natAbs : ℝ) ≤
        2 * (Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) /
          (2 + Real.log ((discr (K n)).natAbs : ℝ))) := by
    rw [mul_div_assoc', div_le_div_iff₀ hlogD_pos h2add_pos]
    nlinarith
  have hsub := brauerSiegelRatio_sub_one_eq (K n) hD_nat
  have hstep : brauerSiegelRatio (K n) - 1 ≤
      2 * (Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) + Real.log 6) /
        Real.log ((discr (K n)).natAbs : ℝ) := by
    rw [hsub]
    gcongr
    linarith
  have hsplit : 2 * (Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) + Real.log 6) /
      Real.log ((discr (K n)).natAbs : ℝ) =
      2 * (Real.log (2 + Real.log ((discr (K n)).natAbs : ℝ)) /
        Real.log ((discr (K n)).natAbs : ℝ)) +
      2 * (Real.log 6 / Real.log ((discr (K n)).natAbs : ℝ)) := by ring
  linarith

/-- Explicit evaluation on `ℚ`: `brauerSiegelRatio ℚ = 0`. -/
theorem brauerSiegelRatio_rat : brauerSiegelRatio ℚ = 0 := by
  rw [brauerSiegelRatio_def, Rat.classNumber_eq, Units.regulator_rat_eq_one]
  simp

/-- Explicit evaluation on the Gaussian rationals `ℚ(i) = CyclotomicField 4 ℚ`:
`brauerSiegelRatio (CyclotomicField 4 ℚ) = 0`, with genuine nonzero denominator `log 2`. -/
theorem brauerSiegelRatio_cyclotomicFour :
    brauerSiegelRatio (CyclotomicField 4 ℚ) = 0 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  set ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hmin := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hcoe : (hζ.toInteger : CyclotomicField 4 ℚ) = ζ := IsPrimitiveRoot.coe_toInteger hζ
  have hgen : Algebra.adjoin ℚ {(hζ.toInteger : CyclotomicField 4 ℚ)} = ⊤ := by
    rw [hcoe]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrk := TauCeti.NumberField.GaussianRationals.units_rank_eq_zero hmin hgen
  have hcl := TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin hgen
  have hreg : Units.regulator (CyclotomicField 4 ℚ) = 1 :=
    Units.regulator_eq_one_of_rank_eq_zero (CyclotomicField 4 ℚ) hrk
  rw [brauerSiegelRatio_def, hcl, hreg]
  simp

/-- Exact evaluation of `brauerSiegelRatio` on any presentation `K` of `ℚ(√5)` generated by an
algebraic integer `θ` with `minpoly ℤ θ = X² - X - 1`:
`brauerSiegelRatio K = Real.log (Real.log Real.goldenRatio) / Real.log (Real.sqrt 5)`. -/
theorem brauerSiegelRatio_eq_of_minpoly_X_sq_sub_X_sub_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    brauerSiegelRatio K = Real.log (Real.log Real.goldenRatio) / Real.log (Real.sqrt 5) := by
  rw [brauerSiegelRatio_def, TauCeti.NumberField.Sqrt5.classNumber_eq_one hmin hgen,
    TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio hmin hgen,
    TauCeti.NumberField.Sqrt5.discr_eq_five hmin hgen]
  norm_num

/-- Sign witness on the real quadratic field
`ℚ(√5) = AdjoinRoot PaperLib.NumberField.goldenRatioPoly`:
`brauerSiegelRatio (AdjoinRoot PaperLib.NumberField.goldenRatioPoly) < 0` since `h = 1` and
`R = log φ < 1`. -/
theorem brauerSiegelRatio_sqrt_five_lt_zero :
    brauerSiegelRatio (AdjoinRoot PaperLib.NumberField.goldenRatioPoly) < 0 := by
  have hf_monic : PaperLib.NumberField.goldenRatioPoly.Monic := by
    rw [PaperLib.NumberField.goldenRatioPoly_def]
    monicity!
  set r : AdjoinRoot PaperLib.NumberField.goldenRatioPoly :=
    AdjoinRoot.root PaperLib.NumberField.goldenRatioPoly
  have haeval : aeval r PaperLib.NumberField.goldenRatioPoly = 0 :=
    AdjoinRoot.aeval_eq PaperLib.NumberField.goldenRatioPoly ▸ AdjoinRoot.mk_self
  have hroot_sq : r ^ 2 - r - 1 = 0 := by
    have h : aeval (A := AdjoinRoot PaperLib.NumberField.goldenRatioPoly) r
        (X ^ 2 - X - 1 : ℚ[X]) = 0 :=
      congrArg (aeval r) PaperLib.NumberField.goldenRatioPoly_def.symm |>.trans haeval
    rwa [map_sub, map_sub, map_pow, aeval_X, map_one] at h
  have hθ_int : IsIntegral ℤ r :=
    ⟨X ^ 2 - X - 1, by monicity!, by
      rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      exact hroot_sq⟩
  let θ : 𝓞 (AdjoinRoot PaperLib.NumberField.goldenRatioPoly) := ⟨r, hθ_int⟩
  have hgen : Algebra.adjoin ℚ {(θ : AdjoinRoot PaperLib.NumberField.goldenRatioPoly)} = ⊤ :=
    (AdjoinRoot.powerBasis hf_monic.ne_zero).adjoin_gen_eq_top
  have hminQ : minpoly ℚ r = PaperLib.NumberField.goldenRatioPoly :=
    (minpoly.eq_of_irreducible_of_monic
      PaperLib.NumberField.irreducible_goldenRatioPoly haeval hf_monic).symm
  have hmin : minpoly ℤ θ = X ^ 2 - X - 1 := by
    apply map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    have hmap := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int).symm
    have hθ_eq : minpoly ℤ r = minpoly ℤ θ :=
      minpoly.algHom_eq
        (IsScalarTower.toAlgHom ℤ (𝓞 (AdjoinRoot PaperLib.NumberField.goldenRatioPoly))
          (AdjoinRoot PaperLib.NumberField.goldenRatioPoly))
        RingOfIntegers.coe_injective θ
    rw [← hθ_eq, hmap, hminQ, PaperLib.NumberField.goldenRatioPoly_def]
    simp
  rw [brauerSiegelRatio_eq_of_minpoly_X_sq_sub_X_sub_one hmin hgen]
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hφ_lt_exp : Real.goldenRatio < Real.exp 1 := by
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [Real.goldenRatio]
    linarith
  have hlogφ_lt_one : Real.log Real.goldenRatio < 1 := by
    calc Real.log Real.goldenRatio < Real.log (Real.exp 1) :=
          Real.log_lt_log (zero_lt_one.trans Real.one_lt_goldenRatio) hφ_lt_exp
      _ = 1 := Real.log_exp 1
  have hnum_neg : Real.log (Real.log Real.goldenRatio) < 0 :=
    Real.log_neg hlogφ_pos hlogφ_lt_one
  have hden_pos : 0 < Real.log (Real.sqrt 5) :=
    Real.log_pos (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- Exact evaluation on the imaginary quadratic field `ℚ(√-5)`:
`brauerSiegelRatio (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = Real.log 2 / Real.log (Real.sqrt 20)`. -/
theorem brauerSiegelRatio_sqrt_neg_five_eq :
    brauerSiegelRatio (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) =
      Real.log 2 / Real.log (Real.sqrt 20) := by
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  have hdiscr : discr (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = -20 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf (by decide)]
    norm_num
  have htc : IsTotallyComplex (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hreg : Units.regulator (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 1 :=
    Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two _
      (QuadraticAlgebra.finrank_eq_two _ _)
  rw [brauerSiegelRatio_def, TauCeti.NumberField.SqrtNegFive.classNumber_eq_two, hreg, hdiscr]
  norm_num

/-- Sign witness on the imaginary quadratic field `ℚ(√-5)`:
`0 < brauerSiegelRatio (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)` since `h = 2`, `R = 1`, and
`|d| = 20`. -/
theorem brauerSiegelRatio_sqrt_neg_five_pos :
    0 < brauerSiegelRatio (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) := by
  rw [brauerSiegelRatio_sqrt_neg_five_eq]
  refine div_pos (Real.log_pos (by norm_num)) (Real.log_pos ?_)
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- **Hypothesis-sharpness counterexample (discriminant growth cannot be dropped, `|d_K| = 1`)**:
the constant sequence `K n = ℚ` is Galois of fixed degree `1`, yet its Brauer–Siegel ratio is
constantly `0` and does not tend to `1`. -/
theorem not_tendsto_brauerSiegelRatio_const_rat :
    ¬ Tendsto (fun _ : ℕ ↦ brauerSiegelRatio ℚ) atTop (𝓝 1) := by
  intro h
  have h0 : Tendsto (fun _ : ℕ ↦ brauerSiegelRatio ℚ) atTop (𝓝 0) := by
    simp [brauerSiegelRatio_rat]
  exact zero_ne_one (tendsto_nhds_unique h0 h)

/-- **Hypothesis-sharpness counterexample (discriminant growth cannot be dropped even with
`|d_K| > 1` and `IsGalois ℚ K`)**: `CyclotomicField 4 ℚ` is Galois over `ℚ` with
`1 < (discr (CyclotomicField 4 ℚ)).natAbs`, yet its constant sequence has Brauer–Siegel ratio `0`
and does not tend to `1`. -/
theorem not_tendsto_brauerSiegelRatio_const_cyclotomicFour :
    1 < (discr (CyclotomicField 4 ℚ)).natAbs ∧
      IsGalois ℚ (CyclotomicField 4 ℚ) ∧
      ¬ Tendsto (fun _ : ℕ ↦ brauerSiegelRatio (CyclotomicField 4 ℚ)) atTop (𝓝 1) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  refine ⟨?_, IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ), ?_⟩
  · rw [WorkedExamples.discr_cyclotomicField_four]
    decide
  · intro h
    have h0 : Tendsto (fun _ : ℕ ↦ brauerSiegelRatio (CyclotomicField 4 ℚ)) atTop (𝓝 0) := by
      simp [brauerSiegelRatio_cyclotomicFour]
    exact zero_ne_one (tendsto_nhds_unique h0 h)

/-! ### Part 3: The Brauer–Siegel Theorem -/

/-- **The Brauer–Siegel theorem** (Siegel 1935, *Acta Arith.* 1, 83–86; Brauer 1947, *Amer. J.
Math.* 69, 243–250): for every `ε > 0`, there exist `δ > 0` and `D₀ > 1` such that every Galois
number field `K / ℚ` with `D₀ ≤ |d_K|` and `[K : ℚ] / log |d_K| ≤ δ` satisfies
`|log(h_K * R_K) / log(√|d_K|) - 1| ≤ ε`. -/
theorem brauerSiegel.{u} :
  ∀ {ε : ℝ}, 0 < ε →
    ∃ δ > 0, ∃ D₀ > (1 : ℝ),
      ∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K],
        D₀ ≤ ((NumberField.discr K).natAbs : ℝ) →
        (Module.finrank ℚ K : ℝ) / Real.log ((NumberField.discr K).natAbs : ℝ) ≤ δ →
        |NumberField.brauerSiegelRatio K - 1| ≤ ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, D₁, hD₁, hres⟩ :=
    BrauerSiegel.abs_log_dedekindZeta_residue_div_log_discr_le.{u} (ε := ε / 4) (by linarith)
  set C : ℝ := 4 + Real.log 2 + Real.log (2 * Real.pi)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hC_pos : 0 < C := by linarith
  refine ⟨min δ₁ (ε / (4 * C)), lt_min hδ₁ (by positivity), max D₁ 2,
    lt_of_lt_of_le (by norm_num) (le_max_right D₁ 2), ?_⟩
  intro K _ _ _ hD_ge hd_le
  have hD_ge_D₁ : D₁ ≤ ((discr K).natAbs : ℝ) := (le_max_left _ _).trans hD_ge
  have hD_ge_two : (2 : ℝ) ≤ ((discr K).natAbs : ℝ) := (le_max_right _ _).trans hD_ge
  have hD_gt_one : 1 < (discr K).natAbs := by
    have : (1 : ℝ) < ((discr K).natAbs : ℝ) := by linarith
    exact_mod_cast this
  have hlogD_pos : 0 < Real.log ((discr K).natAbs : ℝ) := Real.log_pos (by linarith)
  have hres_K : |Real.log (dedekindZeta_residue K) / Real.log ((discr K).natAbs : ℝ)| ≤ ε / 4 :=
    hres K hD_ge_D₁ (hd_le.trans (min_le_left _ _))
  have hsig_K :
      |(Real.log (Units.torsionOrder K : ℝ) - (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)) /
        Real.log ((discr K).natAbs : ℝ)| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos hlogD_pos]
    have h1 := abs_torsion_signature_term_le K
    have h2 : |Real.log (Units.torsionOrder K : ℝ) - (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)| /
        Real.log ((discr K).natAbs : ℝ) ≤
        C * ((Module.finrank ℚ K : ℝ) / Real.log ((discr K).natAbs : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 hlogD_pos.le
    have h3 : C * ((Module.finrank ℚ K : ℝ) / Real.log ((discr K).natAbs : ℝ)) ≤
        C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left (hd_le.trans (min_le_right _ _)) hC_pos.le
    have h4 : C * (ε / (4 * C)) = ε / 4 := by field_simp [hC_pos.ne']
    linarith
  rw [brauerSiegelRatio_sub_one_eq K hD_gt_one]
  have hsplit :
      2 * (Real.log (dedekindZeta_residue K) + Real.log (Units.torsionOrder K : ℝ) -
        (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)) /
        Real.log ((discr K).natAbs : ℝ) =
      2 * (Real.log (dedekindZeta_residue K) / Real.log ((discr K).natAbs : ℝ)) +
      2 * ((Real.log (Units.torsionOrder K : ℝ) - (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)) /
        Real.log ((discr K).natAbs : ℝ)) := by
    ring
  rw [hsplit]
  have htri := abs_add_le
    (2 * (Real.log (dedekindZeta_residue K) / Real.log ((discr K).natAbs : ℝ)))
    (2 * ((Real.log (Units.torsionOrder K : ℝ) - (nrRealPlaces K : ℝ) * Real.log 2 -
      (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)) /
      Real.log ((discr K).natAbs : ℝ)))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

/-! ### Part 4: Standard Consequences -/

/-- **Sequence Brauer–Siegel theorem**: along any sequence `(K n)` of Galois number fields over `ℚ`
with `|d_{K n}| → ∞` and `[K n : ℚ] / log |d_{K n}| → 0`, the Brauer–Siegel ratio
`brauerSiegelRatio (K n)` tends to `1`. -/
theorem tendsto_brauerSiegelRatio_one.{u} {K : ℕ → Type u} [∀ n, Field (K n)]
    [∀ n, NumberField (K n)] [∀ n, IsGalois ℚ (K n)]
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun n ↦ (Module.finrank ℚ (K n) : ℝ) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ brauerSiegelRatio (K n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, D₀, _, hBS⟩ := brauerSiegel.{u} (half_pos hε)
  have hev : ∀ᶠ n in atTop,
      D₀ ≤ ((discr (K n)).natAbs : ℝ) ∧
        (Module.finrank ℚ (K n) : ℝ) / Real.log ((discr (K n)).natAbs : ℝ) ≤ δ := by
    filter_upwards [hD.eventually_ge_atTop D₀, hd.eventually (gt_mem_nhds hδ)] with n hnD hnd
    exact ⟨hnD, hnd.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hnD, hnd⟩ := hN n hn
  rw [Real.dist_eq]
  exact (hBS (K n) hnD hnd).trans_lt (half_lt_self hε)

/-- **Dedekind zeta residue asymptotic**: along any sequence `(K n)` of Galois number fields over
`ℚ` with `|d_{K n}| → ∞` and `[K n : ℚ] / log |d_{K n}| → 0`,
`Real.log (dedekindZeta_residue (K n)) / Real.log |d_{K n}| → 0`. -/
theorem tendsto_log_dedekindZeta_residue_div_log_discr {K : ℕ → Type*} [∀ n, Field (K n)]
    [∀ n, NumberField (K n)] [∀ n, IsGalois ℚ (K n)]
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun n ↦ (Module.finrank ℚ (K n) : ℝ) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (dedekindZeta_residue (K n)) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0) :=
  (tendsto_brauerSiegelRatio_one_iff_tendsto_log_dedekindZeta_residue hD hd).mp
    (tendsto_brauerSiegelRatio_one hD hd)

/-- **Brauer–Siegel power envelopes**: along any sequence `(K n)` of Galois number fields over `ℚ`
with `|d_{K n}| → ∞` and `[K n : ℚ] / log |d_{K n}| → 0`, for every `ε > 0`, eventually
`|d_{K n}| ^ (1 / 2 - ε) ≤ h_{K n} * R_{K n} ≤ |d_{K n}| ^ (1 / 2 + ε)`. -/
theorem eventually_rpow_le_classNumber_mul_regulator_le {K : ℕ → Type*} [∀ n, Field (K n)]
    [∀ n, NumberField (K n)] [∀ n, IsGalois ℚ (K n)]
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun n ↦ (Module.finrank ℚ (K n) : ℝ) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ((discr (K n)).natAbs : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤
        (classNumber (K n) : ℝ) * Units.regulator (K n) ∧
      (classNumber (K n) : ℝ) * Units.regulator (K n) ≤
        ((discr (K n)).natAbs : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hBS := tendsto_brauerSiegelRatio_one hD hd
  have h2ε : 0 < 2 * ε := by positivity
  have hdist : ∀ᶠ n in atTop, |brauerSiegelRatio (K n) - 1| < 2 * ε := by
    filter_upwards [hBS.eventually (Metric.ball_mem_nhds 1 h2ε)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  filter_upwards [hD.eventually_gt_atTop 1, hdist] with n hn1 hnd
  have hD_pos : (0 : ℝ) < ((discr (K n)).natAbs : ℝ) := zero_lt_one.trans hn1
  have hlogD_pos : 0 < Real.log ((discr (K n)).natAbs : ℝ) := Real.log_pos hn1
  have hlog_sqrt : Real.log (Real.sqrt ((discr (K n)).natAbs : ℝ)) =
      Real.log ((discr (K n)).natAbs : ℝ) / 2 := Real.log_sqrt hD_pos.le
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt ((discr (K n)).natAbs : ℝ)) := by
    rw [hlog_sqrt]
    exact half_pos hlogD_pos
  have hhR_pos : 0 < (classNumber (K n) : ℝ) * Units.regulator (K n) :=
    mul_pos (Nat.cast_pos.mpr (classNumber_pos (K n))) (Units.regulator_pos (K n))
  rw [abs_lt] at hnd
  rw [brauerSiegelRatio_def] at hnd
  have hlo : Real.log ((discr (K n)).natAbs : ℝ) * ((1 : ℝ) / 2 - ε) ≤
      Real.log ((classNumber (K n) : ℝ) * Units.regulator (K n)) := by
    have h1 : (1 - 2 * ε) * Real.log (Real.sqrt ((discr (K n)).natAbs : ℝ)) ≤
        Real.log ((classNumber (K n) : ℝ) * Units.regulator (K n)) :=
      (le_div_iff₀ hlog_sqrt_pos).mp (by linarith)
    rw [hlog_sqrt] at h1
    linarith
  have hhi : Real.log ((classNumber (K n) : ℝ) * Units.regulator (K n)) ≤
      Real.log ((discr (K n)).natAbs : ℝ) * ((1 : ℝ) / 2 + ε) := by
    have h1 : Real.log ((classNumber (K n) : ℝ) * Units.regulator (K n)) ≤
        (1 + 2 * ε) * Real.log (Real.sqrt ((discr (K n)).natAbs : ℝ)) :=
      (div_le_iff₀ hlog_sqrt_pos).mp (by linarith)
    rw [hlog_sqrt] at h1
    linarith
  rw [Real.rpow_def_of_pos hD_pos, Real.rpow_def_of_pos hD_pos]
  exact ⟨(Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log hhR_pos),
    (Real.exp_log hhR_pos).symm.trans_le (Real.exp_le_exp.mpr hhi)⟩

/-- **Fixed-degree Galois Brauer–Siegel theorem**: along any sequence `(K n)` of Galois number
fields of constant degree `d` over `ℚ` with `|d_{K n}| → ∞`, the Brauer–Siegel ratio
`brauerSiegelRatio (K n)` tends to `1`. -/
theorem tendsto_brauerSiegelRatio_one_of_finrank_eq {d : ℕ} {K : ℕ → Type*}
    [∀ n, Field (K n)] [∀ n, NumberField (K n)] [∀ n, IsGalois ℚ (K n)]
    (hdeg : ∀ n, Module.finrank ℚ (K n) = d)
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ brauerSiegelRatio (K n)) atTop (𝓝 1) := by
  have hd : Tendsto (fun n ↦ (Module.finrank ℚ (K n) : ℝ) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0) := by
    simpa [hdeg] using
      (tendsto_const_nhds (x := (d : ℝ))).div_atTop (Real.tendsto_log_atTop.comp hD)
  exact tendsto_brauerSiegelRatio_one hD hd

/-- **Imaginary quadratic logarithmic class-number growth**: along any sequence `(K n)` of
imaginary quadratic fields (`[K n : ℚ] = 2`, `IsTotallyComplex (K n)`) with `|d_{K n}| → ∞`,
`Real.log (classNumber (K n) : ℝ) / Real.log (Real.sqrt ((discr (K n)).natAbs : ℝ)) → 1`. -/
theorem tendsto_log_classNumber_div_log_sqrt_discr_of_isTotallyComplex {K : ℕ → Type*}
    [∀ n, Field (K n)] [∀ n, NumberField (K n)] [∀ n, IsTotallyComplex (K n)]
    (hK : ∀ n, Module.finrank ℚ (K n) = 2)
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ Real.log (classNumber (K n) : ℝ) /
      Real.log (Real.sqrt ((discr (K n)).natAbs : ℝ))) atTop (𝓝 1) := by
  have hquad : ∀ n, Algebra.IsQuadraticExtension ℚ (K n) := fun n ↦ ⟨hK n⟩
  have hgal : ∀ n, IsGalois ℚ (K n) := fun n ↦ inferInstance
  refine (tendsto_brauerSiegelRatio_one_of_finrank_eq hK hD).congr fun n ↦ ?_
  rw [brauerSiegelRatio_def,
    Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two (K n) (hK n),
    mul_one]

/-- **Class-number divergence for imaginary quadratic fields**: along any sequence `(K n)` of
imaginary quadratic fields with `|d_{K n}| → ∞`, `classNumber (K n) → ∞`. -/
theorem tendsto_classNumber_atTop_of_isTotallyComplex {K : ℕ → Type*}
    [∀ n, Field (K n)] [∀ n, NumberField (K n)] [∀ n, IsTotallyComplex (K n)]
    (hK : ∀ n, Module.finrank ℚ (K n) = 2)
    (hD : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ classNumber (K n)) atTop atTop := by
  have hquad : ∀ n, Algebra.IsQuadraticExtension ℚ (K n) := fun n ↦ ⟨hK n⟩
  have hgal : ∀ n, IsGalois ℚ (K n) := fun n ↦ inferInstance
  have hd : Tendsto (fun n ↦ (Module.finrank ℚ (K n) : ℝ) /
      Real.log ((discr (K n)).natAbs : ℝ)) atTop (𝓝 0) := by
    simpa [hK] using
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (Real.tendsto_log_atTop.comp hD)
  have hpow := eventually_rpow_le_classNumber_mul_regulator_le hD hd (ε := (1 : ℝ) / 4)
    (by norm_num)
  have hrpow_top : Tendsto (fun n ↦ ((discr (K n)).natAbs : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hD
  have hreal_top : Tendsto (fun n ↦ (classNumber (K n) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hrpow_top
    filter_upwards [hpow] with n hn
    have hreg := Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two (K n) (hK n)
    have hexp : (1 : ℝ) / 2 - 1 / 4 = 1 / 4 := by norm_num
    rw [hexp, hreg, mul_one] at hn
    exact hn.1
  exact tendsto_natCast_atTop_iff.mp hreal_top

end NumberField

namespace QuadraticAlgebra

/-- **Heilbronn's finiteness theorem (1934)**: for every `H : ℕ`, there are only finitely many
squarefree positive integers `d : ℕ+` such that the imaginary quadratic field `ℚ(√(-d))` has
class number at most `H`. -/
theorem finite_setOf_squarefree_neg_classNumber_le (H : ℕ) :
    {d : ℕ+ | Squarefree (d : ℕ) ∧
      NumberField.classNumber (QuadraticAlgebra ℚ ((-(d : ℕ) : ℤ) : ℚ) 0) ≤ H}.Finite := by
  obtain ⟨δ, hδ, D₀, hD₀, hBS⟩ := NumberField.brauerSiegel.{0} (ε := (1 : ℝ) / 2) (by norm_num)
  let M : ℝ := max (max D₀ (Real.exp (2 / δ))) ((H : ℝ) ^ 4)
  let N : ℕ := Nat.ceil M
  refine Set.Finite.subset (s := {d : ℕ+ | (d : ℕ) ≤ N}) ?_ fun d ⟨hsf, hH⟩ ↦ ?_
  · exact (Set.finite_Iic N).preimage (fun a _ b _ hab ↦ PNat.eq hab)
  · by_contra hgt
    simp only [Set.mem_ofPred_eq, not_le] at hgt
    let K := QuadraticAlgebra ℚ ((-(d : ℕ) : ℤ) : ℚ) 0
    have hK_deg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
    have htc : NumberField.IsTotallyComplex K :=
      QuadraticAlgebra.isTotallyComplex_iff.mpr (by simp)
    have hreg : NumberField.Units.regulator K = 1 :=
      NumberField.Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two K hK_deg
    have hsfZ : Squarefree (-(d : ℕ) : ℤ) :=
      (Int.squarefree_natAbs.mp (by simpa using hsf))
    have hd_le_discr : (d : ℕ) ≤ (NumberField.discr K).natAbs := by
      by_cases h4 : (-(d : ℕ) : ℤ) % 4 = 1
      · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsfZ h4]
        simp
      · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsfZ h4]
        simp [Int.natAbs_mul]
    have hM_lt_d : M < (d : ℝ) :=
      (Nat.le_ceil M).trans_lt (by exact_mod_cast hgt)
    have hM_lt_D : M < ((NumberField.discr K).natAbs : ℝ) :=
      hM_lt_d.trans_le (by exact_mod_cast hd_le_discr)
    have hD_ge_D₀ : D₀ ≤ ((NumberField.discr K).natAbs : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hM_lt_D.le
    have hD_ge_exp : Real.exp (2 / δ) ≤ ((NumberField.discr K).natAbs : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hM_lt_D.le
    have hD_gt_one : (1 : ℝ) < ((NumberField.discr K).natAbs : ℝ) := hD₀.trans_le hD_ge_D₀
    have hlogD_pos : 0 < Real.log ((NumberField.discr K).natAbs : ℝ) := Real.log_pos hD_gt_one
    have hdeg_div : (Module.finrank ℚ K : ℝ) / Real.log ((NumberField.discr K).natAbs : ℝ) ≤ δ := by
      rw [hK_deg, Nat.cast_ofNat, div_le_iff₀ hlogD_pos]
      have hlog_ge : 2 / δ ≤ Real.log ((NumberField.discr K).natAbs : ℝ) := by
        calc 2 / δ = Real.log (Real.exp (2 / δ)) := (Real.log_exp _).symm
          _ ≤ Real.log ((NumberField.discr K).natAbs : ℝ) :=
            Real.log_le_log (Real.exp_pos _) hD_ge_exp
      exact (div_le_iff₀ hδ).mp hlog_ge |> fun h ↦ by linarith
    have habs := hBS K hD_ge_D₀ hdeg_div
    have hge_half : (1 : ℝ) / 2 ≤ NumberField.brauerSiegelRatio K := by
      linarith [(abs_le.mp habs).1]
    rw [NumberField.brauerSiegelRatio_def, hreg, mul_one,
      Real.log_sqrt (zero_lt_one.trans hD_gt_one).le] at hge_half
    have hlogh : Real.log ((NumberField.discr K).natAbs : ℝ) / 4 ≤
        Real.log (NumberField.classNumber K : ℝ) := by
      have h1 := (le_div_iff₀ (half_pos hlogD_pos)).mp hge_half
      linarith
    have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) := zero_lt_one.trans hD_gt_one
    have hh_pos : (0 : ℝ) < (NumberField.classNumber K : ℝ) :=
      Nat.cast_pos.mpr (NumberField.classNumber_pos K)
    have hpow_le_h : ((NumberField.discr K).natAbs : ℝ) ^ ((1 : ℝ) / 4) ≤
        (NumberField.classNumber K : ℝ) := by
      rw [Real.rpow_def_of_pos hD_pos]
      calc Real.exp (Real.log ((NumberField.discr K).natAbs : ℝ) * (1 / 4))
          ≤ Real.exp (Real.log (NumberField.classNumber K : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (NumberField.classNumber K : ℝ) := Real.exp_log hh_pos
    have hpow_le_H : ((NumberField.discr K).natAbs : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) :=
      hpow_le_h.trans (by exact_mod_cast hH)
    have hD_le_H4 : ((NumberField.discr K).natAbs : ℝ) ≤ (H : ℝ) ^ 4 := by
      have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hD_pos.le _) hpow_le_H 4
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le] at h4
      simpa using h4
    have hH4_lt_D : (H : ℝ) ^ 4 < ((NumberField.discr K).natAbs : ℝ) :=
      (le_max_right _ _).trans_lt hM_lt_D
    linarith

end QuadraticAlgebra

namespace TauCeti.Multiquadratic

private lemma discr_quadraticAlgebra_eq_of_isFundamentalDiscr {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] :
    NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D := by
  have hmod := hD.emod_four_eq_zero_or_one
  let O := TauCeti.QuadraticOrder.numberFieldOrder D hmod
  have hmax : O =
      TauCeti.GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff D hmod).mpr hD
  have hidx : O.index = 1 := O.index_eq_one_iff.mpr hmax
  have hdisc := O.discr_eq_index_sq_mul
  rw [TauCeti.QuadraticOrder.numberFieldOrder_discr, hidx] at hdisc
  simpa using hdisc.symm

private lemma lFunction_fundamentalDiscriminantCharCast_congr {D₁ D₂ : ℤ}
    [NeZero D₁.natAbs] [NeZero D₂.natAbs] (h₁ : Int.IsFundamentalDiscr D₁)
    (h₂ : Int.IsFundamentalDiscr D₂) (heq : D₁ = D₂) (s : ℂ) :
    (fundamentalDiscriminantCharCast ℂ D₁ h₁).LFunction s =
      (fundamentalDiscriminantCharCast ℂ D₂ h₂).LFunction s := by
  subst heq
  rfl

private lemma exists_quadraticField_discr_eq_and_dedekindZeta_residue_eq {D : ℤ}
    [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Module.finrank ℚ K = 2 ∧
      NumberField.discr K = D ∧
      (NumberField.dedekindZeta_residue K : ℂ) =
        (fundamentalDiscriminantCharCast ℂ D hD).LFunction 1 := by
  have hnsqZ : ¬ IsSquare D := fun h ↦ hD.not_isSquare_rat hD1 (h.map (Int.castRingHom ℚ))
  have : Fact (¬ IsSquare D) := ⟨hnsqZ⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr K = D := discr_quadraticAlgebra_eq_of_isFundamentalDiscr hD
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdeg, hdiscr, ?_⟩
  have hres := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one (K := K) hdeg
  have hchar :
      (fundamentalDiscriminantChar (NumberField.discr K)
        (isFundamentalDiscr_discr hdeg)).ringHomComp (Int.castRingHom ℂ) =
      fundamentalDiscriminantCharCast ℂ (NumberField.discr K) (isFundamentalDiscr_discr hdeg) := by
    ext a
    simp [fundamentalDiscriminantCharCast_apply]
  rw [hchar] at hres
  exact hres.trans (lFunction_fundamentalDiscriminantCharCast_congr _ hD hdiscr 1)

/-- **Siegel's lower bound on $L(1, \chi_D)$ (real-part form, 1935)**: for every `ε > 0`, there
exists `C > 0` such that every fundamental discriminant `D ≠ 1` satisfies
`C * |D| ^ (-ε) ≤ (L(1, χ_D)).re`. -/
theorem exists_pos_mul_rpow_le_LFunction_one_fundamentalDiscriminantChar {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D ≠ 1 →
      C * (D.natAbs : ℝ) ^ (-ε) ≤
        ((fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re := by
  classical
  obtain ⟨δ, hδ, D₀, hD₀, hBS⟩ :=
    NumberField.brauerSiegel.{0} (ε := 2 * ε) (by positivity)
  let M : ℝ := max D₀ (Real.exp (2 / δ))
  let B : ℕ := Nat.ceil M
  let S : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun D ↦ Int.IsFundamentalDiscr D ∧ D ≠ 1
  let f : ℤ → ℝ := fun D ↦
    if h : Int.IsFundamentalDiscr D ∧ D ≠ 1 then
      have : NeZero D.natAbs := h.1.neZero_natAbs
      ((fundamentalDiscriminantCharCast ℂ D h.1).LFunction 1).re / (D.natAbs : ℝ) ^ (-ε)
    else 1 / 6
  let T : Finset ℝ := insert ((1 : ℝ) / 6) (S.image f)
  have hT_nonempty : T.Nonempty := Finset.insert_nonempty _ _
  let C : ℝ := T.inf' hT_nonempty id
  have hC_pos : 0 < C := by
    rw [Finset.lt_inf'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · norm_num
    · obtain ⟨D, hDS, rfl⟩ := Finset.mem_image.mp hyS
      have hD_prop : Int.IsFundamentalDiscr D ∧ D ≠ 1 := (Finset.mem_filter.mp hDS).2
      dsimp only [f, id_eq]
      split_ifs
      have : NeZero D.natAbs := hD_prop.1.neZero_natAbs
      have hLpos := fundamentalDiscriminantCharCast_LFunction_pos hD_prop.1 hD_prop.2 le_rfl
      have hre_pos : 0 < ((fundamentalDiscriminantCharCast ℂ D hD_prop.1).LFunction 1).re :=
        (Complex.lt_def.mp hLpos).1
      have hD_pos : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (NeZero.pos D.natAbs)
      exact div_pos hre_pos (Real.rpow_pos_of_pos hD_pos (-ε))
  refine ⟨C, hC_pos, fun D hne hD hD1 ↦ ?_⟩
  have hD_pos : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (NeZero.pos D.natAbs)
  have hrpow_pos : 0 < (D.natAbs : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hD_pos (-ε)
  by_cases hlarge : M ≤ (D.natAbs : ℝ)
  · obtain ⟨K, _, _, _, hdeg, hdiscr, hres⟩ :=
      exists_quadraticField_discr_eq_and_dedekindZeta_residue_eq hD hD1
    have hre_eq : ((fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re =
        NumberField.dedekindZeta_residue K := by
      have := congrArg Complex.re hres
      simpa using this.symm
    have hD_ge_D₀ : D₀ ≤ ((NumberField.discr K).natAbs : ℝ) := by
      rw [hdiscr]
      exact (le_max_left _ _).trans hlarge
    have hD_ge_exp : Real.exp (2 / δ) ≤ ((NumberField.discr K).natAbs : ℝ) := by
      rw [hdiscr]
      exact (le_max_right _ _).trans hlarge
    have hD_gt_one : (1 : ℝ) < ((NumberField.discr K).natAbs : ℝ) := hD₀.trans_le hD_ge_D₀
    have hD_nat : 1 < (NumberField.discr K).natAbs := by exact_mod_cast hD_gt_one
    have hlogD_pos : 0 < Real.log ((NumberField.discr K).natAbs : ℝ) := Real.log_pos hD_gt_one
    have hdeg_div : (Module.finrank ℚ K : ℝ) /
        Real.log ((NumberField.discr K).natAbs : ℝ) ≤ δ := by
      rw [hdeg, Nat.cast_ofNat, div_le_iff₀ hlogD_pos]
      have hlog_ge : 2 / δ ≤ Real.log ((NumberField.discr K).natAbs : ℝ) := by
        calc 2 / δ = Real.log (Real.exp (2 / δ)) := (Real.log_exp _).symm
          _ ≤ Real.log ((NumberField.discr K).natAbs : ℝ) :=
            Real.log_le_log (Real.exp_pos _) hD_ge_exp
      exact (div_le_iff₀ hδ).mp hlog_ge |> fun h ↦ by linarith
    have habs := hBS K hD_ge_D₀ hdeg_div
    have hsub_ge : -(2 * ε) ≤ NumberField.brauerSiegelRatio K - 1 := (abs_le.mp habs).1
    rw [NumberField.brauerSiegelRatio_sub_one_eq K hD_nat] at hsub_ge
    have hw_le6 : (NumberField.Units.torsionOrder K : ℝ) ≤ 6 := by
      rcases TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six (K := K)
        hdeg.le with h | h | h <;> rw [h] <;> norm_num
    have hlogw_le : Real.log (NumberField.Units.torsionOrder K : ℝ) ≤ Real.log 6 :=
      Real.log_le_log (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)) hw_le6
    have hr_nonneg : 0 ≤ (nrRealPlaces K : ℝ) * Real.log 2 +
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      positivity
    have hmul := (le_div_iff₀ hlogD_pos).mp hsub_ge
    have hlog_res_ge : -ε * Real.log ((NumberField.discr K).natAbs : ℝ) - Real.log 6 ≤
        Real.log (NumberField.dedekindZeta_residue K) := by linarith
    have hsixth_le : ((1 : ℝ) / 6) * (D.natAbs : ℝ) ^ (-ε) ≤
        NumberField.dedekindZeta_residue K := by
      rw [Real.rpow_def_of_pos hD_pos]
      have hLHS : ((1 : ℝ) / 6) * Real.exp (Real.log (D.natAbs : ℝ) * (-ε)) =
          Real.exp (-ε * Real.log ((NumberField.discr K).natAbs : ℝ) - Real.log 6) := by
        rw [hdiscr, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 6),
          mul_comm (-ε) (Real.log (D.natAbs : ℝ))]
        ring
      rw [hLHS]
      exact (Real.exp_le_exp.mpr hlog_res_ge).trans_eq
        (Real.exp_log (NumberField.dedekindZeta_residue_pos K))
    have hC_le_sixth : C ≤ (1 : ℝ) / 6 :=
      Finset.inf'_le (f := id) (Finset.mem_insert_self _ _)
    rw [hre_eq]
    exact (mul_le_mul_of_nonneg_right hC_le_sixth hrpow_pos.le).trans hsixth_le
  · push Not at hlarge
    have hnatAbs_le : D.natAbs ≤ B := by
      have hlt : (D.natAbs : ℝ) < (B : ℝ) := hlarge.trans_le (Nat.le_ceil M)
      exact (Nat.cast_lt.mp hlt).le
    have hDS : D ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hD, hD1⟩
      have habs_le : |D| ≤ (B : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hnatAbs_le
      exact abs_le.mp habs_le
    have hC_le_f : C ≤ f D :=
      Finset.inf'_le (f := id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hDS))
    have hfD : f D = ((fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re /
        (D.natAbs : ℝ) ^ (-ε) := by
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact absurd ⟨hD, hD1⟩ h
    rw [hfD, le_div_iff₀ hrpow_pos] at hC_le_f
    exact hC_le_f

/-- **Siegel's lower bound on $L(1, \chi_D)$ (complex-norm form, 1935)**: for every `ε > 0`, there
exists `C > 0` such that every fundamental discriminant `D ≠ 1` satisfies
`C * |D| ^ (-ε) ≤ ‖L(1, χ_D)‖`. -/
theorem exists_pos_mul_rpow_le_norm_LFunction_one_fundamentalDiscriminantChar {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D ≠ 1 →
      C * (D.natAbs : ℝ) ^ (-ε) ≤
        ‖(fundamentalDiscriminantCharCast ℂ D hD).LFunction 1‖ := by
  obtain ⟨C, hC, h⟩ := exists_pos_mul_rpow_le_LFunction_one_fundamentalDiscriminantChar hε
  exact ⟨C, hC, fun D _ hD hD1 ↦ (h D hD hD1).trans (Complex.re_le_norm _)⟩

end TauCeti.Multiquadratic
