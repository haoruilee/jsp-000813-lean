module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Completed Dedekind Zeta Functions and the Dedekind Riemann Hypothesis

This module defines the canonical entire completed Dedekind zeta function `NumberField.dedekindXi`
for an arbitrary number field `K`, establishes its analytic, functional-equation, positivity,
Schwarz-reflection, rational-agreement, strip-confinement, and order-at-most-`1` properties under
standard Lean axioms
, and formulates the canonical open-conjecture predicates `NumberField.RiemannHypothesis K` and
`DedekindRiemannHypothesis` (`PaperLib/CONJECTURES.md` pattern).

## Main declarations

- `NumberField.dedekindXi`, `NumberField.dedekindXi_def`: entire completed Dedekind zeta function
  $\xi_K(s) = \frac{1}{2} s(s - 1)\Lambda_{K,0}(s) + F_0(K) = \frac{1}{2} s(s - 1)\Lambda_K(s)$.
- `NumberField.differentiable_dedekindXi`, `NumberField.analyticOnNhd_dedekindXi`,
  `NumberField.continuous_dedekindXi`, `NumberField.dedekindXi_one_sub`,
  `NumberField.dedekindXi_half_sub`, `NumberField.dedekindXi_zero`, `NumberField.dedekindXi_one`,
  `NumberField.dedekindXi_zero_ne_zero`, `NumberField.dedekindXi_one_ne_zero`,
  `NumberField.dedekindXi_ofReal_im_eq_zero`, `NumberField.dedekindXi_conj`,
  `NumberField.dedekindXi_criticalLine_im_eq_zero`: entireness, functional equation, endpoint
  values, real-axis reality, Schwarz reflection, and critical-line reality.
- `NumberField.dedekindXi_eq_mul_completedDedekindZeta`,
  `NumberField.dedekindXi_eq_mul_dedekindZetaMulSubOne`,
  `NumberField.dedekindXi_eq_mul_dedekindZetaCont`, `NumberField.dedekindXi_eq_mul_dedekindZetaC`,
  `NumberField.dedekindXi_eq_mul_dedekindZeta`, `NumberField.dedekindXi_real_pos_of_one_lt`,
  `NumberField.dedekindXi_ne_zero_fn`, `NumberField.dedekindXi_rat_eq_riemannXi`: Gamma–zeta
  factorizations, positivity on $(1, \infty)$, and specialization $\xi_{\mathbb{Q}}(s) = \xi(s)$.
- `NumberField.dedekindXi_ne_zero_of_one_le_re`, `NumberField.dedekindXi_ne_zero_of_re_le_zero`,
  `NumberField.re_mem_Ioo_of_dedekindXi_eq_zero`,
  `NumberField.dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero`,
  `NumberField.dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero`,
  `NumberField.dedekindZetaC_one_sub_eq_zero_iff`,
  `NumberField.dedekindZetaC_one_sub_conj_eq_zero_iff`, `NumberField.orderLE_dedekindXi_one`:
  strip confinement $0 < \mathrm{Re}(s) < 1$, critical-strip zero symmetries, and growth order
  `TauCeti.OrderLE (dedekindXi K) 1`.
- `NumberField.RiemannHypothesis`, `NumberField.riemannHypothesis_def`,
  `NumberField.riemannHypothesis_iff`, `DedekindRiemannHypothesis`,
  `dedekindRiemannHypothesis_def`, `dedekindRiemannHypothesis_iff`,
  `NumberField.riemannHypothesis_iff_dedekindZetaCont`,
  `NumberField.riemannHypothesis_iff_dedekindXi`,
  `NumberField.riemannHypothesis_iff_ne_zero_of_half_lt_re`,
  `NumberField.riemannHypothesis_iff_dedekindXi_ne_zero_of_half_lt_re`,
  `NumberField.riemannHypothesis_rat_iff`, `DedekindRiemannHypothesis.numberField`,
  `DedekindRiemannHypothesis.riemannHypothesis`,
  `NumberField.RiemannHypothesis.dedekindZetaC_ne_zero_of_half_lt_re`,
  `NumberField.RiemannHypothesis.dedekindZetaC_ne_zero_of_re_lt_half`,
  `NumberField.RiemannHypothesis.dedekindXi_ne_zero_of_ne_half`,
  `NumberField.dedekindZetaC_one_eq_zero`: canonical open-conjecture `Prop` predicates, equivalences
  under standard Lean axioms, conditional eliminators, and boundary sharpness at the simple pole
  $s = 1$.
-/

public section

open Complex Filter IsDedekindDomain NumberField.Hecke NumberField.InfinitePlace Set TauCeti
  TauCeti.LFunctions
open scoped ComplexConjugate nonZeroDivisors NumberField Topology

namespace NumberField

section DedekindXi

variable (K : Type*) [Field K] [NumberField K]

/-- The **entire completed Dedekind zeta function** $\xi_K(s)$ of a number field $K$, defined
globally as $\frac{1}{2} s(s - 1)\Lambda_{K,0}(s) + F_0(K)$. -/
@[expose]
noncomputable def dedekindXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedDedekindZeta₀ K s + (zetaKernelConst K : ℂ)

/-- Definitional unfolding of `NumberField.dedekindXi`. -/
theorem dedekindXi_def (s : ℂ) :
    dedekindXi K s =
      (1 / 2 : ℂ) * s * (s - 1) * completedDedekindZeta₀ K s + (zetaKernelConst K : ℂ) :=
  rfl

variable {K}

/-- `NumberField.dedekindXi K` is complex differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_dedekindXi : Differentiable ℂ (dedekindXi K) := fun s ↦
  ((((differentiableAt_const (1 / 2 : ℂ)).mul differentiableAt_id).mul
    (differentiableAt_id.sub (differentiableAt_const 1))).mul
      (differentiable_completedDedekindZeta₀ s)).add
        (differentiableAt_const (zetaKernelConst K : ℂ))

/-- `NumberField.dedekindXi K` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_dedekindXi : AnalyticOnNhd ℂ (dedekindXi K) univ :=
  differentiable_dedekindXi.differentiableOn.analyticOnNhd isOpen_univ

/-- `NumberField.dedekindXi K` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_dedekindXi : Continuous (dedekindXi K) :=
  differentiable_dedekindXi.continuous

/-- Functional equation $\xi_K(1 - s) = \xi_K(s)$ of the completed Dedekind zeta function. -/
theorem dedekindXi_one_sub (s : ℂ) : dedekindXi K (1 - s) = dedekindXi K s := by
  rw [dedekindXi_def, dedekindXi_def, completedDedekindZeta₀_one_sub]; ring

/-- Centered functional symmetry $\xi_K(\frac{1}{2} - w) = \xi_K(\frac{1}{2} + w)$. -/
theorem dedekindXi_half_sub (w : ℂ) : dedekindXi K (1 / 2 - w) = dedekindXi K (1 / 2 + w) := by
  rw [show (1 / 2 : ℂ) - w = 1 - (1 / 2 + w) by ring, dedekindXi_one_sub]

/-- Special value $\xi_K(0) = F_0(K)$. -/
@[simp]
theorem dedekindXi_zero : dedekindXi K 0 = (zetaKernelConst K : ℂ) := by simp [dedekindXi_def]

/-- Special value $\xi_K(1) = F_0(K)$. -/
@[simp]
theorem dedekindXi_one : dedekindXi K 1 = (zetaKernelConst K : ℂ) := by simp [dedekindXi_def]

/-- Nonvanishing at $s = 0$: $\xi_K(0) \neq 0$. -/
theorem dedekindXi_zero_ne_zero : dedekindXi K 0 ≠ 0 := by
  rw [dedekindXi_zero]; exact Complex.ofReal_ne_zero.mpr (zetaKernelConst_pos (K := K)).ne'

/-- Nonvanishing at $s = 1$: $\xi_K(1) \neq 0$. -/
theorem dedekindXi_one_ne_zero : dedekindXi K 1 ≠ 0 := by
  rw [dedekindXi_one]; exact Complex.ofReal_ne_zero.mpr (zetaKernelConst_pos (K := K)).ne'

/-- `dedekindXi K` is real-valued along the real axis. -/
theorem dedekindXi_ofReal_im_eq_zero (x : ℝ) : (dedekindXi K (x : ℂ)).im = 0 := by
  rw [dedekindXi_def]
  have him0 := (completedDedekindZeta₀_real_nonneg (K := K) x).1
  have hpoly : (1 / 2 : ℂ) * (x : ℂ) * ((x : ℂ) - 1) = (((1 / 2 : ℝ) * x * (x - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hpoly, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, him0, mul_zero, zero_mul, add_zero]

/-- Schwarz reflection principle $\xi_K(\bar{s}) = \overline{\xi_K(s)}$ on all of $\mathbb{C}$. -/
theorem dedekindXi_conj (s : ℂ) : dedekindXi K (conj s) = conj (dedekindXi K s) := by
  let g : ℂ → ℂ := conj ∘ dedekindXi K ∘ conj
  have hg_diff : Differentiable ℂ g := fun z ↦
    differentiableAt_conj_conj_iff.mpr (differentiable_dedekindXi (conj z))
  have hg_an : AnalyticOnNhd ℂ g univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
      Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr
        (Complex.ofReal_ne_zero.mpr (by positivity))⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), dedekindXi K z = g z :=
    htend.frequently ((Eventually.of_forall fun n ↦ by
      dsimp [g, Function.comp_def]
      rw [Complex.conj_ofReal,
        Complex.conj_eq_iff_im.mpr (dedekindXi_ofReal_im_eq_zero (1 / ((n : ℝ) + 1)))]).frequently)
  have heq : dedekindXi K = g := funext fun z ↦
    analyticOnNhd_dedekindXi.eqOn_of_preconnected_of_frequently_eq hg_an isPreconnected_univ
      (mem_univ 0) hfreq (mem_univ z)
  simpa [g, Function.comp_def, Complex.conj_conj] using congrFun heq (conj s)

/-- `dedekindXi K` is real-valued on the critical line $\mathrm{Re}(s) = \frac{1}{2}$. -/
theorem dedekindXi_criticalLine_im_eq_zero (t : ℝ) :
    (dedekindXi K (1 / 2 + (t : ℂ) * I)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← dedekindXi_conj, show conj ((1 / 2 : ℂ) + (t : ℂ) * I) =
    1 - ((1 / 2 : ℂ) + (t : ℂ) * I) by simp [map_ofNat]; ring, dedekindXi_one_sub]

/-- Away from $s = 0$ and $s = 1$, $\xi_K(s) = \frac{1}{2} s(s - 1)\Lambda_K(s)$. -/
theorem dedekindXi_eq_mul_completedDedekindZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dedekindXi K s = (1 / 2 : ℂ) * s * (s - 1) * completedDedekindZeta K s := by
  rw [dedekindXi_def, completedDedekindZeta_eq_add_poles]
  field_simp [hs0, sub_ne_zero.mpr hs1]; ring

private lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)))
    (Complex.Gamma_ne_zero_of_re_pos hs)

private lemma archimedeanFactor_cancel {s : ℂ} (hs : 0 < s.re) :
    ((((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
        Gammaℂ s ^ nrComplexPlaces K) *
      ((((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) = 1 := by
  have hD0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))).ne'
  have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
      (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hD0, show s / 2 + -s / 2 = 0 by ring, Complex.cpow_zero]
  have hRpow : Gammaℝ s ^ nrRealPlaces K * (Gammaℝ s)⁻¹ ^ nrRealPlaces K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Complex.Gammaℝ_ne_zero_of_re_pos hs), one_pow]
  have hCpow : Gammaℂ s ^ nrComplexPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Gammaℂ_ne_zero_of_re_pos hs), one_pow]
  linear_combination (Gammaℝ s ^ nrRealPlaces K * (Gammaℝ s)⁻¹ ^ nrRealPlaces K) *
      (Gammaℂ s ^ nrComplexPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) * hDpow +
    (Gammaℂ s ^ nrComplexPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) * hRpow + hCpow

/-- On $\mathrm{Re}(s) > 0$, $\xi_K(s)$ factors through `dedekindZetaMulSubOne K s`. -/
theorem dedekindXi_eq_mul_dedekindZetaMulSubOne {s : ℂ} (hs : 0 < s.re) :
    dedekindXi K s =
      (1 / 2 : ℂ) * s * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        dedekindZetaMulSubOne K s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [dedekindZetaMulSubOne_def, dedekindXi_def]
  trans (1 / 2 : ℂ) * s * (1 : ℂ) *
      ((s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s)
  · field_simp [hs0]
  · rw [← archimedeanFactor_cancel (K := K) hs]; ring

/-- On $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0 \wedge s \neq 1\}$, $\xi_K(s)$ factors through
`dedekindZetaCont K s`. -/
theorem dedekindXi_eq_mul_dedekindZetaCont {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindXi K s =
      (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        dedekindZetaCont K s := by
  rw [dedekindXi_eq_mul_dedekindZetaMulSubOne hs0,
    dedekindZetaMulSubOne_eq_mul (fun h ↦ by simp [h] at hs0) hs1]; ring

/-- On $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0 \wedge s \neq 1\}$, $\xi_K(s)$ factors through
`TauCeti.LFunctions.dedekindZetaC K s`. -/
theorem dedekindXi_eq_mul_dedekindZetaC {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindXi K s =
      (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        dedekindZetaC K s := by
  rw [dedekindZetaC_eq_dedekindZetaCont hs0 hs1, dedekindXi_eq_mul_dedekindZetaCont hs0 hs1]

/-- On $\mathrm{Re}(s) > 1$, $\xi_K(s)$ factors through `NumberField.dedekindZeta K s`. -/
theorem dedekindXi_eq_mul_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindXi K s =
      (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        dedekindZeta K s := by
  rw [dedekindXi_eq_mul_dedekindZetaCont (zero_lt_one.trans hs) (fun h ↦ by simp [h] at hs),
    dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs]

/-- On the real ray $(1, \infty)$, $\xi_K(x)$ is strictly positive. -/
theorem dedekindXi_real_pos_of_one_lt {x : ℝ} (hx : 1 < x) :
    0 < (dedekindXi K (x : ℂ)).re := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [dedekindXi_eq_mul_dedekindZeta (by simpa using hx)]
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD : (((discr K).natAbs : ℝ) : ℂ) ^ ((x : ℂ) / 2) =
      ((((discr K).natAbs : ℝ) ^ (x / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hD_pos.le]; push_cast; rfl
  have hGR : Gammaℝ (x : ℂ) = ((Real.pi ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
    congr 2 <;> push_cast <;> ring
  have hGC : Gammaℂ (x : ℂ) = ((2 * (2 * Real.pi) ^ (-x) * Real.Gamma x : ℝ) : ℂ) := by
    rw [Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
    push_cast; rfl
  set P : ℝ := (1 / 2 : ℝ) * x * (x - 1) * ((discr K).natAbs : ℝ) ^ (x / 2) *
    (Real.pi ^ (-x / 2) * Real.Gamma (x / 2)) ^ nrRealPlaces K *
    (2 * (2 * Real.pi) ^ (-x) * Real.Gamma x) ^ nrComplexPlaces K
  have hP_pos : 0 < P := by
    have := sub_pos.mpr hx; have := Real.Gamma_pos_of_pos (by linarith : 0 < x / 2)
    have := Real.Gamma_pos_of_pos hx0; have := Real.rpow_pos_of_pos Real.pi_pos (-x / 2)
    have := Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) (-x)
    have := Real.rpow_pos_of_pos hD_pos (x / 2); dsimp [P]; positivity
  have hpre : (1 / 2 : ℂ) * (x : ℂ) * ((x : ℂ) - 1) *
      (((discr K).natAbs : ℝ) : ℂ) ^ ((x : ℂ) / 2) *
      Gammaℝ (x : ℂ) ^ nrRealPlaces K * Gammaℂ (x : ℂ) ^ nrComplexPlaces K = (P : ℂ) := by
    rw [hD, hGR, hGC]; dsimp [P]; push_cast; ring
  rw [hpre, Complex.re_ofReal_mul]
  exact mul_pos hP_pos (TauCeti.dedekindZeta_re_pos (K := K) hx)

/-- `dedekindXi K` is not the identically zero function. -/
theorem dedekindXi_ne_zero_fn : dedekindXi K ≠ 0 :=
  fun h ↦ dedekindXi_zero_ne_zero (congrFun h 0)

end DedekindXi

/-- **Exact specialization to $\mathbb{Q}$**: `NumberField.dedekindXi ℚ` coincides identically on
all of $\mathbb{C}$ with the classical Riemann $\xi$-function `riemannXi`. -/
theorem dedekindXi_rat_eq_riemannXi (s : ℂ) : dedekindXi ℚ s = riemannXi s := by
  have hr1 : nrRealPlaces ℚ = 1 := nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  have hr2 : nrComplexPlaces ℚ = 0 :=
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)
  have hd : (discr ℚ).natAbs = 1 := by rw [NumberField.discr_rat]; rfl
  have hev : dedekindXi ℚ =ᶠ[𝓝 (2 : ℂ)] riemannXi := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z (hz : 1 < z.re)
    have hz0_re : 0 < z.re := zero_lt_one.trans hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz; norm_num at hz
    rw [dedekindXi_eq_mul_dedekindZetaCont hz0_re hz1, hr1, hr2, hd,
      BrauerSiegel.dedekindZetaCont_rat_eq_riemannZeta hz0_re hz1,
      riemannXi_eq_mul_completedRiemannZeta hz0 hz1, riemannZeta_def_of_ne_zero hz0]
    simp only [Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, pow_one, pow_zero, mul_one]
    field_simp [Complex.Gammaℝ_ne_zero_of_re_pos hz0_re]
  exact analyticOnNhd_dedekindXi.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_riemannXi
    isPreconnected_univ (mem_univ (2 : ℂ)) hev (mem_univ s)

section ZeroSymmetriesAndOrder

variable {K : Type*} [Field K] [NumberField K]

private lemma archimedeanPreFactor_ne_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K ≠ 0 := by
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hD0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))).ne'
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne0)
    (sub_ne_zero.mpr hs1)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hD0)))
    (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs0)))
    (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs0))

/-- On $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0 \wedge s \neq 1\}$, $\xi_K(s) = 0$ iff
`dedekindZetaCont K s = 0`. -/
theorem dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindXi K s = 0 ↔ dedekindZetaCont K s = 0 := by
  rw [dedekindXi_eq_mul_dedekindZetaCont hs0 hs1, mul_eq_zero,
    or_iff_right (archimedeanPreFactor_ne_zero hs0 hs1)]

/-- On $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0 \wedge s \neq 1\}$, $\xi_K(s) = 0$ iff
`dedekindZetaC K s = 0`. -/
theorem dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindXi K s = 0 ↔ dedekindZetaC K s = 0 := by
  rw [dedekindZetaC_eq_dedekindZetaCont hs0 hs1,
    dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero hs0 hs1]

/-- **Hadamard–de la Vallée Poussin nonvanishing**: $\xi_K(s) \neq 0$ for $\mathrm{Re}(s) \ge 1$. -/
theorem dedekindXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : dedekindXi K s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact dedekindXi_one_ne_zero
  · have hs0 : 0 < s.re := zero_lt_one.trans_le hs
    rw [ne_eq, dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero hs0 hs1]
    rcases hs.lt_or_eq with hlt | heq
    · rw [dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hlt]
      exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hlt
    · exact TauCeti.ne_zero_of_eqOn_dedekindZeta heq.symm hs1
        (analyticOnNhd_dedekindZetaCont_re_pos_ne_one s ⟨hs0, hs1⟩).differentiableAt
        fun z hz ↦ dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz

/-- **Left-half-plane nonvanishing**: $\xi_K(s) \neq 0$ whenever $\mathrm{Re}(s) \le 0$. -/
theorem dedekindXi_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) : dedekindXi K s ≠ 0 := by
  rw [← dedekindXi_one_sub]; exact dedekindXi_ne_zero_of_one_le_re (by simp; linarith)

/-- **Critical-strip confinement**: every zero of `dedekindXi K` lies in
$0 < \mathrm{Re}(s) < 1$. -/
theorem re_mem_Ioo_of_dedekindXi_eq_zero {s : ℂ} (hz : dedekindXi K s = 0) :
    0 < s.re ∧ s.re < 1 :=
  ⟨by by_contra hle; exact dedekindXi_ne_zero_of_re_le_zero (not_lt.mp hle) hz,
   by by_contra hge; exact dedekindXi_ne_zero_of_one_le_re (not_lt.mp hge) hz⟩

/-- In $0 < \mathrm{Re}(s) < 1$, `dedekindZetaC K (1 - s) = 0 ↔ dedekindZetaC K s = 0`. -/
theorem dedekindZetaC_one_sub_eq_zero_iff {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    dedekindZetaC K (1 - s) = 0 ↔ dedekindZetaC K s = 0 := by
  have h1s_ne1 : 1 - s ≠ 1 := fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith
  rw [← dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero (by simp; linarith) h1s_ne1,
    ← dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 (fun h ↦ by simp [h] at hs1),
    dedekindXi_one_sub]

/-- In $0 < \mathrm{Re}(s) < 1$, `dedekindZetaC K (1 - conj s) = 0 ↔ dedekindZetaC K s = 0`. -/
theorem dedekindZetaC_one_sub_conj_eq_zero_iff {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    dedekindZetaC K (1 - conj s) = 0 ↔ dedekindZetaC K s = 0 := by
  have hcs_ne1 : conj s ≠ 1 := fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith
  rw [dedekindZetaC_one_sub_eq_zero_iff (by simpa using hs0) (by simpa using hs1),
    ← dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero (by simpa using hs0) hcs_ne1,
    ← dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 (fun h ↦ by simp [h] at hs1),
    dedekindXi_conj, map_eq_zero]

private lemma half_le_log_two_add_norm (z : ℂ) : (1 / 2 : ℝ) ≤ Real.log (2 + ‖z‖) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by linarith [norm_nonneg z] : 2 ≤ 2 + ‖z‖)
  norm_num at h; linarith

private lemma norm_Gamma_le_exp_mul_log_of_half_le_re {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  have hz_norm : (1 / 2 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hG0 : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg (norm_pos_iff.mp (by linarith))
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖z‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 2 := by
    have h2pi_le : 2 * Real.pi ≤ Real.exp 4 := by
      have h1 := Real.add_one_le_exp (2 : ℝ)
      have he4 : (9 : ℝ) ≤ Real.exp 4 := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (2 : ℝ)]
      linarith [Real.pi_lt_four]
    have h := Real.log_le_log (by positivity) h2pi_le; rw [Real.log_exp] at h; linarith
  have him : 0 ≤ z.im * z.arg := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (Complex.arg_neg_iff.mpr h).le
    · simp [h]
    · exact mul_nonneg h.le (Complex.arg_nonneg_iff.mpr h.le)
  have hterm1 : (z.re - 1 / 2) * Real.log ‖z‖ ≤ ‖z‖ * Real.log (2 + ‖z‖) := by
    have hre_le : z.re - 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
    by_cases h1 : 1 ≤ ‖z‖
    · exact (mul_le_mul_of_nonneg_right hre_le (Real.log_nonneg h1)).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (norm_nonneg z))
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (Real.log_nonpos (by linarith) (not_le.mp h1).le)).trans
        (mul_nonneg (norm_nonneg z) (Real.log_nonneg (by linarith [norm_nonneg z])))
  have hlog2 := half_le_log_two_add_norm z
  rw [← Real.exp_log hG0]; refine Real.exp_le_exp.mpr ?_
  have hupper : Real.log ‖Complex.Gamma z‖ ≤ ‖z‖ * Real.log (2 + ‖z‖) + 6 := by
    linarith [(abs_le.mp hst).2]
  nlinarith [norm_nonneg z]

private lemma norm_Gammaℝ_le_exp_mul_log_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Gammaℝ z‖ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi : Real.pi ^ (-z / 2).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_exp_mul_log_of_half_le_re (z := z / 2) (by simp; linarith)
  have hhalf : ‖z / 2‖ ≤ ‖z‖ := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg z]
  have hmono : 13 * (1 + ‖z / 2‖) * Real.log (2 + ‖z / 2‖) ≤
      13 * (1 + ‖z‖) * Real.log (2 + ‖z‖) :=
    mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith [norm_nonneg (z / 2)])) (by positivity)
  exact (mul_le_mul hpi hG (norm_nonneg _) zero_le_one).trans
    (by rw [one_mul]; exact Real.exp_le_exp.mpr hmono)

private lemma norm_Gammaℂ_le_exp_mul_log_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Gammaℂ z‖ ≤ Real.exp (15 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  rw [Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two,
    show ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h2pi : (2 * Real.pi) ^ (-z).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_exp_mul_log_of_half_le_re (z := z) (by linarith)
  have hlog2 := half_le_log_two_add_norm z
  have h2_le_exp : (2 : ℝ) ≤ Real.exp (2 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) :=
    (by norm_num : (2 : ℝ) = 1 + 1).trans_le ((Real.add_one_le_exp 1).trans
      (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])))
  calc 2 * (2 * Real.pi) ^ (-z).re * ‖Complex.Gamma z‖
      ≤ Real.exp (2 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) * 1 *
          Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by gcongr
    _ = Real.exp (15 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
        rw [mul_one, ← Real.exp_add]; congr 1; ring

end ZeroSymmetriesAndOrder

private lemma norm_dedekindZeta_le_of_two_le_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 2 ≤ s.re) : ‖dedekindZeta K s‖ ≤ (dedekindZeta K (2 : ℂ)).re := by
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
  have hs_sum : LSeriesSummable (fun n ↦ (dedekindZetaCoeff K n : ℂ)) s :=
    (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by linarith)
  have hsum2_c : LSeriesSummable (fun n ↦ (dedekindZetaCoeff K n : ℂ)) (2 : ℂ) :=
    (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by norm_num)
  have hterm2 (n : ℕ) : LSeries.term (fun k ↦ (dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n =
      (((if n = 0 then (0 : ℝ) else (dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ (2 : ℝ) : ℝ) : ℝ) :
        ℂ) := by
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, Complex.ofReal_div, Complex.ofReal_natCast,
        ← Complex.ofReal_ofNat, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hsum2_r : Summable
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
    (Complex.reCLM.summable hsum2_c).congr fun n ↦ by simp [hterm2 n]
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries, tsum_congr hterm2,
    ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine (norm_tsum_le_tsum_norm hs_sum.norm).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) hs_sum.norm hsum2_r)
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, norm_div, Complex.norm_natCast,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) hs)

private lemma exists_norm_dedekindXi_le_exp_of_two_le_re (K : Type*) [Field K] [NumberField K] :
    ∃ A₁ > (0 : ℝ), ∀ s : ℂ, 2 ≤ s.re →
      ‖dedekindXi K s‖ ≤ Real.exp (A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hlogD_nn : 0 ≤ Real.log ((discr K).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))
  set Z₂ : ℝ := (dedekindZeta K (2 : ℂ)).re
  have hZ₂_ge1 : 1 ≤ Z₂ := (BrauerSiegel.dedekindZeta_real_ge_one (K := K) one_lt_two).2
  set r₁ : ℝ := (nrRealPlaces K : ℝ); set r₂ : ℝ := (nrComplexPlaces K : ℝ)
  set A₁ : ℝ := 4 + 2 * Real.log ((discr K).natAbs : ℝ) + 13 * r₁ + 15 * r₂ + 2 * Real.log Z₂ + 1
  refine ⟨A₁, by have := Real.log_nonneg hZ₂_ge1; positivity, fun s hs ↦ ?_⟩
  rw [dedekindXi_eq_mul_dedekindZeta (by linarith : 1 < s.re)]
  simp only [norm_mul, norm_pow]
  have hlog2 := half_le_log_two_add_norm s
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU_half : (1 / 2 : ℝ) ≤ U := by dsimp [U]; nlinarith [norm_nonneg s]
  have hpoly : ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ ≤ Real.exp (4 * U) := by
    have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hs1_le : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      have := norm_sub_le s (1 : ℂ); rw [norm_one] at this; linarith
    have h1s_exp : 1 + ‖s‖ ≤ Real.exp (2 * U) :=
      (by dsimp [U]; nlinarith [norm_nonneg s] : 1 + ‖s‖ ≤ 2 * U).trans
        (by linarith [Real.add_one_le_exp (2 * U)])
    calc ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖
        ≤ 1 * (1 + ‖s‖) * (1 + ‖s‖) :=
          mul_le_mul (mul_le_mul hhalf (by linarith) (norm_nonneg _) zero_le_one) hs1_le
            (norm_nonneg _) (by positivity)
      _ ≤ 1 * Real.exp (2 * U) * Real.exp (2 * U) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1s_exp zero_le_one) h1s_exp
            (by positivity) (by positivity)
      _ = Real.exp (4 * U) := by rw [one_mul, ← Real.exp_add]; congr 1; ring
  have hDpow : ‖(((discr K).natAbs : ℝ) : ℂ) ^ (s / 2)‖ ≤
      Real.exp ((2 * Real.log ((discr K).natAbs : ℝ)) * U) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, Real.rpow_def_of_pos hD_pos]
    refine Real.exp_le_exp.mpr ?_
    have hsre : (s / 2).re ≤ 2 * U := by
      have h1 : (s / 2).re ≤ ‖s‖ := by simp; linarith [Complex.re_le_norm s]
      dsimp [U]; nlinarith [norm_nonneg s]
    exact (mul_le_mul_of_nonneg_left hsre hlogD_nn).trans_eq (by ring)
  have hGR : ‖Gammaℝ s‖ ^ nrRealPlaces K ≤ Real.exp ((13 * r₁) * U) := by
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (norm_Gammaℝ_le_exp_mul_log_of_one_le_re (by linarith)) _).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; dsimp [r₁, U]; ring
  have hGC : ‖Gammaℂ s‖ ^ nrComplexPlaces K ≤ Real.exp ((15 * r₂) * U) := by
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (norm_Gammaℂ_le_exp_mul_log_of_one_le_re (by linarith)) _).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; dsimp [r₂, U]; ring
  have hZ : ‖dedekindZeta K s‖ ≤ Real.exp ((2 * Real.log Z₂) * U) := by
    calc ‖dedekindZeta K s‖ ≤ Z₂ := norm_dedekindZeta_le_of_two_le_re K hs
      _ = Real.exp (Real.log Z₂) := (Real.exp_log (zero_lt_one.trans_le hZ₂_ge1)).symm
      _ ≤ Real.exp ((2 * Real.log Z₂) * U) :=
          Real.exp_le_exp.mpr (by have := Real.log_nonneg hZ₂_ge1; nlinarith)
  calc ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ * ‖(((discr K).natAbs : ℝ) : ℂ) ^ (s / 2)‖ *
          ‖Gammaℝ s‖ ^ nrRealPlaces K * ‖Gammaℂ s‖ ^ nrComplexPlaces K * ‖dedekindZeta K s‖
      ≤ Real.exp (4 * U) * Real.exp ((2 * Real.log ((discr K).natAbs : ℝ)) * U) *
          Real.exp ((13 * r₁) * U) * Real.exp ((15 * r₂) * U) *
          Real.exp ((2 * Real.log Z₂) * U) := by gcongr
    _ = Real.exp ((4 + 2 * Real.log ((discr K).natAbs : ℝ) + 13 * r₁ + 15 * r₂ +
          2 * Real.log Z₂) * U) := by simp only [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖)) :=
        Real.exp_le_exp.mpr (by dsimp [A₁, U]; nlinarith)

/-- **Global growth order at most `1`**: for every number field `K`, `NumberField.dedekindXi K`
has Hadamard growth order at most `1`. -/
theorem orderLE_dedekindXi_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.OrderLE (dedekindXi K) 1 := by
  obtain ⟨A₁, hA₁, hright⟩ := exists_norm_dedekindXi_le_exp_of_two_le_re K
  have hΛ4_nn : 0 ≤ (completedDedekindZeta₀ K 4).re :=
    by simpa using (completedDedekindZeta₀_real_nonneg (K := K) 4).2
  set M₀ : ℝ := 2 * (completedDedekindZeta₀ K 4).re + zetaKernelConst K + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [zetaKernelConst_pos (K := K)]
  set C_all : ℝ := 4 * A₁ + 2 * max (Real.log M₀) 0 + 4 + 1
  refine TauCeti.orderLE_one_of_norm_le_exp_mul_log (C := C_all) fun s ↦ ?_
  have hlog2 := half_le_log_two_add_norm s
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU_half : (1 / 2 : ℝ) ≤ U := by dsimp [U]; nlinarith [norm_nonneg s]
  rw [show C_all * (1 + ‖s‖) * Real.log (2 + ‖s‖) = C_all * U by dsimp [U]; ring]
  by_cases hgt : 4 < s.re
  · refine (hright s (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    have hA_le : A₁ ≤ C_all := by dsimp [C_all]; linarith [le_max_right (Real.log M₀) 0]
    rw [show A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖) = A₁ * U by dsimp [U]; ring]
    exact mul_le_mul_of_nonneg_right hA_le (by linarith)
  · by_cases hlt : s.re < -3
    · rw [← dedekindXi_one_sub]
      refine (hright (1 - s) (by simp; linarith)).trans (Real.exp_le_exp.mpr ?_)
      have hnorm : ‖1 - s‖ ≤ 1 + ‖s‖ := (norm_sub_le (1 : ℂ) s).trans (by simp [add_comm])
      have hlg : Real.log (2 + ‖1 - s‖) ≤ 2 * Real.log (2 + ‖s‖) := by
        have h := Real.log_le_log (by positivity) (by linarith [norm_nonneg s] :
          2 + ‖1 - s‖ ≤ 2 * (2 + ‖s‖))
        have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
          Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [norm_nonneg s] : 2 ≤ 2 + ‖s‖)
        rw [Real.log_mul (by norm_num) (by positivity)] at h; linarith
      have h4A : 4 * A₁ ≤ C_all := by dsimp [C_all]; linarith [le_max_right (Real.log M₀) 0]
      calc A₁ * (1 + ‖1 - s‖) * Real.log (2 + ‖1 - s‖)
          ≤ A₁ * (2 * (1 + ‖s‖)) * (2 * Real.log (2 + ‖s‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg s]) hA₁.le) hlg
              (Real.log_nonneg (by linarith [norm_nonneg (1 - s)])) (by positivity)
        _ = 4 * A₁ * U := by dsimp [U]; ring
        _ ≤ C_all * U := mul_le_mul_of_nonneg_right h4A (by linarith)
    · push Not at hgt hlt
      have hstrip := norm_completedDedekindZeta₀_le (K := K) hlt hgt
      have hs1_le : ‖s - 1‖ ≤ 1 + ‖s‖ := by
        have := norm_sub_le s (1 : ℂ); rw [norm_one] at this; linarith
      have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
      have hconst_norm : ‖(zetaKernelConst K : ℂ)‖ = zetaKernelConst K := by
        rw [Complex.norm_real, Real.norm_of_nonneg (zetaKernelConst_pos (K := K)).le]
      have hmid : ‖dedekindXi K s‖ ≤ M₀ * (1 + ‖s‖) ^ 2 := by
        rw [dedekindXi_def]
        have hsq : 1 ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
        have heq_sq : 1 * (1 + ‖s‖) * (1 + ‖s‖) = (1 + ‖s‖) ^ 2 := by ring
        calc ‖(1 / 2 : ℂ) * s * (s - 1) * completedDedekindZeta₀ K s + (zetaKernelConst K : ℂ)‖
            ≤ ‖(1 / 2 : ℂ) * s * (s - 1) * completedDedekindZeta₀ K s‖ +
                ‖(zetaKernelConst K : ℂ)‖ := norm_add_le _ _
          _ = ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ * ‖completedDedekindZeta₀ K s‖ +
                zetaKernelConst K := by simp only [norm_mul, hconst_norm]
          _ ≤ 1 * (1 + ‖s‖) * (1 + ‖s‖) * (2 * (completedDedekindZeta₀ K 4).re) +
                zetaKernelConst K :=
              add_le_add (mul_le_mul (mul_le_mul
                (mul_le_mul hhalf (by linarith) (norm_nonneg _) zero_le_one) hs1_le
                  (norm_nonneg _) (by positivity)) hstrip (norm_nonneg _) (by positivity)) le_rfl
          _ ≤ M₀ * (1 + ‖s‖) ^ 2 := by
              rw [heq_sq]; dsimp [M₀]; nlinarith [zetaKernelConst_pos (K := K)]
      have h1s_exp : (1 + ‖s‖) ^ 2 ≤ Real.exp (4 * U) := by
        have h1 : 1 + ‖s‖ ≤ Real.exp (2 * U) :=
          (by dsimp [U]; nlinarith [norm_nonneg s] : 1 + ‖s‖ ≤ 2 * U).trans
            (by linarith [Real.add_one_le_exp (2 * U)])
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hM₀_exp : M₀ ≤ Real.exp ((2 * max (Real.log M₀) 0) * U) := by
        have hm1 : Real.log M₀ ≤ max (Real.log M₀) 0 := le_max_left _ _
        have hm2 : 0 ≤ max (Real.log M₀) 0 := le_max_right _ _
        exact (Real.exp_log hM₀_pos).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith))
      calc ‖dedekindXi K s‖ ≤ M₀ * (1 + ‖s‖) ^ 2 := hmid
        _ ≤ Real.exp ((2 * max (Real.log M₀) 0) * U) * Real.exp (4 * U) := by gcongr
        _ = Real.exp ((2 * max (Real.log M₀) 0 + 4) * U) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (C_all * U) := Real.exp_le_exp.mpr (by dsimp [C_all]; nlinarith [hA₁])

/-- The **Riemann hypothesis for the Dedekind zeta function of a number field** $K$: every zero of
`TauCeti.LFunctions.dedekindZetaC K` in $0 < \mathrm{Re}(s) < 1$ satisfies
$\mathrm{Re}(s) = \frac{1}{2}$. -/
@[expose]
def RiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1 / 2

/-- Definitional equality for `NumberField.RiemannHypothesis`. -/
lemma riemannHypothesis_def (K : Type*) [Field K] [NumberField K] :
    NumberField.RiemannHypothesis K =
      ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1 / 2 :=
  rfl

/-- Unfolding characterization of `NumberField.RiemannHypothesis`. -/
theorem riemannHypothesis_iff (K : Type*) [Field K] [NumberField K] :
    NumberField.RiemannHypothesis K ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1 / 2 :=
  Iff.rfl

end NumberField

/-- The **Dedekind Riemann Hypothesis (Extended Riemann Hypothesis for all number fields)**: for
every number field $K$, `NumberField.RiemannHypothesis K` holds. -/
@[expose]
def DedekindRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], NumberField.RiemannHypothesis K

/-- Definitional equality for `DedekindRiemannHypothesis`. -/
lemma dedekindRiemannHypothesis_def :
    DedekindRiemannHypothesis =
      ∀ (K : Type) [Field K] [NumberField K], NumberField.RiemannHypothesis K :=
  rfl

/-- Unfolding characterization of `DedekindRiemannHypothesis`. -/
theorem dedekindRiemannHypothesis_iff :
    DedekindRiemannHypothesis ↔
      ∀ (K : Type) [Field K] [NumberField K], NumberField.RiemannHypothesis K :=
  Iff.rfl

namespace NumberField

section Equivalences

variable {K : Type*} [Field K] [NumberField K]

/-- `NumberField.RiemannHypothesis K` formulated in terms of Hecke's `dedekindZetaCont K`. -/
theorem riemannHypothesis_iff_dedekindZetaCont :
    NumberField.RiemannHypothesis K ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaCont K s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs0 hs1 hz ↦ h s hs0 hs1
    ((dedekindZetaC_eq_dedekindZetaCont hs0 (fun hs ↦ by simp [hs] at hs1)).trans hz),
    fun h s hs0 hs1 hz ↦ h s hs0 hs1
      ((dedekindZetaC_eq_dedekindZetaCont hs0 (fun hs ↦ by simp [hs] at hs1)).symm.trans hz)⟩

/-- **Completed-function equivalence**: `NumberField.RiemannHypothesis K` holds iff every complex
zero of `NumberField.dedekindXi K` lies on $\mathrm{Re}(s) = \frac{1}{2}$. -/
theorem riemannHypothesis_iff_dedekindXi :
    NumberField.RiemannHypothesis K ↔ ∀ s : ℂ, dedekindXi K s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hξ ↦ ?_, fun h s hs0 hs1 hζ ↦ h s
    ((dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 (fun hs ↦ by simp [hs] at hs1)).mpr hζ)⟩
  obtain ⟨hs0, hs1⟩ := re_mem_Ioo_of_dedekindXi_eq_zero hξ
  exact h s hs0 hs1
    ((dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 (fun hs ↦ by simp [hs] at hs1)).mp hξ)

/-- **Right-half-plane nonvanishing equivalence**: `NumberField.RiemannHypothesis K` holds iff
`dedekindZetaC K` is nonvanishing on $\mathrm{Re}(s) > \frac{1}{2}$ away from $s = 1$. -/
theorem riemannHypothesis_iff_ne_zero_of_half_lt_re :
    NumberField.RiemannHypothesis K ↔
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → dedekindZetaC K s ≠ 0 := by
  refine ⟨fun h s hs hs1 hζ ↦ ?_, fun h s hs0 hs1 hζ ↦ ?_⟩
  · have hξ := (dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero (by linarith) hs1).mpr hζ
    linarith [(riemannHypothesis_iff_dedekindXi (K := K)).mp h s hξ]
  · rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · have h1s_ne1 : 1 - conj s ≠ 1 := fun he ↦ by
        have hre := congrArg Complex.re he; simp at hre; linarith
      exact False.elim (h (1 - conj s) (by simp; linarith) h1s_ne1
        ((dedekindZetaC_one_sub_conj_eq_zero_iff hs0 hs1).mpr hζ))
    · exact heq
    · exact False.elim (h s hgt (fun hs ↦ by simp [hs] at hs1) hζ)

/-- **Right-half-plane nonvanishing equivalence for $\xi_K$**: `NumberField.RiemannHypothesis K`
holds iff `dedekindXi K` is nonvanishing throughout $\mathrm{Re}(s) > \frac{1}{2}$. -/
theorem riemannHypothesis_iff_dedekindXi_ne_zero_of_half_lt_re :
    NumberField.RiemannHypothesis K ↔ ∀ s : ℂ, 1 / 2 < s.re → dedekindXi K s ≠ 0 := by
  rw [riemannHypothesis_iff_dedekindXi]
  refine ⟨fun h s hs hξ ↦ by linarith [h s hξ], fun h s hξ ↦ ?_⟩
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exact False.elim (h (1 - s) (by simp; linarith) (by rwa [dedekindXi_one_sub]))
  · exact heq
  · exact False.elim (h s hgt hξ)

/-- For $K = \mathbb{Q}$, `NumberField.RiemannHypothesis ℚ` is equivalent to Mathlib's
`RiemannHypothesis`. -/
theorem riemannHypothesis_rat_iff :
    NumberField.RiemannHypothesis ℚ ↔ _root_.RiemannHypothesis := by
  rw [riemannHypothesis_iff_dedekindZetaCont, riemannHypothesis_iff_strip]
  refine ⟨fun h s hs0 hs1 hζ ↦ h s hs0 hs1
    ((BrauerSiegel.dedekindZetaCont_rat_eq_riemannZeta hs0
      (fun hs ↦ by simp [hs] at hs1)).trans hζ),
    fun h s hs0 hs1 hζ ↦ h s hs0 hs1
      ((BrauerSiegel.dedekindZetaCont_rat_eq_riemannZeta hs0
        (fun hs ↦ by simp [hs] at hs1)).symm.trans hζ)⟩

/-- Under `NumberField.RiemannHypothesis K`, `dedekindZetaC K s ≠ 0` whenever
$\mathrm{Re}(s) > \frac{1}{2}$ and $s \neq 1$. -/
theorem RiemannHypothesis.dedekindZetaC_ne_zero_of_half_lt_re
    (h : NumberField.RiemannHypothesis K) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC K s ≠ 0 :=
  riemannHypothesis_iff_ne_zero_of_half_lt_re.mp h s hs hs1

/-- Under `NumberField.RiemannHypothesis K`, `dedekindZetaC K s ≠ 0` when
$0 < \mathrm{Re}(s) < \frac{1}{2}$. -/
theorem RiemannHypothesis.dedekindZetaC_ne_zero_of_re_lt_half
    (h : NumberField.RiemannHypothesis K) {s : ℂ} (hs0 : 0 < s.re) (hs : s.re < 1 / 2) :
    dedekindZetaC K s ≠ 0 :=
  fun hζ ↦ hs.ne (h s hs0 (by linarith) hζ)

/-- Under `NumberField.RiemannHypothesis K`, `dedekindXi K s ≠ 0` when
$\mathrm{Re}(s) \neq \frac{1}{2}$. -/
theorem RiemannHypothesis.dedekindXi_ne_zero_of_ne_half
    (h : NumberField.RiemannHypothesis K) {s : ℂ} (hs : s.re ≠ 1 / 2) :
    dedekindXi K s ≠ 0 :=
  fun hξ ↦ hs (riemannHypothesis_iff_dedekindXi.mp h s hξ)

end Equivalences

end NumberField

private lemma absNorm_map_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [Infinite R₁] [CommRing R₂] [IsDedekindDomain R₂] [Infinite R₂] (f : R₁ ≃+* R₂)
    (I : Ideal R₁) : Ideal.absNorm (Ideal.map (f : R₁ →+* R₂) I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I _ f rfl).symm.toEquiv

private lemma riemannHypothesis_of_ringEquiv {K₁ K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂)
    (h : NumberField.RiemannHypothesis K₁) : NumberField.RiemannHypothesis K₂ := by
  let eO : 𝓞 K₁ ≃+* 𝓞 K₂ := NumberField.RingOfIntegers.mapRingEquiv e
  let eNZ : (Ideal (𝓞 K₁))⁰ ≃ (Ideal (𝓞 K₂))⁰ :=
    { toFun := fun I ↦ ⟨Ideal.map (eO : 𝓞 K₁ →+* 𝓞 K₂) I.1, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, absNorm_map_ringEquiv,
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]; exact I.2⟩
      invFun := fun J ↦ ⟨Ideal.map (eO.symm : 𝓞 K₂ →+* 𝓞 K₁) J.1, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, absNorm_map_ringEquiv,
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]; exact J.2⟩
      left_inv := fun ⟨I, _⟩ ↦ Subtype.ext (by
        dsimp only; rw [Ideal.map_map,
          show (eO.symm : 𝓞 K₂ →+* 𝓞 K₁).comp (eO : 𝓞 K₁ →+* 𝓞 K₂) = RingHom.id _ by ext; simp,
          Ideal.map_id])
      right_inv := fun ⟨J, _⟩ ↦ Subtype.ext (by
        dsimp only; rw [Ideal.map_map,
          show (eO : 𝓞 K₁ →+* 𝓞 K₂).comp (eO.symm : 𝓞 K₂ →+* 𝓞 K₁) = RingHom.id _ by ext; simp,
          Ideal.map_id]) }
  have hdir : NumberField.dedekindZeta K₁ = NumberField.dedekindZeta K₂ := by
    ext s
    rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
    refine LSeries_congr (fun {n} _ ↦ ?_) s
    rw [TauCeti.normCoeff_apply, TauCeti.normCoeff_apply]
    refine finsum_eq_of_bijective eNZ eNZ.bijective fun I ↦ ?_
    have hnorm : Ideal.absNorm ((eNZ I : Ideal (𝓞 K₂))) = Ideal.absNorm (I : Ideal (𝓞 K₁)) :=
      absNorm_map_ringEquiv eO I.1
    by_cases hI : Ideal.absNorm (I : Ideal (𝓞 K₁)) = n <;> simp [hnorm, hI]
  have heq : dedekindZetaC K₁ = dedekindZetaC K₂ := by
    rw [dedekindZetaC_def, dedekindZetaC_def, hdir]
  intro s hs0 hs1 hz; rw [← heq] at hz; exact h s hs0 hs1 hz

/-- Specialization of `DedekindRiemannHypothesis` to an arbitrary number field `K`. -/
theorem DedekindRiemannHypothesis.numberField (h : DedekindRiemannHypothesis)
    (K : Type*) [Field K] [NumberField K] : NumberField.RiemannHypothesis K := by
  obtain ⟨p, hp⟩ := Field.exists_primitive_element ℚ K
  let K₀ : Type := AdjoinRoot (minpoly ℚ p)
  let _ : Fact (Irreducible (minpoly ℚ p)) :=
    ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral p)⟩
  let e : K₀ ≃ₐ[ℚ] K := (IntermediateField.adjoinRootEquivAdjoin ℚ
    (Algebra.IsIntegral.isIntegral p)).trans
    ((IntermediateField.equivOfEq hp).trans IntermediateField.topEquiv)
  have _ : FiniteDimensional ℚ K₀ := LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  have _ : NumberField K₀ := ⟨⟩
  exact riemannHypothesis_of_ringEquiv e.toRingEquiv (h K₀)

/-- `DedekindRiemannHypothesis` implies Mathlib's classical `RiemannHypothesis`. -/
theorem DedekindRiemannHypothesis.riemannHypothesis (h : DedekindRiemannHypothesis) :
    RiemannHypothesis :=
  NumberField.riemannHypothesis_rat_iff.mp (h ℚ)

namespace NumberField

/-- **Boundary-sharpness witness at the simple pole $s = 1$**: `dedekindZetaC K` takes the
standardized meromorphic-normal-form value `0` at $s = 1$. -/
@[simp]
theorem dedekindZetaC_one_eq_zero (K : Type*) [Field K] [NumberField K] :
    dedekindZetaC K 1 = 0 := by
  have hnf : MeromorphicNFAt (dedekindZetaC K) 1 := meromorphicNFOn_dedekindZetaC K (mem_univ 1)
  by_contra hne
  have hord0 : meromorphicOrderAt (dedekindZetaC K) 1 = 0 :=
    hnf.meromorphicOrderAt_eq_zero_iff.mpr hne
  have han : AnalyticAt ℂ (dedekindZetaC K) 1 :=
    hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hord0])
  have hev_cont : dedekindZetaC K =ᶠ[𝓝[≠] (1 : ℂ)] dedekindZetaCont K := by
    rw [dedekindZetaC_def]
    exact meromorphicContinuation_eventuallyEq meromorphic_dedekindZetaCont
      (analyticOnNhd_dedekindZetaCont_re_pos_ne_one.mono fun z hz ↦
        ⟨zero_lt_one.trans hz, fun h ↦ by simp [h] at hz⟩)
      (fun z hz ↦ dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz) 1
  have hev_mul : (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) =ᶠ[𝓝[≠] (1 : ℂ)]
      dedekindZetaMulSubOne K := by
    have hne0 : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), z ≠ 0 ∧ z ≠ 1 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz0 hz1
      exact ⟨hz0, mem_compl_singleton_iff.mp hz1⟩
    filter_upwards [hev_cont, hne0] with z hz hne01
    rw [hz, ← dedekindZetaMulSubOne_eq_mul hne01.1 hne01.2]
  have hlim1 : Tendsto (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hca : ContinuousAt (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) 1 :=
      (continuousAt_id.sub (continuousAt_const (y := (1 : ℂ)))).mul han.continuousAt
    simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (dedekindZetaMulSubOne K) (𝓝[≠] (1 : ℂ))
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    have hca : ContinuousAt (dedekindZetaMulSubOne K) 1 :=
      (analyticOnNhd_dedekindZetaMulSubOne (K := K) 1 (by simp)).continuousAt
    simpa [dedekindZetaMulSubOne_one] using hca.tendsto.mono_left nhdsWithin_le_nhds
  exact (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    (tendsto_nhds_unique (hlim1.congr' hev_mul) hlim2).symm

end NumberField
