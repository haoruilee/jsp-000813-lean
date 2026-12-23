module

public import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Uniqueness and Simplicity of Real Zeros of Dedekind Zeta Functions Near `s = 1`

This module establishes the Stark-type real-zero bound for arbitrary number fields `K`:

1. **Rational zeta nonvanishing on `(0, 1)`** (`dedekindZetaCont_rat_eq_riemannZeta`,
   `dedekindZetaCont_rat_ne_zero_of_Ioo`): `dedekindZetaCont ℚ` agrees with `riemannZeta` on
   `{s | 0 < s.re} \ {1}` and does not vanish on the real interval `(0, 1)`.
2. **Sign without real zeros** (`dedekindZetaCont_real_neg_of_no_zero`): if `dedekindZetaCont K`
   has no real zero in `[1 - α, 1)` (`0 < α < 1`), then `(dedekindZetaCont K (1 - α)).re < 0`.
3. **At most one simple real zero near `1`** (`exists_atMostOne_real_zero_dedekindZeta`):
   combining Blaschke factorization on a disk centered at `s₀ = 1 + σ`, the maximum modulus
   principle, Borel–Carathéodory, Cauchy's derivative estimate, and the non-positivity of the
   Dirichlet series derivative `ζ_K'(1 + σ) / ζ_K(1 + σ) ≤ 0`, there is a universal constant
   `0 < c₀ ≤ 1 / 4` such that `dedekindZetaCont K` has at most one real zero `β` in
   `[1 - c₀ / ([K : ℚ] + log |d_K| + 1), 1)`, and any such zero is simple for
   `dedekindZetaMulSubOne K`.

## References

* H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, Lemma 3.
* S. Lang, *Algebraic Number Theory*, Chapter XVI.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti NumberField NumberField.Hecke
open scoped NumberField

namespace NumberField.BrauerSiegel

/-! ### Part 1: Rational Zeta Nonvanishing on `(0, 1)` -/

/-- On the right half-plane `{s | 0 < s.re}`, `dedekindZetaCont ℚ` agrees with `riemannZeta`
away from the pole `s = 1`. -/
theorem dedekindZetaCont_rat_eq_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaCont ℚ s = riemannZeta s := by
  let F : ℂ → ℂ := Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1mem : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hF_diff_sdiff : DifferentiableOn ℂ F ({z : ℂ | 0 < z.re} \ {1}) := by
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz1)
    have hev : F =ᶠ[𝓝 z] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      exact Function.update_of_ne hw 1 _
    exact (hdiff_at.congr_of_eventuallyEq hev).differentiableWithinAt
  have hF_cont1 : ContinuousAt F 1 := by
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hopen.mem_nhds h1mem)).mp
      ⟨hF_diff_sdiff, hF_cont1⟩
  have hagree : dedekindZetaMulSubOne ℚ =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
    have hζ : dedekindZeta ℚ z = riemannZeta z := by
      rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff]
      have h1 : (fun n : ℕ ↦ (dedekindZetaCoeff ℚ n : ℂ)) = 1 := by
        ext n
        simp [dedekindZetaCoeff_rat]
      rw [h1, LSeries_one_eq_riemannZeta hz]
    dsimp [F]
    rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
      hζ, Function.update_of_ne hz1]
  have heqOn : EqOn (dedekindZetaMulSubOne ℚ) F {z : ℂ | 0 < z.re} :=
    ((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).analyticOnNhd
      hopen).eqOn_of_preconnected_of_eventuallyEq
      (hF_diff.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hmul := heqOn hs
  dsimp [F] at hmul
  rw [dedekindZetaMulSubOne_eq_mul hs0 hs1, Function.update_of_ne hs1] at hmul
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) hmul

/-- The rational Dedekind zeta function does not vanish on the real open interval `(0, 1)`. -/
theorem dedekindZetaCont_rat_ne_zero_of_Ioo {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    dedekindZetaCont ℚ (β : ℂ) ≠ 0 := by
  have hs : 0 < (β : ℂ).re := by simpa using hβ₀
  have hs1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  rw [dedekindZetaCont_rat_eq_riemannZeta hs hs1]
  open scoped ComplexOrder in
  exact ne_of_lt (TauCeti.riemannZeta_lt_zero hβ₀ hβ₁)

/-! ### Part 2: Sign of `dedekindZetaCont K` Without Real Zeros -/

/-- If `dedekindZetaCont K` has no real zero in `[1 - α, 1)` for `0 < α < 1`, then
`(dedekindZetaCont K (1 - α)).re < 0`. -/
theorem dedekindZetaCont_real_neg_of_no_zero {K : Type*} [Field K] [NumberField K]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hno : ∀ β : ℝ, 1 - α ≤ β → β < 1 → dedekindZetaCont K (β : ℂ) ≠ 0) :
    (dedekindZetaCont K ((1 - α : ℝ) : ℂ)).re < 0 := by
  let g : ℝ → ℝ := fun x ↦ (dedekindZetaMulSubOne K (x : ℂ)).re
  have hsub : Set.MapsTo (fun x : ℝ ↦ (x : ℂ)) (Icc (1 - α) 1) {s : ℂ | 0 < s.re} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith [hx.1]
  have hg_cont : ContinuousOn g (Icc (1 - α) 1) :=
    Complex.continuous_re.continuousOn.comp
      ((differentiableOn_dedekindZetaMulSubOne (K := K)).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hsub)
      (Set.mapsTo_univ _ _)
  have hg1 : 0 < g 1 := by
    dsimp [g]
    rw [dedekindZetaMulSubOne_one, Complex.ofReal_re]
    exact dedekindZeta_residue_pos K
  have hg_pos : 0 < g (1 - α) := by
    by_contra hle
    push Not at hle
    have h0mem : (0 : ℝ) ∈ Icc (g (1 - α)) (g 1) := ⟨hle, hg1.le⟩
    obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc (by linarith : 1 - α ≤ 1) hg_cont h0mem
    have hβ_lt1 : β < 1 := by
      rcases lt_or_eq_of_le hβ_mem.2 with hlt | rfl
      · exact hlt
      · linarith
    have hβ_pos : 0 < β := by linarith [hβ_mem.1]
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    have him : (dedekindZetaMulSubOne K (β : ℂ)).im = 0 :=
      dedekindZetaMulSubOne_real_im_eq_zero hβ_pos
    have hzero : dedekindZetaMulSubOne K (β : ℂ) = 0 := Complex.ext hβ_eq him
    rw [dedekindZetaMulSubOne_eq_mul hβ0 hβ1] at hzero
    exact hno β hβ_mem.1 hβ_lt1 ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hβ1))
  have hx_pos : 0 < 1 - α := by linarith
  have hx0 : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hx1 : ((1 - α : ℝ) : ℂ) ≠ 1 := by exact_mod_cast (by linarith : 1 - α ≠ 1)
  have hmul : dedekindZetaMulSubOne K ((1 - α : ℝ) : ℂ) =
      ((-α : ℝ) : ℂ) * dedekindZetaCont K ((1 - α : ℝ) : ℂ) := by
    rw [dedekindZetaMulSubOne_eq_mul hx0 hx1]
    congr 1
    push_cast
    ring
  have hre : g (1 - α) = (-α) * (dedekindZetaCont K ((1 - α : ℝ) : ℂ)).re := by
    dsimp [g]
    rw [hmul, Complex.re_ofReal_mul]
  nlinarith

/-! ### Part 3: Blaschke Factors and Product Order/Log-Derivative Helpers -/

/-- The analytic order of a finite product of analytic functions is the sum of their orders. -/
private theorem analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    analyticOrderAt (fun w ↦ ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a t ha ih =>
    have hfa : AnalyticAt ℂ (f a) z := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, AnalyticAt ℂ (f i) z :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_an : AnalyticAt ℂ (fun w ↦ ∏ i ∈ t, f i w) z :=
      Finset.analyticAt_fun_prod t fun i hi ↦ hft i hi
    have heq : (fun w ↦ ∏ i ∈ insert a t, f i w) = f a * fun w ↦ ∏ i ∈ t, f i w := by
      ext w
      exact Finset.prod_insert ha
    rw [heq, Finset.sum_insert ha, analyticOrderAt_mul hfa hprod_an, ih hft]

/-- The logarithmic derivative of a finite product of integer powers `∏ (b i)^m_i`. -/
private theorem logDeriv_finset_prod_pow {ι : Type*} (s : Finset ι)
    (b : ι → ℂ → ℂ) (m : ι → ℕ) {z : ℂ}
    (hb : ∀ i ∈ s, DifferentiableAt ℂ (b i) z ∧ b i z ≠ 0) :
    logDeriv (fun w ↦ ∏ i ∈ s, (b i w) ^ m i) z =
      ∑ i ∈ s, (m i : ℂ) * logDeriv (b i) z := by
  have h1 := logDeriv_prod (s := s) (f := fun i w ↦ (b i w) ^ m i) (x := z)
    (fun i hi ↦ pow_ne_zero _ (hb i hi).2)
    (fun i hi ↦ (hb i hi).1.pow (m i))
  have hfun : (∏ i ∈ s, fun w ↦ (b i w) ^ m i) = fun w ↦ ∏ i ∈ s, (b i w) ^ m i := by
    ext w
    exact Finset.prod_apply w s (fun i w ↦ (b i w) ^ m i)
  rw [← hfun, h1]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hd : HasDerivAt (fun w ↦ (b i w) ^ m i)
      ((m i : ℂ) * (b i z) ^ (m i - 1) * deriv (b i) z) z :=
    (hb i hi).1.hasDerivAt.pow (m i)
  rw [logDeriv_apply, hd.deriv]
  cases hmi : m i with
  | zero => simp
  | succ k =>
    have hne : b i z ≠ 0 := (hb i hi).2
    simp only [Nat.succ_sub_one, pow_succ, logDeriv_apply]
    field_simp [hne, pow_ne_zero k hne]

/-- Blaschke factor of a point `ρ` on the disk centered at `s₀` of radius `R`. -/
private def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ s : ℂ) : ℂ :=
  (R : ℂ) * (s - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s - s₀))

private theorem blaschkeFactor_denom_ne_zero {s₀ ρ s : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hprod : ‖ρ - s₀‖ * R' < R ^ 2) (hs : s ∈ ball s₀ R') :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s - s₀) ≠ 0 := by
  have hs_lt : ‖s - s₀‖ < R' := by simpa [mem_ball, dist_eq_norm] using hs
  have hnorm_lt : ‖starRingEnd ℂ (ρ - s₀) * (s - s₀)‖ < ‖(R : ℂ) ^ 2‖ := by
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    calc ‖ρ - s₀‖ * ‖s - s₀‖
        ≤ ‖ρ - s₀‖ * R' := mul_le_mul_of_nonneg_left hs_lt.le (norm_nonneg _)
      _ < R ^ 2 := hprod
  intro hzero
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (s - s₀) := sub_eq_zero.mp hzero
  rw [heq] at hnorm_lt
  exact lt_irrefl _ hnorm_lt

private theorem blaschkeFactor_differentiableOn {s₀ ρ : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hprod : ‖ρ - s₀‖ * R' < R ^ 2) :
    DifferentiableOn ℂ (blaschkeFactor s₀ R ρ) (ball s₀ R') := by
  intro s hs
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (R : ℂ) * (w - ρ)) s :=
    (differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (w - s₀)) s :=
    (differentiableAt_const _).sub
      ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _)))
  exact (hnum.div hden (blaschkeFactor_denom_ne_zero hR hprod hs)).differentiableWithinAt

private theorem blaschkeFactor_analyticOrderAt {s₀ ρ z : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hprod : ‖ρ - s₀‖ * R' < R ^ 2) (hz : z ∈ ball s₀ R') :
    analyticOrderAt (blaschkeFactor s₀ R ρ) z = if z = ρ then 1 else 0 := by
  have han : AnalyticAt ℂ (blaschkeFactor s₀ R ρ) z :=
    (blaschkeFactor_differentiableOn hR hprod).analyticOnNhd isOpen_ball z hz
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 :=
    blaschkeFactor_denom_ne_zero hR hprod hz
  by_cases hzr : z = ρ
  · subst hzr
    rw [ite_eq_left rfl]
    have hval : blaschkeFactor s₀ R z z = 0 := by simp [blaschkeFactor]
    have hnum : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * (w - z)) (R : ℂ) z := by
      simpa using ((hasDerivAt_id z).sub_const z).const_mul (R : ℂ)
    have hden : HasDerivAt
        (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (w - s₀))
        (-starRingEnd ℂ (z - s₀)) z := by
      simpa using (((hasDerivAt_id z).sub_const s₀).const_mul (starRingEnd ℂ (z - s₀))).const_sub
        ((R : ℂ) ^ 2)
    have hdiv := hnum.div hden hden_ne
    have hderiv : deriv (blaschkeFactor s₀ R z) z =
        (R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (z - s₀)) := by
      have hfun : blaschkeFactor s₀ R z =
          (fun w : ℂ ↦ (R : ℂ) * (w - z)) /
            (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (w - s₀)) := rfl
      rw [hfun, hdiv.deriv]
      simp only [sub_self, mul_zero, zero_mul, sub_zero]
      field_simp [hden_ne]
    have hderiv_ne : deriv (blaschkeFactor s₀ R z) z ≠ 0 := by
      rw [hderiv]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hden_ne
    exact han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hval hderiv_ne
  · rw [ite_eq_right hzr]
    refine han.analyticOrderAt_eq_zero.mpr ?_
    exact div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hzr)) hden_ne

private theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ s : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hs : s ∈ sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ s‖ = 1 := by
  have hw : ‖s - s₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hs
  have hwa : s - ρ ≠ 0 := by
    intro h
    have hsr : s = ρ := sub_eq_zero.mp h
    rw [hsr] at hw
    linarith
  set w : ℂ := s - s₀
  set a : ℂ := ρ - s₀
  have hmul_conj : w * starRingEnd ℂ w = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, Complex.ofReal_pow]
  have hsub : s - ρ = w - a := by dsimp [w, a]; ring
  have hden : (R : ℂ) ^ 2 - starRingEnd ℂ a * w = w * starRingEnd ℂ (w - a) := by
    rw [← hmul_conj, map_sub (starRingEnd ℂ) w a]
    ring
  rw [blaschkeFactor]
  change ‖(R : ℂ) * (s - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * w)‖ = 1
  rw [hden, hsub, norm_div, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg hR.le, hw]
  exact div_self (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr (hsub ▸ hwa)))

private theorem blaschkeFactor_apply_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = (s₀ - ρ) / (R : ℂ) := by
  simp only [blaschkeFactor, sub_self, mul_zero, sub_zero]
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hR0]

private theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ≠ s₀) :
    (logDeriv (blaschkeFactor s₀ R ρ) s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * (w - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt
      (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (w - s₀))
      (-starRingEnd ℂ (ρ - s₀)) s₀ := by
    simpa using (((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))).const_sub
      ((R : ℂ) ^ 2)
  have hden0 : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [hR0]
  have hdiv := hnum.div hden hden0
  have hld : logDeriv (blaschkeFactor s₀ R ρ) s₀ =
      (s₀ - ρ)⁻¹ - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
    have hfun : blaschkeFactor s₀ R ρ =
        (fun w : ℂ ↦ (R : ℂ) * (w - ρ)) /
          (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (w - s₀)) := rfl
    rw [logDeriv_apply, hfun, hdiv.deriv]
    change _ / ((R : ℂ) * (s₀ - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀))) = _
    simp only [sub_self, mul_zero, sub_zero]
    have hsr : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
    have hconj : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
      rw [show ρ - s₀ = -(s₀ - ρ) by ring, map_neg]
    rw [hconj]
    field_simp [hR0, hsr]
  rw [hld, Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have h2 : (starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2).re = (s₀ - ρ).re / R ^ 2 := by
    rw [div_eq_mul_inv, show ((R : ℂ) ^ 2)⁻¹ = (((R ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      mul_comm, Complex.re_ofReal_mul, Complex.conj_re, div_eq_inv_mul]
  rw [h2]
  ring

/-! ### Part 4: Uniqueness and Simplicity of Real Zeros Near `s = 1` -/

/-- Given a uniform bound `‖(s - 1) ζ_K(s)‖ ≤ B` (`1 ≤ B`) on the closed disk `‖s - 2‖ ≤ 3 / 2`,
the Dedekind zeta function `dedekindZetaCont K` has at most one real zero in `[1 - r, 1)` where
`r = 1 / (1000 * (1 + log B))`, and any such zero is simple for `dedekindZetaMulSubOne K`. -/
theorem atMostOne_real_zero_of_disk_bound {K : Type*} [Field K] [NumberField K]
    {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖dedekindZetaMulSubOne K s‖ ≤ B) :
    let r : ℝ := 1 / (1000 * (1 + Real.log B))
    (∀ β₁ β₂ : ℝ, 1 - r ≤ β₁ → β₁ < 1 → 1 - r ≤ β₂ → β₂ < 1 →
      dedekindZetaCont K (β₁ : ℂ) = 0 → dedekindZetaCont K (β₂ : ℂ) = 0 → β₁ = β₂) ∧
    (∀ β : ℝ, 1 - r ≤ β → β < 1 → dedekindZetaCont K (β : ℂ) = 0 →
      meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) = 1) := by
  intro r
  classical
  set x : ℝ := 1 + Real.log B
  have hx1 : 1 ≤ x := by
    dsimp [x]
    linarith [Real.log_nonneg hB1]
  have hx_pos : 0 < x := by linarith
  have hr_pos : 0 < r := by dsimp [r, x]; positivity
  have hr_le : r ≤ 1 / 1000 := by
    dsimp [r, x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set σ : ℝ := 4 * r
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hσ_le : σ ≤ 1 / 250 := by dsimp [σ]; linarith
  set s₀ : ℂ := ((1 + σ : ℝ) : ℂ)
  set f : ℂ → ℂ := dedekindZetaMulSubOne K
  have hopen_pos : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff : DifferentiableOn ℂ f {s : ℂ | 0 < s.re} :=
    differentiableOn_dedekindZetaMulSubOne (K := K)
  have hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} := hf_diff.analyticOnNhd hopen_pos
  -- Disk containment: `closedBall s₀ (9 / 20) ⊆ closedBall 2 (3 / 2) ∩ {s | 0 < s.re}`.
  have hcb_sub_disk : closedBall s₀ (9 / 20) ⊆ closedBall (2 : ℂ) (3 / 2) := by
    intro s hs
    simp only [mem_closedBall, dist_eq_norm] at hs ⊢
    have hs02 : ‖s₀ - 2‖ = 1 - σ := by
      rw [show s₀ - 2 = (((σ - 1 : ℝ) : ℝ) : ℂ) by dsimp [s₀]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    calc ‖s - 2‖ = ‖(s - s₀) + (s₀ - 2)‖ := by ring_nf
      _ ≤ ‖s - s₀‖ + ‖s₀ - 2‖ := norm_add_le _ _
      _ ≤ 9 / 20 + (1 - σ) := by rw [hs02]; linarith
      _ ≤ 3 / 2 := by linarith
  have hcb_sub_pos : closedBall s₀ (9 / 20) ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    simp only [mem_closedBall, dist_eq_norm] at hs
    have hre : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
    have hs0_re : s₀.re = 1 + σ := Complex.ofReal_re (1 + σ)
    simp only [Set.mem_ofPred_eq]
    have h1 : s₀.re - s.re ≤ 9 / 20 := by
      have := neg_le_of_abs_le (hre.trans hs)
      rw [Complex.sub_re] at this
      linarith
    linarith
  -- Value and lower bound at `s₀ = 1 + σ`.
  have hs0_gt1 : 1 < s₀.re := by dsimp [s₀]; simpa using hσ_pos
  have hs0_pos : s₀ ∈ {s : ℂ | 0 < s.re} := by
    simp only [Set.mem_ofPred_eq]
    linarith
  have hs0_ne0 : s₀ ≠ 0 := by intro h; rw [h] at hs0_gt1; norm_num at hs0_gt1
  have hs0_ne1 : s₀ ≠ 1 := by intro h; rw [h] at hs0_gt1; norm_num at hs0_gt1
  have hfs0_eq : f s₀ = (σ : ℂ) * dedekindZeta K s₀ := by
    dsimp [f]
    rw [dedekindZetaMulSubOne_eq_mul hs0_ne0 hs0_ne1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs0_gt1]
    congr 1
    dsimp [s₀]; push_cast; ring
  have hζs0 : (dedekindZeta K s₀).im = 0 ∧ 1 ≤ (dedekindZeta K s₀).re :=
    dedekindZeta_real_ge_one (K := K) (by linarith : 1 < 1 + σ)
  have hfs0_norm : σ ≤ ‖f s₀‖ := by
    rw [hfs0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    have h1 : 1 ≤ ‖dedekindZeta K s₀‖ :=
      hζs0.2.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    nlinarith
  have hfs0_ne : f s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfs0_norm
    linarith
  -- Step 1: Finite zero set on `closedBall s₀ (9 / 20)` and radii `2 / 5 < R < R' < 9 / 20`.
  have hZ_fin : (closedBall s₀ (9 / 20) ∩
      Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re})).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact (isCompact_closedBall s₀ (9 / 20))
      hcb_sub_pos Subset.rfl
  let Zfin : Finset ℂ := hZ_fin.toFinset
  let D : Finset ℝ := Zfin.image (fun ρ ↦ ‖ρ - s₀‖)
  obtain ⟨R, hR_Ioo, hR_notD⟩ :
      ∃ R ∈ Ioo (2 / 5 : ℝ) (9 / 20), R ∉ (D : Set ℝ) :=
    ((Set.Ioo_infinite (by norm_num : (2 / 5 : ℝ) < 9 / 20)).sdiff D.finite_toSet).nonempty
  have hR_pos : 0 < R := by linarith [hR_Ioo.1]
  have hR_avoid : ∀ ρ ∈ Zfin, ‖ρ - s₀‖ ≠ R := by
    intro ρ hρ hEq
    exact hR_notD (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, hρ, hEq⟩))
  let S : Finset ℂ := Zfin.filter (fun ρ ↦ ‖ρ - s₀‖ < R)
  -- Construct `R' ∈ (R, 9 / 20)` avoiding outer zeros and Blaschke poles on `ball s₀ R'`.
  let U₁ : Finset ℝ := (Zfin.filter (fun ρ ↦ R < ‖ρ - s₀‖)).image (fun ρ ↦ ‖ρ - s₀‖)
  let U₂ : Finset ℝ := (S.filter (fun ρ ↦ 0 < ‖ρ - s₀‖)).image (fun ρ ↦ R ^ 2 / ‖ρ - s₀‖)
  let U : Finset ℝ := insert (9 / 20 : ℝ) (U₁ ∪ U₂)
  have hU_nonempty : U.Nonempty := Finset.insert_nonempty _ _
  let u_min : ℝ := U.min' hU_nonempty
  have hR_lt_u : ∀ u ∈ U, R < u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu12
    · exact hR_Ioo.2
    · rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hu1
        exact (Finset.mem_filter.mp hρ).2
      · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hu2
        have hρS := (Finset.mem_filter.mp hρ).1
        have hρ_pos := (Finset.mem_filter.mp hρ).2
        have hρ_lt := (Finset.mem_filter.mp hρS).2
        rw [lt_div_iff₀ hρ_pos]
        nlinarith
  have hR_lt_umin : R < u_min := hR_lt_u u_min (Finset.min'_mem U hU_nonempty)
  have humin_le : u_min ≤ 9 / 20 := Finset.min'_le U _ (Finset.mem_insert_self _ _)
  set R' : ℝ := (R + u_min) / 2
  have hR_lt_R' : R < R' := by dsimp [R']; linarith
  have hR'_lt_umin : R' < u_min := by dsimp [R']; linarith
  have hR'_lt_920 : R' < 9 / 20 := lt_of_lt_of_le hR'_lt_umin humin_le
  have hR'_pos : 0 < R' := hR_pos.trans hR_lt_R'
  have hball_sub_cb : ball s₀ R' ⊆ closedBall s₀ (9 / 20) := fun z hz ↦ by
    simp only [mem_ball, mem_closedBall] at hz ⊢
    linarith
  have hball_sub_pos : ball s₀ R' ⊆ {s : ℂ | 0 < s.re} := hball_sub_cb.trans hcb_sub_pos
  have hS_prod : ∀ ρ ∈ S, ‖ρ - s₀‖ * R' < R ^ 2 := by
    intro ρ hρ
    by_cases h0 : ‖ρ - s₀‖ = 0
    · rw [h0, zero_mul]; positivity
    · have hpos : 0 < ‖ρ - s₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmem : R ^ 2 / ‖ρ - s₀‖ ∈ U :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hpos⟩, rfl⟩))
      have hle : u_min ≤ R ^ 2 / ‖ρ - s₀‖ := Finset.min'_le U _ hmem
      have hlt : R' < R ^ 2 / ‖ρ - s₀‖ := lt_of_lt_of_le hR'_lt_umin hle
      exact (lt_div_iff₀ hpos).mp hlt |> fun h ↦ by linarith
  have hS_mem_ball : ∀ ρ ∈ S, ρ ∈ ball s₀ R' := fun ρ hρ ↦ by
    have hlt : ‖ρ - s₀‖ < R := (Finset.mem_filter.mp hρ).2
    simpa [mem_ball, dist_eq_norm] using hlt.trans hR_lt_R'
  have hS_ne_s0 : ∀ ρ ∈ S, ρ ≠ s₀ := by
    intro ρ hρ hEq
    subst hEq
    have hsupp : s₀ ∈ Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re}) :=
      (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have hdiv0 : MeromorphicOn.divisor f {s : ℂ | 0 < s.re} s₀ = 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
        (hf_an s₀ (hball_sub_pos (mem_ball_self hR'_pos)))
        (hball_sub_pos (mem_ball_self hR'_pos))]
      have hord0 : analyticOrderAt f s₀ = 0 :=
        (hf_an s₀ (hball_sub_pos (mem_ball_self hR'_pos))).analyticOrderAt_eq_zero.mpr hfs0_ne
      simp [analyticOrderNatAt, hord0]
    exact hsupp hdiv0
  have hS_re_le : ∀ ρ ∈ S, ρ.re ≤ 1 := by
    intro ρ hρ
    by_contra hgt
    push Not at hgt
    have hρ_ne0 : ρ ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
    have hρ_ne1 : ρ ≠ 1 := by intro h; rw [h] at hgt; norm_num at hgt
    have hfρ_ne : f ρ ≠ 0 := by
      dsimp [f]
      rw [dedekindZetaMulSubOne_eq_mul hρ_ne0 hρ_ne1,
        dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hgt]
      exact mul_ne_zero (sub_ne_zero.mpr hρ_ne1) (dedekindZeta_ne_zero_of_one_lt_re hgt)
    have hsupp : ρ ∈ Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re}) :=
      (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have hρ_pos : ρ ∈ {s : ℂ | 0 < s.re} := hball_sub_pos (hS_mem_ball ρ hρ)
    have hdiv0 : MeromorphicOn.divisor f {s : ℂ | 0 < s.re} ρ = 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn (hf_an ρ hρ_pos) hρ_pos]
      have hord0 : analyticOrderAt f ρ = 0 :=
        (hf_an ρ hρ_pos).analyticOrderAt_eq_zero.mpr hfρ_ne
      simp [analyticOrderNatAt, hord0]
    exact hsupp hdiv0
  -- Step 2: Blaschke product `g` and divisor factorization `f = g * exp L` on `ball s₀ R'`.
  let m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  let g : ℂ → ℂ := fun s ↦ ∏ ρ ∈ S, (blaschkeFactor s₀ R ρ s) ^ m ρ
  have hg_diff : DifferentiableOn ℂ g (ball s₀ R') :=
    DifferentiableOn.fun_finsetProd fun ρ hρ ↦
      (blaschkeFactor_differentiableOn hR_pos (hS_prod ρ hρ)).pow (m ρ)
  have hg_an : AnalyticOnNhd ℂ g (ball s₀ R') := hg_diff.analyticOnNhd isOpen_ball
  have hf_an_ball : AnalyticOnNhd ℂ f (ball s₀ R') := hf_an.mono hball_sub_pos
  have hgs0_ne : g s₀ ≠ 0 := by
    dsimp [g]
    refine Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ ?_
    rw [blaschkeFactor_apply_center hR_pos]
    exact div_ne_zero (sub_ne_zero.mpr (hS_ne_s0 ρ hρ).symm) (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hdiv_eq : MeromorphicOn.divisor f (ball s₀ R') = MeromorphicOn.divisor g (ball s₀ R') := by
    ext z
    by_cases hz : z ∈ ball s₀ R'
    · rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an_ball.meromorphicOn (hf_an_ball z hz) hz,
        MeromorphicOn.divisor_eq_analyticOrderNatAt hg_an.meromorphicOn (hg_an z hz) hz]
      have hg_ord : analyticOrderAt g z = if z ∈ S then (m z : ENat) else 0 := by
        dsimp [g]
        rw [analyticOrderAt_finset_prod S (fun ρ w ↦ (blaschkeFactor s₀ R ρ w) ^ m ρ)
          (fun ρ hρ ↦ ((blaschkeFactor_differentiableOn hR_pos (hS_prod ρ hρ)).analyticOnNhd
            isOpen_ball z hz).pow (m ρ))]
        have hterm : ∀ ρ ∈ S, analyticOrderAt (fun w ↦ (blaschkeFactor s₀ R ρ w) ^ m ρ) z =
            if z = ρ then (m ρ : ENat) else 0 := fun ρ hρ ↦ by
          change analyticOrderAt (blaschkeFactor s₀ R ρ ^ m ρ) z = _
          rw [analyticOrderAt_pow ((blaschkeFactor_differentiableOn hR_pos
              (hS_prod ρ hρ)).analyticOnNhd isOpen_ball z hz),
            blaschkeFactor_analyticOrderAt hR_pos (hS_prod ρ hρ) hz]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm]
        by_cases hzS : z ∈ S
        · rw [ite_eq_left hzS, Finset.sum_eq_single z]
          · simp
          · intro ρ _ hne; exact ite_eq_right hne.symm
          · intro h; exact (h hzS).elim
        · rw [ite_eq_right hzS, Finset.sum_eq_zero]
          intro ρ hρ
          exact ite_eq_right fun (h : z = ρ) ↦ hzS (h ▸ hρ)
      have hgm : analyticOrderNatAt g z = if z ∈ S then m z else 0 := by
        simp [analyticOrderNatAt, hg_ord]
        split_ifs <;> simp
      rw [hgm]
      by_cases hzS : z ∈ S
      · simp [hzS, m]
      · simp only [hzS, ↓reduceIte, Nat.cast_zero]
        have hz_notZ : z ∉ Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re}) := by
          intro hsupp
          have hzZ : z ∈ Zfin := hZ_fin.mem_toFinset.mpr ⟨hball_sub_cb hz, hsupp⟩
          have hz_neR : ‖z - s₀‖ ≠ R := hR_avoid z hzZ
          have hz_ltR' : ‖z - s₀‖ < R' := by simpa [mem_ball, dist_eq_norm] using hz
          rcases lt_or_gt_of_ne hz_neR with hlt | hgt
          · exact hzS (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
          · have hmemU : ‖z - s₀‖ ∈ U :=
              Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzZ, hgt⟩, rfl⟩))
            have hle : u_min ≤ ‖z - s₀‖ := Finset.min'_le U _ hmemU
            linarith
        have hdiv0 : MeromorphicOn.divisor f {s : ℂ | 0 < s.re} z = 0 :=
          Function.notMem_support.mp hz_notZ
        rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
          (hf_an z (hball_sub_pos hz)) (hball_sub_pos hz)] at hdiv0
        exact_mod_cast hdiv0
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  obtain ⟨L, hL_diff, hf_fac⟩ :=
    TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      ((convex_ball s₀ R').isSimplyConnected ⟨s₀, mem_ball_self hR'_pos⟩)
      isOpen_ball hf_an_ball hg_an ⟨s₀, mem_ball_self hR'_pos, hfs0_ne⟩
      ⟨s₀, mem_ball_self hR'_pos, hgs0_ne⟩ hdiv_eq
  -- Step 3: Max modulus on `closedBall s₀ R`, Borel–Carathéodory, and `‖deriv L s₀‖ ≤ 10 * M`.
  have hcbR_sub : closedBall s₀ R ⊆ ball s₀ R' := closedBall_subset_ball hR_lt_R'
  have hexpL_diffCont : DiffContOnCl ℂ (fun s ↦ Complex.exp (L s)) (ball s₀ R) := by
    have hdiff : DifferentiableOn ℂ (fun s ↦ Complex.exp (L s)) (closedBall s₀ R) :=
      fun s hs ↦
        ((hL_diff.differentiableAt
          (isOpen_ball.mem_nhds (hcbR_sub hs))).cexp).differentiableWithinAt
    refine ⟨hdiff.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball s₀ hR_pos.ne']
    exact hdiff.continuousOn
  have hexpL_le_B : ∀ s ∈ closedBall s₀ R, ‖Complex.exp (L s)‖ ≤ B := by
    intro s hs
    have hs_cl : s ∈ closure (ball s₀ R) := by rwa [closure_ball s₀ hR_pos.ne']
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hexpL_diffCont ?_ hs_cl
    intro z hz
    have hz_sph : z ∈ sphere s₀ R := frontier_ball_subset_sphere hz
    have hz_cb : z ∈ closedBall s₀ R := sphere_subset_closedBall hz_sph
    have hgz_norm : ‖g z‖ = 1 := by
      dsimp [g]
      rw [norm_prod]
      refine Finset.prod_eq_one fun ρ hρ ↦ ?_
      rw [norm_pow, blaschkeFactor_norm_eq_one_on_sphere hR_pos (Finset.mem_filter.mp hρ).2 hz_sph,
        one_pow]
    have hfz : f z = g z * Complex.exp (L z) := hf_fac (hcbR_sub hz_cb)
    calc ‖Complex.exp (L z)‖ = ‖g z‖ * ‖Complex.exp (L z)‖ := by rw [hgz_norm, one_mul]
      _ = ‖g z * Complex.exp (L z)‖ := (norm_mul _ _).symm
      _ = ‖f z‖ := by rw [← hfz]
      _ ≤ B := hB z (hcb_sub_disk (hball_sub_cb (hcbR_sub hz_cb)))
  have hgs0_norm_le : ‖g s₀‖ ≤ 1 := by
    dsimp [g]
    rw [norm_prod]
    calc ∏ ρ ∈ S, ‖blaschkeFactor s₀ R ρ s₀ ^ m ρ‖
        ≤ ∏ _ρ ∈ S, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ by
          rw [norm_pow, blaschkeFactor_apply_center hR_pos, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hR_pos.le]
          have hle1 : ‖s₀ - ρ‖ / R ≤ 1 := by
            rw [div_le_one hR_pos, norm_sub_rev]
            exact (Finset.mem_filter.mp hρ).2.le
          exact pow_le_one₀ (by positivity) hle1
      _ = 1 := Finset.prod_const_one
  have hLs0_lower : Real.log σ ≤ (L s₀).re := by
    have h1 : σ ≤ Real.exp (L s₀).re := by
      have hfac : f s₀ = g s₀ * Complex.exp (L s₀) := hf_fac (mem_ball_self hR'_pos)
      calc σ ≤ ‖f s₀‖ := hfs0_norm
        _ = ‖g s₀‖ * Real.exp (L s₀).re := by
            rw [hfac, norm_mul, Complex.norm_exp]
        _ ≤ 1 * Real.exp (L s₀).re :=
            mul_le_mul_of_nonneg_right hgs0_norm_le (Real.exp_pos _).le
        _ = Real.exp (L s₀).re := one_mul _
    exact (Real.log_le_iff_le_exp hσ_pos).mpr h1
  set M : ℝ := Real.log (B / σ)
  have hM_pos : 0 < M := Real.log_pos (by rw [one_lt_div hσ_pos]; linarith)
  let h : ℂ → ℂ := fun w ↦ L (s₀ + w) - L s₀
  have hh_diff : DifferentiableOn ℂ h (ball 0 R) := by
    intro w hw
    have hw' : s₀ + w ∈ ball s₀ R' := by
      simp only [mem_ball, dist_zero_right] at hw
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw.trans hR_lt_R'
    exact (((hL_diff.differentiableAt (isOpen_ball.mem_nhds hw')).comp w
      (differentiableAt_id.const_add s₀)).sub (differentiableAt_const _)).differentiableWithinAt
  have hh_re : Set.MapsTo h (ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro w hw
    have hw_cb : s₀ + w ∈ closedBall s₀ R := by
      simp only [mem_ball, dist_zero_right] at hw
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hw.le
    have hexp_le : Real.exp (L (s₀ + w)).re ≤ B := by
      simpa [Complex.norm_exp] using hexpL_le_B (s₀ + w) hw_cb
    have hL_le : (L (s₀ + w)).re ≤ Real.log B :=
      (Real.le_log_iff_exp_le (by linarith)).mpr hexp_le
    simp only [Set.mem_ofPred_eq, h, Complex.sub_re]
    rw [show M = Real.log B - Real.log σ from Real.log_div (by linarith) hσ_pos.ne']
    linarith
  have hh_sphere : ∀ w ∈ sphere (0 : ℂ) (R / 2), ‖h w‖ ≤ 2 * M := by
    intro w hw
    have hwnorm : ‖w‖ = R / 2 := by simpa [mem_sphere, dist_zero_right] using hw
    have hw_ball : w ∈ ball (0 : ℂ) R := by
      simp only [mem_ball, dist_zero_right, hwnorm]
      linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hh_diff hh_re hR_pos hw_ball (by simp [h])
    rw [hwnorm] at hbc
    have halg : 2 * M * (R / 2) / (R - R / 2) = 2 * M := by
      field_simp [hR_pos.ne']
      ring
    rwa [halg] at hbc
  have hh_diffCont : DiffContOnCl ℂ h (ball 0 (R / 2)) := by
    have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
    refine ⟨hh_diff.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball (0 : ℂ) (by linarith)]
    exact (hh_diff.mono hsub).continuousOn
  have hderiv_h_eq : deriv h 0 = deriv L s₀ := by
    have hdL : HasDerivAt L (deriv L s₀) (s₀ + 0) := by
      simpa [add_zero] using
        (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))).hasDerivAt
    have hdh : HasDerivAt h (deriv L s₀) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ L (s₀ + w)) (deriv L s₀ * 1) 0 :=
        hdL.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add s₀)
      simpa [h, mul_one] using h1.sub_const (L s₀)
    exact hdh.deriv
  have hderivL_norm : ‖deriv L s₀‖ ≤ 10 * M := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R / 2)
      hh_diffCont hh_sphere
    rw [hderiv_h_eq] at h1
    calc ‖deriv L s₀‖ ≤ 2 * M / (R / 2) := h1
      _ = 4 * M / R := by ring
      _ ≤ 4 * M / (2 / 5) := div_le_div_of_nonneg_left (by linarith) (by norm_num) hR_Ioo.1.le
      _ = 10 * M := by ring
  -- Step 4: Upper bound `(logDeriv f s₀).re ≤ 1 / (4 * r)` via `LSeries.iteratedDeriv_alternating`.
  have hlogDeriv_f_le : (logDeriv f s₀).re ≤ 1 / (4 * r) := by
    open scoped ComplexOrder in
    let a : ℕ → ℂ := fun n ↦ (dedekindZetaCoeff K n : ℂ)
    have hopen_gt1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hf_ev : f =ᶠ[𝓝 s₀] (fun s : ℂ ↦ s - 1) * LSeries a := by
      filter_upwards [hopen_gt1.mem_nhds hs0_gt1] with s hs
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
      have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
      dsimp [f]
      rw [dedekindZetaMulSubOne_eq_mul hs0 hs1, dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
        dedekindZeta_eq_LSeries_dedekindZetaCoeff]
    have hL_diff_s0 : DifferentiableAt ℂ (LSeries a) s₀ := by
      have h1 := analyticOnNhd_dedekindZeta K s₀ hs0_gt1
      have heq : dedekindZeta K = LSeries a := funext (dedekindZeta_eq_LSeries_dedekindZetaCoeff K)
      rw [heq] at h1
      exact h1.differentiableAt
    have hLs0_ne : LSeries a s₀ ≠ 0 := by
      rw [← dedekindZeta_eq_LSeries_dedekindZetaCoeff]
      exact dedekindZeta_ne_zero_of_one_lt_re hs0_gt1
    have hld_eq : logDeriv f s₀ = (s₀ - 1)⁻¹ + deriv (LSeries a) s₀ / LSeries a s₀ := by
      have h1 : logDeriv f s₀ = logDeriv ((fun s : ℂ ↦ s - 1) * LSeries a) s₀ := by
        rw [logDeriv_apply, logDeriv_apply, hf_ev.deriv_eq, hf_ev.eq_of_nhds]
      have hd_sub : DifferentiableAt ℂ (fun s : ℂ ↦ s - 1) s₀ :=
        differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
      rw [h1, logDeriv_mul (f := fun s : ℂ ↦ s - 1) (g := LSeries a) s₀
        (sub_ne_zero.mpr hs0_ne1) hLs0_ne hd_sub hL_diff_s0]
      have hd1 : deriv (fun s : ℂ ↦ s - 1) s₀ = 1 := by simp
      rw [logDeriv_apply, hd1, one_div, logDeriv_apply]
    have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
      dsimp [a]
      rw [Complex.le_def]
      simp
    have habs : LSeries.abscissaOfAbsConv a < (1 + σ : ℝ) := by
      dsimp [a]
      rw [abscissaOfAbsConv_dedekindZetaCoeff K]
      exact_mod_cast (by linarith : (1 : ℝ) < 1 + σ)
    have halt : 0 ≤ (-1) ^ 1 * iteratedDeriv 1 (LSeries a) ((1 + σ : ℝ) : ℂ) :=
      LSeries.iteratedDeriv_alternating ha_nonneg habs 1
    have hderiv_re_le : (deriv (LSeries a) s₀).re ≤ 0 := by
      have hre := (Complex.le_def.mp halt).1
      rw [pow_one, iteratedDeriv_one] at hre
      simpa [s₀] using hre
    have hLs0_real : LSeries a s₀ = (((dedekindZeta K s₀).re : ℝ) : ℂ) := by
      rw [← dedekindZeta_eq_LSeries_dedekindZetaCoeff]
      exact Complex.ext rfl (by simp [hζs0.1])
    have hquot_re : (deriv (LSeries a) s₀ / LSeries a s₀).re ≤ 0 := by
      rw [hLs0_real, div_eq_mul_inv,
        show (((dedekindZeta K s₀).re : ℝ) : ℂ)⁻¹ = (((dedekindZeta K s₀).re⁻¹ : ℝ) : ℂ) by
          push_cast; rfl,
        mul_comm, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith [hζs0.2])) hderiv_re_le
    have hinv_re : ((s₀ - 1)⁻¹).re = 1 / (4 * r) := by
      rw [show s₀ - 1 = (σ : ℂ) by dsimp [s₀]; push_cast; ring,
        show (σ : ℂ)⁻¹ = ((σ⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, ← one_div]
    rw [hld_eq, Complex.add_re, hinv_re]
    linarith
  -- Step 5: Log-derivative identity at `s₀` and counting real zeros in `[1 - r, 1)`.
  have hlogDeriv_id :
      ∑ ρ ∈ S, (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re =
        (logDeriv f s₀).re - (deriv L s₀).re := by
    have hf_ev : f =ᶠ[𝓝 s₀] g * fun s ↦ Complex.exp (L s) :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR'_pos)) hf_fac
    have hld1 : logDeriv f s₀ = logDeriv g s₀ + deriv L s₀ := by
      have h0 : logDeriv f s₀ = logDeriv (g * fun s ↦ Complex.exp (L s)) s₀ := by
        rw [logDeriv_apply, logDeriv_apply, hf_ev.deriv_eq, hf_ev.eq_of_nhds]
      have hd_exp : DifferentiableAt ℂ (fun s ↦ Complex.exp (L s)) s₀ :=
        (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))).cexp
      rw [h0, logDeriv_mul (f := g) (g := fun s ↦ Complex.exp (L s)) s₀ hgs0_ne
        (Complex.exp_ne_zero _)
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))) hd_exp]
      congr 1
      have hd : HasDerivAt (fun s ↦ Complex.exp (L s))
          (Complex.exp (L s₀) * deriv L s₀) s₀ :=
        (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))).hasDerivAt.cexp
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hld_g : logDeriv g s₀ = ∑ ρ ∈ S, (m ρ : ℂ) * logDeriv (blaschkeFactor s₀ R ρ) s₀ := by
      refine logDeriv_finset_prod_pow S (fun ρ ↦ blaschkeFactor s₀ R ρ) m fun ρ hρ ↦ ?_
      refine ⟨(blaschkeFactor_differentiableOn hR_pos (hS_prod ρ hρ)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hR'_pos)), ?_⟩
      rw [blaschkeFactor_apply_center hR_pos]
      exact div_ne_zero (sub_ne_zero.mpr (hS_ne_s0 ρ hρ).symm)
        (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    have hre := congrArg Complex.re hld1
    rw [hld_g, Complex.add_re, Complex.re_sum] at hre
    have hterm : ∀ ρ ∈ S, ((m ρ : ℂ) * logDeriv (blaschkeFactor s₀ R ρ) s₀).re =
        (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re := fun ρ _ ↦ by
      rw [show (m ρ : ℂ) = (((m ρ : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl hterm] at hre
    linarith
  have hterm_nonneg : ∀ ρ ∈ S, 0 ≤ (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re := by
    intro ρ hρ
    rw [blaschkeFactor_logDeriv_center_re hR_pos (hS_ne_s0 ρ hρ)]
    have hre_pos : 0 < (s₀ - ρ).re := by
      have hs0_re : s₀.re = 1 + σ := Complex.ofReal_re (1 + σ)
      rw [Complex.sub_re, hs0_re]
      linarith [hS_re_le ρ hρ]
    have hnorm_pos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne_s0 ρ hρ).symm)
    have hnorm_lt : ‖s₀ - ρ‖ < R := by
      rw [norm_sub_rev]
      exact (Finset.mem_filter.mp hρ).2
    have hinv_pos : 0 < 1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2 := by
      have hsq : ‖s₀ - ρ‖ ^ 2 < R ^ 2 := by nlinarith
      have h1 := one_div_lt_one_div_of_lt (by positivity) hsq
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) (mul_pos hre_pos hinv_pos).le
  let Sreal : Finset ℂ := S.filter (fun ρ ↦ ∃ β : ℝ, 1 - r ≤ β ∧ β < 1 ∧ ρ = (β : ℂ))
  have hSreal_lower : ∀ ρ ∈ Sreal, 9 / (50 * r) ≤ (logDeriv (blaschkeFactor s₀ R ρ) s₀).re := by
    intro ρ hρ
    have hρS := (Finset.mem_filter.mp hρ).1
    obtain ⟨β, hβ_lo, hβ_hi, rfl⟩ := (Finset.mem_filter.mp hρ).2
    rw [blaschkeFactor_logDeriv_center_re hR_pos (hS_ne_s0 _ hρS)]
    set d : ℝ := 1 + σ - β
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hd_le : d ≤ 5 * r := by dsimp [d, σ]; linarith
    have hsub_eq : s₀ - (β : ℂ) = (d : ℂ) := by dsimp [s₀, d]; push_cast; ring
    rw [hsub_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    have h1 : d * (1 / d ^ 2 - 1 / R ^ 2) = 1 / d - d / R ^ 2 := by
      field_simp [hd_pos.ne', hR_pos.ne']
    rw [h1]
    have hinv_d : 1 / (5 * r) ≤ 1 / d := one_div_le_one_div_of_le hd_pos hd_le
    have hRsq : (4 / 25 : ℝ) ≤ R ^ 2 := by nlinarith [hR_Ioo.1]
    have hsub_le : d / R ^ 2 ≤ 1 / (50 * r) := by
      have hstep1 : d / R ^ 2 ≤ (5 * r) / (4 / 25) :=
        div_le_div₀ (by positivity) hd_le (by norm_num) hRsq
      have hstep2 : (5 * r) / (4 / 25 : ℝ) ≤ 1 / (50 * r) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hr_le]
      exact hstep1.trans hstep2
    have hcomb : 1 / (5 * r) - 1 / (50 * r) = 9 / (50 * r) := by
      field_simp [hr_pos.ne']
      ring
    linarith
  have hsum_real_le : (∑ ρ ∈ Sreal, m ρ : ℕ) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h2 : (2 : ℝ) ≤ (∑ ρ ∈ Sreal, (m ρ : ℝ)) := by
      have : (2 : ℕ) ≤ ∑ ρ ∈ Sreal, m ρ := hgt
      exact_mod_cast this
    have hlower : 2 * (9 / (50 * r)) ≤
        ∑ ρ ∈ S, (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re := by
      calc 2 * (9 / (50 * r))
          ≤ (∑ ρ ∈ Sreal, (m ρ : ℝ)) * (9 / (50 * r)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ∑ ρ ∈ Sreal, (m ρ : ℝ) * (9 / (50 * r)) := Finset.sum_mul _ _ _
        _ ≤ ∑ ρ ∈ Sreal, (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re :=
            Finset.sum_le_sum fun ρ hρ ↦
              mul_le_mul_of_nonneg_left (hSreal_lower ρ hρ) (Nat.cast_nonneg _)
        _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun ρ hρ _ ↦
              hterm_nonneg ρ hρ
    have hupper : ∑ ρ ∈ S, (m ρ : ℝ) * (logDeriv (blaschkeFactor s₀ R ρ) s₀).re ≤
        1 / (4 * r) + 10 * M := by
      rw [hlogDeriv_id]
      have hre_le : -(deriv L s₀).re ≤ 10 * M :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hderivL_norm)
      linarith
    have hcomb : 11 / (100 * r) ≤ 10 * M := by
      have h1 : 2 * (9 / (50 * r)) - 1 / (4 * r) = 11 / (100 * r) := by
        field_simp [hr_pos.ne']
        ring
      linarith
    have h110 : 11 / (100 * r) = 110 * x := by
      dsimp [r]
      field_simp [hx_pos.ne']
      ring
    have hM_bound : M < 2 * x + 6 := by
      have hBσ : B / σ = B * 250 * x := by
        dsimp [σ, r]
        field_simp [hx_pos.ne']
        ring
      have hlog250 : Real.log 250 < 8 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
          pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith
      have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
      have hM_eq : M = Real.log B + Real.log 250 + Real.log x := by
        dsimp [M]
        rw [hBσ, Real.log_mul (by positivity) hx_pos.ne',
          Real.log_mul (by linarith) (by norm_num)]
      have hlogB : Real.log B = x - 1 := by dsimp [x]; ring
      linarith
    linarith
  -- Step 6: Extract uniqueness and simplicity from `∑ ρ ∈ Sreal, m ρ ≤ 1`.
  have hzero_mem : ∀ β : ℝ, 1 - r ≤ β → β < 1 → dedekindZetaCont K (β : ℂ) = 0 →
      (β : ℂ) ∈ Sreal ∧ 1 ≤ m (β : ℂ) := by
    intro β hβ_lo hβ_hi hζβ
    have hβ_pos : 0 < β := by linarith
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_hi.ne
    have hfβ : f (β : ℂ) = 0 := by
      dsimp [f]
      rw [dedekindZetaMulSubOne_eq_mul hβ0 hβ1, hζβ, mul_zero]
    have hdist : ‖(β : ℂ) - s₀‖ < R := by
      rw [show (β : ℂ) - s₀ = ((-(1 + σ - β) : ℝ) : ℂ) by dsimp [s₀]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith [hR_Ioo.1, hr_le]
    have hβ_in_pos : (β : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp [hβ_pos]
    have hβ_an : AnalyticAt ℂ f (β : ℂ) := hf_an (β : ℂ) hβ_in_pos
    have hord_ne_top : analyticOrderAt f (β : ℂ) ≠ ⊤ :=
      hf_an.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected
        hs0_pos hβ_in_pos
        (by
          rw [(hf_an s₀ hs0_pos).analyticOrderAt_eq_zero.mpr hfs0_ne]
          exact ENat.natCast_ne_top 0)
    have hord_ne_zero : analyticOrderAt f (β : ℂ) ≠ 0 := by
      intro h0
      exact (hβ_an.analyticOrderAt_eq_zero.mp h0) hfβ
    have hm_pos : 1 ≤ m (β : ℂ) := by
      dsimp [m]
      rcases Nat.eq_zero_or_pos (analyticOrderNatAt f (β : ℂ)) with h0 | hpos
      · exfalso
        have : analyticOrderAt f (β : ℂ) = 0 := by
          rw [← Nat.cast_analyticOrderNatAt hord_ne_top, h0]; rfl
        exact hord_ne_zero this
      · exact hpos
    have hsupp : (β : ℂ) ∈ Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re}) := by
      rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
        hβ_an hβ_in_pos]
      exact Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)
    have hcb : (β : ℂ) ∈ closedBall s₀ (9 / 20) := by
      simp only [mem_closedBall, dist_eq_norm]
      linarith [hR_Ioo.2]
    have hS_mem : (β : ℂ) ∈ S :=
      Finset.mem_filter.mpr ⟨hZ_fin.mem_toFinset.mpr ⟨hcb, hsupp⟩, hdist⟩
    exact ⟨Finset.mem_filter.mpr ⟨hS_mem, ⟨β, hβ_lo, hβ_hi, rfl⟩⟩, hm_pos⟩
  refine ⟨?_, ?_⟩
  · intro β₁ β₂ h1lo h1hi h2lo h2hi hζ1 hζ2
    by_contra hne
    have h1 := hzero_mem β₁ h1lo h1hi hζ1
    have h2 := hzero_mem β₂ h2lo h2hi hζ2
    have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := by exact_mod_cast hne
    have hsub : ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ) ⊆ Sreal := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h1.1
      · exact h2.1
    have hsum2 : m (β₁ : ℂ) + m (β₂ : ℂ) ≤ ∑ ρ ∈ Sreal, m ρ := by
      calc m (β₁ : ℂ) + m (β₂ : ℂ)
          = ∑ ρ ∈ ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ), m ρ := by
            rw [Finset.sum_pair hneC]
        _ ≤ ∑ ρ ∈ Sreal, m ρ := Finset.sum_le_sum_of_subset hsub
    omega
  · intro β hβ_lo hβ_hi hζβ
    obtain ⟨hmem, hm_ge⟩ := hzero_mem β hβ_lo hβ_hi hζβ
    have hm_le : m (β : ℂ) ≤ ∑ ρ ∈ Sreal, m ρ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hm_eq : m (β : ℂ) = 1 := by omega
    have hβ_pos : 0 < β := by linarith
    have hβ_in_pos : (β : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp [hβ_pos]
    have hβ_an : AnalyticAt ℂ f (β : ℂ) := hf_an (β : ℂ) hβ_in_pos
    have hord_ne_top : analyticOrderAt f (β : ℂ) ≠ ⊤ :=
      hf_an.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected
        hs0_pos hβ_in_pos
        (by
          rw [(hf_an s₀ hs0_pos).analyticOrderAt_eq_zero.mpr hfs0_ne]
          exact ENat.natCast_ne_top 0)
    have hord_eq : analyticOrderAt f (β : ℂ) = 1 := by
      rw [← Nat.cast_analyticOrderNatAt hord_ne_top]
      exact_mod_cast hm_eq
    rw [hβ_an.meromorphicOrderAt_eq, hord_eq]
    rfl

/-- **Stark-type uniqueness and simplicity of real zeros near `s = 1`**: there exists a universal
constant `0 < c₀ ≤ 1 / 4` such that for every number field `K`, setting
`r = c₀ / ([K : ℚ] + log |d_K| + 1)`, the Dedekind zeta function `dedekindZetaCont K` has at most
one real zero in `[1 - r, 1)`, and any such zero is simple for `dedekindZetaMulSubOne K`. -/
theorem exists_atMostOne_real_zero_dedekindZeta :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
      ∀ (K : Type*) [Field K] [NumberField K],
        let r : ℝ := c₀ / (Module.finrank ℚ K + Real.log ((discr K).natAbs : ℝ) + 1)
        (∀ β₁ β₂ : ℝ, 1 - r ≤ β₁ → β₁ < 1 → 1 - r ≤ β₂ → β₂ < 1 →
          dedekindZetaCont K (β₁ : ℂ) = 0 → dedekindZetaCont K (β₂ : ℂ) = 0 → β₁ = β₂) ∧
        (∀ β : ℝ, 1 - r ≤ β → β < 1 → dedekindZetaCont K (β : ℂ) = 0 →
          meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) = 1) := by
  obtain ⟨C₁, hC₁, hdisk⟩ := exists_norm_dedekindZetaMulSubOne_le
  set L₁ : ℝ := max 2 (Real.log C₁)
  have hL₁_ge2 : 2 ≤ L₁ := le_max_left _ _
  have hL₁_pos : 0 < L₁ := by linarith
  refine ⟨1 / (1000 * L₁), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro K _ _
    set n : ℕ := Module.finrank ℚ K
    set D : ℝ := ((discr K).natAbs : ℝ)
    have hD1 : 1 ≤ D := by
      dsimp [D]
      exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr (discr_ne_zero K))
    have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD1
    set B : ℝ := C₁ ^ n * D ^ 2
    have hB1 : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ C₁ ^ n := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD1
      nlinarith
    have hlogB_le : 1 + Real.log B ≤ L₁ * ((n : ℝ) + Real.log D + 1) := by
      have hlogB : Real.log B = (n : ℝ) * Real.log C₁ + 2 * Real.log D := by
        dsimp [B]
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      have hlogC : Real.log C₁ ≤ L₁ := le_max_right _ _
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [hlogB]
      nlinarith
    set r_small : ℝ :=
      (1 / (1000 * L₁)) / ((n : ℝ) + Real.log D + 1)
    set r_big : ℝ := 1 / (1000 * (1 + Real.log B))
    have hr_le : r_small ≤ r_big := by
      dsimp [r_small, r_big]
      have hden_pos : 0 < (n : ℝ) + Real.log D + 1 := by positivity
      have h1 : 1 / (1000 * L₁) / ((n : ℝ) + Real.log D + 1) =
          1 / (1000 * (L₁ * ((n : ℝ) + Real.log D + 1))) := by
        field_simp [hL₁_pos.ne', hden_pos.ne']
      have h1B_pos : 0 < 1000 * (1 + Real.log B) := by linarith [Real.log_nonneg hB1]
      rw [h1]
      exact one_div_le_one_div_of_le h1B_pos (by linarith)
    have hmain := atMostOne_real_zero_of_disk_bound (K := K) hB1 (hdisk K)
    refine ⟨fun β₁ β₂ h1lo h1hi h2lo h2hi hζ1 hζ2 ↦
      hmain.1 β₁ β₂ (by linarith) h1hi (by linarith) h2hi hζ1 hζ2,
      fun β hβlo hβhi hζβ ↦ hmain.2 β (by linarith) hβhi hζβ⟩

end NumberField.BrauerSiegel

end
