module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Finite-Blaschke Factorization of the Completed Riemann Zeta Function

This module establishes:

1. Basic zero properties of the entire completion `ξ(s) := zetaEntireCompletion s`,
   including `ξ(1/2) ≠ 0` and the strip location `0 < Re ρ < 1` of all zeros of `ξ`.
2. A **finite-Blaschke representation** `exists_finite_blaschke_logDeriv_zetaEntireCompletion` of
   `logDeriv ξ` on any disc `‖w‖ ≤ R / 4` (with `s = 1/2 + w`) with an explicit
   `O(‖w‖ * log R / R)` error bound, obtained via
   `TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq`, Borel–Carathéodory, Cauchy's
   second-derivative estimate, and Jensen's zero-count bound.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Nonvanishing at `1/2` and zero location of `zetaEntireCompletion` -/

/-- The completed zeta function does not vanish at `s = 1 / 2`. -/
theorem zetaEntireCompletion_half_ne_zero :
    TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ) ≠ 0 := by
  have h0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul h0 h1]
  have hsub : (1 / 2 : ℂ) - 1 ≠ 0 := by norm_num
  have hG : Gammaℝ (1 / 2 : ℂ) ≠ 0 := by
    rw [Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
    rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  have hζ : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
    have hlt := TauCeti.riemannZeta_lt_zero (σ := 1 / 2) (by norm_num) (by norm_num)
    intro heq
    have heq' : riemannZeta ((1 / 2 : ℝ) : ℂ) = 0 := by simpa using heq
    rw [heq'] at hlt
    exact lt_irrefl _ hlt
  have hcomp :
      completedRiemannZeta (1 / 2 : ℂ) = Gammaℝ (1 / 2 : ℂ) * riemannZeta (1 / 2 : ℂ) := by
    have hdef := riemannZeta_def_of_ne_zero h0
    rw [hdef, mul_div_cancel₀ _ hG]
  rw [hcomp]
  exact mul_ne_zero (mul_ne_zero h0 hsub) (mul_ne_zero hG hζ)

/-- Every zero of `zetaEntireCompletion` lies in the open critical strip `0 < Re ρ < 1` and is a
zero of `riemannZeta`. -/
theorem zero_strip_of_zetaEntireCompletion_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 := by
  have hne0 : ρ ≠ 0 := by
    intro h; rw [h, TauCeti.LFunctions.zetaEntireCompletion_zero] at hρ; exact one_ne_zero hρ
  have hne1 : ρ ≠ 1 := by
    intro h; rw [h, TauCeti.LFunctions.zetaEntireCompletion_one] at hρ; exact one_ne_zero hρ
  have hcomp_eq : ∀ z : ℂ, 0 < z.re →
      completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; linarith
    have hG : Gammaℝ z ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    rw [riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hG]
  have hlt1 : ρ.re < 1 := by
    by_contra hge
    push Not at hge
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hne0 hne1,
      hcomp_eq ρ (by linarith)] at hρ
    have hG : Gammaℝ ρ ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    have hζ : riemannZeta ρ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hge
    exact mul_ne_zero (mul_ne_zero hne0 (sub_ne_zero.mpr hne1)) (mul_ne_zero hG hζ) hρ
  have hgt0 : 0 < ρ.re := by
    by_contra hle
    push Not at hle
    have h1ρ : TauCeti.LFunctions.zetaEntireCompletion (1 - ρ) = 0 := by
      rw [TauCeti.LFunctions.zetaEntireCompletion_one_sub, hρ]
    have h1ne0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hne1.symm
    have h1ne1 : 1 - ρ ≠ 1 := by intro h; exact hne0 (by linear_combination -h)
    have h1re : 1 ≤ (1 - ρ).re := by simp; linarith
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul h1ne0 h1ne1,
      hcomp_eq (1 - ρ) (by linarith)] at h1ρ
    have hG : Gammaℝ (1 - ρ) ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    have hζ : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1re
    exact mul_ne_zero (mul_ne_zero h1ne0 (sub_ne_zero.mpr h1ne1)) (mul_ne_zero hG hζ) h1ρ
  have hζ0 : riemannZeta ρ = 0 := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hne0 hne1, hcomp_eq ρ hgt0] at hρ
    have hG : Gammaℝ ρ ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    rcases mul_eq_zero.mp hρ with hpre | hgr
    · exfalso; exact mul_ne_zero hne0 (sub_ne_zero.mpr hne1) hpre
    · rcases mul_eq_zero.mp hgr with hG0 | hζ
      · exact absurd hG0 hG
      · exact hζ
  exact ⟨hgt0, hlt1, hζ0⟩

/-- Every zero of `riemannZeta` with `0 < Re ρ` is a zero of `zetaEntireCompletion`. -/
theorem zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (hre : 0 < ρ.re) :
    TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  have hne0 : ρ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
  have hne1 : ρ ≠ 1 := fun h ↦ by
    have := riemannZeta_ne_zero_of_one_le_re (s := 1) (by simp)
    rw [h] at hζ; exact this hζ
  have hG : Gammaℝ ρ ≠ 0 := by
    rw [Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  have hcomp : completedRiemannZeta ρ = Gammaℝ ρ * riemannZeta ρ := by
    rw [riemannZeta_def_of_ne_zero hne0, mul_div_cancel₀ _ hG]
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hne0 hne1, hcomp, hζ, mul_zero, mul_zero]

/-! ### 2. Finite-Blaschke representation of `logDeriv ξ` -/

private noncomputable def xiShifted (w : ℂ) : ℂ :=
  TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + w)

private lemma xiShifted_diff : Differentiable ℂ xiShifted :=
  TauCeti.LFunctions.differentiable_zetaEntireCompletion.comp
    (differentiable_const (1 / 2 : ℂ) |>.add differentiable_id)

private lemma xiShifted_anal : AnalyticOnNhd ℂ xiShifted Set.univ :=
  xiShifted_diff.differentiableOn.analyticOnNhd isOpen_univ

private lemma xiShifted_even (w : ℂ) : xiShifted (-w) = xiShifted w := by
  unfold xiShifted
  have h : (1 / 2 : ℂ) + -w = 1 - ((1 / 2 : ℂ) + w) := by ring
  rw [h, TauCeti.LFunctions.zetaEntireCompletion_one_sub]

private lemma xiShifted_conj (w : ℂ) : xiShifted (conj w) = conj (xiShifted w) := by
  unfold xiShifted
  have h : (1 / 2 : ℂ) + conj w = conj ((1 / 2 : ℂ) + w) := by
    rw [map_add, show conj (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat]]
  rw [h, zetaEntireCompletion_conj]

private lemma xiShifted_zero_ne_zero : xiShifted 0 ≠ 0 := by
  simpa [xiShifted] using zetaEntireCompletion_half_ne_zero

private lemma norm_xiShifted_le (w : ℂ) :
    ‖xiShifted w‖ ≤ Real.exp (2 * (‖w‖ + 3) * Real.log (‖w‖ + 3) + 14) := by
  unfold xiShifted
  refine (norm_zetaEntireCompletion_le ((1 / 2 : ℂ) + w)).trans ?_
  apply Real.exp_le_exp.mpr
  have hle : ‖(1 / 2 : ℂ) + w‖ + 2 ≤ ‖w‖ + 3 := by
    have h1 : ‖(1 / 2 : ℂ) + w‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖w‖ := norm_add_le _ _
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    linarith
  have hlog : Real.log (‖(1 / 2 : ℂ) + w‖ + 2) ≤ Real.log (‖w‖ + 3) :=
    Real.log_le_log (by positivity) hle
  have hlog_nn : 0 ≤ Real.log (‖(1 / 2 : ℂ) + w‖ + 2) :=
    Real.log_nonneg (by linarith [norm_nonneg ((1 / 2 : ℂ) + w)])
  nlinarith [norm_nonneg w, norm_nonneg ((1 / 2 : ℂ) + w)]

private lemma xiShifted_analyticOrderAt_ne_top (a : ℂ) :
    analyticOrderAt xiShifted a ≠ ⊤ := by
  have hm := xiShifted_anal.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    ⟨0, Set.mem_univ 0, xiShifted_zero_ne_zero⟩ (Set.mem_univ a)
  rw [(xiShifted_anal a (Set.mem_univ a)).meromorphicOrderAt_eq] at hm
  intro htop
  rw [htop] at hm
  exact hm rfl

private lemma analyticOrderNatAt_xiShifted_neg (a : ℂ) :
    analyticOrderNatAt xiShifted (-a) = analyticOrderNatAt xiShifted a := by
  set n := analyticOrderNatAt xiShifted a
  have hfa : AnalyticAt ℂ xiShifted a := xiShifted_anal a (Set.mem_univ a)
  have hfna : AnalyticAt ℂ xiShifted (-a) := xiShifted_anal (-a) (Set.mem_univ (-a))
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.analyticOrderAt_ne_top.mp (xiShifted_analyticOrderAt_ne_top a)
  rw [hfna.analyticOrderNatAt_eq_iff (xiShifted_analyticOrderAt_ne_top (-a))]
  refine ⟨fun z ↦ (-1 : ℂ) ^ n * g (-z), ?_, ?_, ?_⟩
  · have hgn : AnalyticAt ℂ (fun z : ℂ ↦ -z) (-a) :=
      (analyticAt_id (𝕜 := ℂ) (z := -a)).neg
    have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ g (-z)) (-a) := by
      have hg' : AnalyticAt ℂ g (- -a) := by rwa [neg_neg]
      exact hg'.comp hgn
    exact analyticAt_const.mul hcomp
  · exact mul_ne_zero (pow_ne_zero n (by norm_num)) (by simpa using hg0)
  · have hcont : ContinuousAt (fun z : ℂ ↦ -z) (-a) := continuous_neg.continuousAt
    have hev : ∀ᶠ z in 𝓝 (-a), xiShifted (-z) = (-z - a) ^ n • g (-z) := by
      have hmap : Tendsto (fun z : ℂ ↦ -z) (𝓝 (-a)) (𝓝 a) := by
        simpa using hcont.tendsto
      exact hmap.eventually hfg
    filter_upwards [hev] with z hz
    rw [← xiShifted_even z, hz, smul_eq_mul, smul_eq_mul]
    have hpow : (-z - a) ^ n = (z - -a) ^ n * (-1 : ℂ) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow]; ring

private lemma analyticOrderNatAt_xiShifted_conj (a : ℂ) :
    analyticOrderNatAt xiShifted (conj a) = analyticOrderNatAt xiShifted a := by
  set n := analyticOrderNatAt xiShifted a
  have hfa : AnalyticAt ℂ xiShifted a := xiShifted_anal a (Set.mem_univ a)
  have hfca : AnalyticAt ℂ xiShifted (conj a) := xiShifted_anal (conj a) (Set.mem_univ (conj a))
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.analyticOrderAt_ne_top.mp (xiShifted_analyticOrderAt_ne_top a)
  obtain ⟨r, hr, hgr⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hgd : DifferentiableOn ℂ g (Metric.ball a r) := fun z hz ↦
    (hgr (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have hhd : DifferentiableOn ℂ (fun z ↦ conj (g (conj z))) (Metric.ball (conj a) r) := by
    refine (TauCeti.differentiableOn_conj_conj hgd).mono fun z hz ↦ ?_
    refine ⟨conj z, ?_, Complex.conj_conj z⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hnorm : ‖conj z - a‖ = ‖z - conj a‖ := by
      rw [← Complex.norm_conj (z - conj a), map_sub, Complex.conj_conj]
    rwa [hnorm]
  have hha : AnalyticAt ℂ (fun z ↦ conj (g (conj z))) (conj a) :=
    hhd.analyticOnNhd Metric.isOpen_ball (conj a) (Metric.mem_ball_self hr)
  rw [hfca.analyticOrderNatAt_eq_iff (xiShifted_analyticOrderAt_ne_top (conj a))]
  refine ⟨fun z ↦ conj (g (conj z)), hha, ?_, ?_⟩
  · dsimp only
    rw [Complex.conj_conj]
    intro h0; exact hg0 (by simpa using congrArg conj h0)
  · have hmap : Tendsto (fun z : ℂ ↦ conj z) (𝓝 (conj a)) (𝓝 a) := by
      have h1 := (Complex.continuous_conj.continuousAt (x := conj a)).tendsto
      rwa [Complex.conj_conj] at h1
    filter_upwards [hmap.eventually hfg] with z hz
    have h1 : xiShifted z = conj (xiShifted (conj z)) := by
      rw [xiShifted_conj, Complex.conj_conj]
    rw [h1, hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

private lemma analyticOrderNatAt_xiShifted_neg_conj (a : ℂ) :
    analyticOrderNatAt xiShifted (-conj a) = analyticOrderNatAt xiShifted a := by
  rw [analyticOrderNatAt_xiShifted_neg, analyticOrderNatAt_xiShifted_conj]

private lemma divisor_sub_const_ball {a : ℂ} {R' : ℝ} :
    ∀ z ∈ Metric.ball (0 : ℂ) R',
      MeromorphicOn.divisor (fun w : ℂ ↦ w - a) (Metric.ball (0 : ℂ) R') z =
        if z = a then 1 else 0 := by
  intro z hz
  have hanal : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - a) (Metric.ball (0 : ℂ) R') :=
    fun _ _ ↦ analyticAt_id.sub analyticAt_const
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hanal.meromorphicOn (hanal z hz) hz]
  by_cases hza : z = a
  · subst hza
    have hord : analyticOrderAt (fun w : ℂ ↦ w - z) z = 1 :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
        (by simp)
    simp [analyticOrderNatAt, hord]
  · have hord : analyticOrderAt (fun w : ℂ ↦ w - a) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr hza))
    simp [analyticOrderNatAt, hord, hza]

private lemma divisor_eq_zero_of_ne_zero_on {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) :
    MeromorphicOn.divisor f U = 0 := by
  ext z
  by_cases hz : z ∈ U
  · rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf.meromorphicOn (hf z hz) hz]
    have hord : analyticOrderAt f z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr (hne z hz))
    simp [analyticOrderNatAt, hord]
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    rfl

private lemma logDeriv_pow_eq {h : ℂ → ℂ} {w : ℂ} (hh : DifferentiableAt ℂ h w)
    (hh0 : h w ≠ 0) (n : ℕ) :
    logDeriv (fun z ↦ (h z) ^ n) w = (n : ℂ) * logDeriv h w := by
  rw [logDeriv_apply, logDeriv_apply]
  have hd : HasDerivAt (fun z ↦ (h z) ^ n) ((n : ℂ) * (h w) ^ (n - 1) * deriv h w) w :=
    hh.hasDerivAt.pow n
  rw [hd.deriv]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hh0, pow_ne_zero m hh0]

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (w : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, f i z) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    nlinarith

/-- Finite-Blaschke approximation to `logDeriv zetaEntireCompletion` on `‖w‖ ≤ R / 4`
(with `s = 1/2 + w`), together with the symmetry and Jensen zero-count bound for the zeros
inside `ball 0 R`. -/
theorem exists_finite_blaschke_logDeriv_zetaEntireCompletion (R₀ : ℝ) (hR₀ : 4 ≤ R₀) :
    ∃ (R : ℝ) (S : Finset ℂ),
      R₀ < R ∧ R < R₀ + 1 ∧
      (∀ a : ℂ, a ∈ S ↔
        TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + a) = 0 ∧ ‖a‖ < R) ∧
      (∀ a : ℂ,
        TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + a) = 0 → ‖a‖ ≠ R) ∧
      (∀ a ∈ S, -a ∈ S ∧ -conj a ∈ S) ∧
      (∀ a : ℂ,
        analyticOrderNatAt
          (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)) (-a) =
          analyticOrderNatAt
            (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)) a ∧
        analyticOrderNatAt
          (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)) (-conj a) =
          analyticOrderNatAt
            (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)) a) ∧
      (∑ a ∈ S, (analyticOrderNatAt
          (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)) a : ℝ)) ≤
        (2 * (2 * R + 3) * Real.log (2 * R + 3) + 14 -
          Real.log ‖TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ)‖) / Real.log 2 ∧
      ∀ w : ℂ, ‖w‖ ≤ R / 4 →
        TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + w) ≠ 0 →
        ‖logDeriv TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + w) -
          ∑ a ∈ S, (analyticOrderNatAt
            (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + z)) a : ℂ) /
            (w - a)‖ ≤
          68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 -
            Real.log ‖TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ)‖) *
            ‖w‖ / R ^ 2 := by
  classical
  -- Step 1: Collect finitely many zeros of `xiShifted` in `closedBall 0 (R₀ + 1)`.
  have hfin_supp :
      (Metric.closedBall (0 : ℂ) (R₀ + 1) ∩
        (MeromorphicOn.divisor xiShifted Set.univ).support).Finite :=
    LocallyFiniteSupport.finite_inter_support_of_isCompact
      (Function.locallyFinsupp.locallyFiniteSupport (MeromorphicOn.divisor xiShifted Set.univ))
      (isCompact_closedBall 0 (R₀ + 1))
  have hmem_supp : ∀ a : ℂ, a ∈ (MeromorphicOn.divisor xiShifted Set.univ).support ↔
      xiShifted a = 0 := by
    intro a
    rw [Function.mem_support,
      MeromorphicOn.divisor_eq_analyticOrderNatAt xiShifted_anal.meromorphicOn
        (xiShifted_anal a (Set.mem_univ a)) (Set.mem_univ a)]
    constructor
    · intro hne
      have hne' : analyticOrderNatAt xiShifted a ≠ 0 := by exact_mod_cast hne
      exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hne'
    · intro h0
      have hne_top := xiShifted_analyticOrderAt_ne_top a
      have hne0 : analyticOrderAt xiShifted a ≠ 0 :=
        analyticOrderAt_ne_zero.mpr ⟨xiShifted_anal a (Set.mem_univ a), h0⟩
      have hnat : analyticOrderNatAt xiShifted a ≠ 0 := by
        intro hz
        apply hne0
        rw [← Nat.cast_analyticOrderNatAt hne_top, hz, Nat.cast_zero]
      exact_mod_cast hnat
  set Z1 : Finset ℂ := hfin_supp.toFinset
  have hZ1 : ∀ a : ℂ, a ∈ Z1 ↔ ‖a‖ ≤ R₀ + 1 ∧ xiShifted a = 0 := by
    intro a
    simp only [Z1, Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, hmem_supp]
  -- Pick `R ∈ (R₀, R₀ + 1)` avoiding `{‖a‖ | a ∈ Z1}`.
  have hinf : (Set.Ioo R₀ (R₀ + 1)).Infinite := Set.Ioo_infinite (by linarith)
  have hdiff_ne :
      (Set.Ioo R₀ (R₀ + 1) \ (Z1.image (fun a : ℂ ↦ ‖a‖) : Set ℝ)).Nonempty :=
    (hinf.sdiff (Z1.image (fun a : ℂ ↦ ‖a‖)).finite_toSet).nonempty
  obtain ⟨R, ⟨hR_gt, hR_lt⟩, hR_avoid⟩ := hdiff_ne
  have hR_pos : 0 < R := by linarith
  have hno_sphere : ∀ a : ℂ, xiShifted a = 0 → ‖a‖ ≠ R := by
    intro a ha hnorm
    apply hR_avoid
    simp only [Finset.mem_coe, Finset.mem_image]
    exact ⟨a, (hZ1 a).mpr ⟨by linarith, ha⟩, hnorm⟩
  set S : Finset ℂ := Z1.filter (fun a ↦ ‖a‖ < R)
  have hS_iff : ∀ a : ℂ, a ∈ S ↔ xiShifted a = 0 ∧ ‖a‖ < R := by
    intro a
    simp only [S, Finset.mem_filter, hZ1]
    constructor
    · rintro ⟨⟨_, h0⟩, hlt⟩; exact ⟨h0, hlt⟩
    · rintro ⟨h0, hlt⟩; exact ⟨⟨by linarith, h0⟩, hlt⟩
  have hS_sym : ∀ a ∈ S, -a ∈ S ∧ -conj a ∈ S := by
    intro a ha
    obtain ⟨h0, hlt⟩ := (hS_iff a).mp ha
    refine ⟨(hS_iff (-a)).mpr ⟨by rw [xiShifted_even, h0], by simpa using hlt⟩,
      (hS_iff (-conj a)).mpr ⟨?_, by simpa using hlt⟩⟩
    rw [xiShifted_even, xiShifted_conj, h0, map_zero]
  have hS_ne0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha h0
    rw [h0] at ha
    exact xiShifted_zero_ne_zero ((hS_iff 0).mp ha).1
  -- Step 2: Pick `R' ∈ (R, R₀ + 1)` avoiding extra zeros with `‖a‖ * R' < R^2`.
  have hex_R' : ∃ R' : ℝ, R < R' ∧ R' < R₀ + 1 ∧
      (∀ a ∈ Z1, R < ‖a‖ → R' ≤ ‖a‖) ∧
      (∀ a ∈ S, ‖a‖ * R' < R ^ 2) := by
    set gaps : Finset ℝ :=
      {R₀ + 1 - R} ∪
      ((Z1.filter (fun a ↦ R < ‖a‖)).image (fun a ↦ ‖a‖ - R)) ∪
      (S.image (fun a ↦ R ^ 2 / ‖a‖ - R))
    have hgaps_ne : gaps.Nonempty := ⟨R₀ + 1 - R, by simp [gaps]⟩
    have hgaps_pos : ∀ x ∈ gaps, 0 < x := by
      intro x hx
      simp only [gaps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter] at hx
      rcases hx with (rfl | ⟨a, ⟨_, hgt⟩, rfl⟩) | ⟨a, ha, rfl⟩
      · linarith
      · linarith
      · have hpos_a : 0 < ‖a‖ := norm_pos_iff.mpr (hS_ne0 a ha)
        have hlt_a : ‖a‖ < R := ((hS_iff a).mp ha).2
        have : R < R ^ 2 / ‖a‖ := by
          rw [lt_div_iff₀ hpos_a]; nlinarith
        linarith
    set δ := gaps.min' hgaps_ne
    have hδ_pos : 0 < δ := hgaps_pos δ (Finset.min'_mem gaps hgaps_ne)
    refine ⟨R + δ / 2, by linarith, ?_, ?_, ?_⟩
    · have h1 : δ ≤ R₀ + 1 - R := Finset.min'_le gaps _ (by simp [gaps])
      linarith
    · intro a ha hgt
      have h1 : δ ≤ ‖a‖ - R := Finset.min'_le gaps _ (by
        simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inl (Or.inr ⟨a, ⟨ha, hgt⟩, rfl⟩))
      linarith
    · intro a ha
      have hpos_a : 0 < ‖a‖ := norm_pos_iff.mpr (hS_ne0 a ha)
      have h1 : δ ≤ R ^ 2 / ‖a‖ - R := Finset.min'_le gaps _ (by
        simp only [gaps, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨a, ha, rfl⟩)
      have h2 : R + δ / 2 < R ^ 2 / ‖a‖ := by linarith
      rw [lt_div_iff₀ hpos_a] at h2
      linarith
  obtain ⟨R', hR'_gt, hR'_lt, hR'_no_extra, hR'_denom⟩ := hex_R'
  have hR'_pos : 0 < R' := by linarith
  -- Step 3: Build the finite Blaschke product `B` on `ball 0 R'`.
  set m : ℂ → ℕ := analyticOrderNatAt xiShifted
  set bfac : ℂ → ℂ → ℂ := fun a w ↦
    (R : ℂ) * (w - a) / ((R : ℂ) ^ 2 - conj a * w)
  set B : ℂ → ℂ := fun w ↦ ∏ a ∈ S, (bfac a w) ^ m a
  have hden_ne :
      ∀ a ∈ S, ∀ w ∈ Metric.ball (0 : ℂ) R', (R : ℂ) ^ 2 - conj a * w ≠ 0 := by
    intro a ha w hw h0
    have hw_lt : ‖w‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have heq : (R : ℂ) ^ 2 = conj a * w := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      norm_mul, Complex.norm_conj] at hnorm
    have hlt1 : ‖a‖ * ‖w‖ ≤ ‖a‖ * R' :=
      mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg _)
    linarith [hR'_denom a ha]
  have hbfac_anal : ∀ a ∈ S, AnalyticOnNhd ℂ (bfac a) (Metric.ball (0 : ℂ) R') := by
    intro a ha
    have hdiff : DifferentiableOn ℂ (bfac a) (Metric.ball (0 : ℂ) R') := by
      intro w hw
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (R : ℂ) * (z - a)) w :=
        (differentiableAt_const (R : ℂ)).mul (differentiableAt_id.sub (differentiableAt_const a))
      have hden : DifferentiableAt ℂ (fun z : ℂ ↦ (R : ℂ) ^ 2 - conj a * z) w :=
        (differentiableAt_const ((R : ℂ) ^ 2)).sub
          ((differentiableAt_const (conj a)).mul differentiableAt_id)
      exact (hnum.div hden (hden_ne a ha w hw)).differentiableWithinAt
    exact hdiff.analyticOnNhd Metric.isOpen_ball
  have hB_anal : AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) R') := by
    have hdiff : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) R') := fun w hw ↦
      (differentiableAt_finset_prod S (fun a z ↦ (bfac a z) ^ m a) w
        fun a ha ↦ ((hbfac_anal a ha w hw).differentiableAt).pow (m a)).differentiableWithinAt
    exact hdiff.analyticOnNhd Metric.isOpen_ball
  -- Divisor equality: `divisor xiShifted (ball 0 R') = divisor B (ball 0 R')`.
  have hdiv_eq : MeromorphicOn.divisor xiShifted (Metric.ball (0 : ℂ) R') =
      MeromorphicOn.divisor B (Metric.ball (0 : ℂ) R') := by
    have hconn : IsConnected (Metric.ball (0 : ℂ) R') :=
      (convex_ball (0 : ℂ) R').isConnected ⟨0, Metric.mem_ball_self hR'_pos⟩
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hB_div : MeromorphicOn.divisor B (Metric.ball (0 : ℂ) R') =
        ∑ a ∈ S, (m a) • MeromorphicOn.divisor (bfac a) (Metric.ball (0 : ℂ) R') := by
      have h1 := MeromorphicOn.divisor_fun_prod (U := Metric.ball (0 : ℂ) R')
        (s := S) (f := fun a w ↦ (bfac a w) ^ m a)
        (fun a ha ↦ ((hbfac_anal a ha).pow (m a)).meromorphicOn)
        (fun a ha z hz ↦ ((hbfac_anal a ha).pow (m a)).meromorphicOrderAt_ne_top_of_exists_ne_zero
          hconn ⟨0, Metric.mem_ball_self hR'_pos, pow_ne_zero (m a) (by
            simp only [bfac, zero_sub, mul_zero, sub_zero]
            exact div_ne_zero (mul_ne_zero hR_ne (neg_ne_zero.mpr (hS_ne0 a ha)))
              (pow_ne_zero 2 hR_ne))⟩ hz)
      rw [h1]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      exact MeromorphicOn.divisor_fun_pow (hbfac_anal a ha).meromorphicOn (m a)
    have hbfac_div : ∀ a ∈ S,
        MeromorphicOn.divisor (bfac a) (Metric.ball (0 : ℂ) R') =
        MeromorphicOn.divisor (fun w : ℂ ↦ w - a) (Metric.ball (0 : ℂ) R') := by
      intro a ha
      have hnum :
          AnalyticOnNhd ℂ (fun w : ℂ ↦ (R : ℂ) * (w - a)) (Metric.ball (0 : ℂ) R') :=
        fun _ _ ↦ analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
      have hden_a : AnalyticOnNhd ℂ (fun w : ℂ ↦ (R : ℂ) ^ 2 - conj a * w)
          (Metric.ball (0 : ℂ) R') :=
        fun _ _ ↦ analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
      have hden_inv_a :
          AnalyticOnNhd ℂ (fun w : ℂ ↦ ((R : ℂ) ^ 2 - conj a * w)⁻¹)
            (Metric.ball (0 : ℂ) R') :=
        fun w hw ↦ (hden_a w hw).inv (hden_ne a ha w hw)
      have hdiv_step : bfac a =
          (fun w : ℂ ↦ (R : ℂ) * (w - a)) *
            (fun w : ℂ ↦ (R : ℂ) ^ 2 - conj a * w)⁻¹ := by
        ext w; simp [bfac, div_eq_mul_inv]
      have hnum_nt : ∀ z ∈ Metric.ball (0 : ℂ) R',
          meromorphicOrderAt (fun w : ℂ ↦ (R : ℂ) * (w - a)) z ≠ ⊤ := fun z hz ↦
        hnum.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn
          ⟨0, Metric.mem_ball_self hR'_pos, by
            simp only [zero_sub]
            exact mul_ne_zero hR_ne (neg_ne_zero.mpr (hS_ne0 a ha))⟩ hz
      have hden_inv_nt : ∀ z ∈ Metric.ball (0 : ℂ) R',
          meromorphicOrderAt (fun w : ℂ ↦ (R : ℂ) ^ 2 - conj a * w)⁻¹ z ≠ ⊤ :=
        fun z hz ↦
          hden_inv_a.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn
            ⟨0, Metric.mem_ball_self hR'_pos,
              inv_ne_zero (hden_ne a ha 0 (Metric.mem_ball_self hR'_pos))⟩ hz
      rw [hdiv_step, MeromorphicOn.divisor_mul hnum.meromorphicOn hden_a.meromorphicOn.inv
        hnum_nt hden_inv_nt,
        MeromorphicOn.divisor_inv, divisor_eq_zero_of_ne_zero_on hden_a (hden_ne a ha),
        neg_zero, add_zero]
      have hconst : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (R : ℂ)) (Metric.ball (0 : ℂ) R') :=
        fun _ _ ↦ analyticAt_const
      have hlin : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - a) (Metric.ball (0 : ℂ) R') :=
        fun _ _ ↦ analyticAt_id.sub analyticAt_const
      have hconst_nt : ∀ z ∈ Metric.ball (0 : ℂ) R',
          meromorphicOrderAt (fun _ : ℂ ↦ (R : ℂ)) z ≠ ⊤ := fun z hz ↦
        hconst.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn
          ⟨0, Metric.mem_ball_self hR'_pos, hR_ne⟩ hz
      have hlin_nt : ∀ z ∈ Metric.ball (0 : ℂ) R',
          meromorphicOrderAt (fun w : ℂ ↦ w - a) z ≠ ⊤ := fun z hz ↦
        hlin.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn
          ⟨0, Metric.mem_ball_self hR'_pos, by
            simp only [zero_sub]; exact neg_ne_zero.mpr (hS_ne0 a ha)⟩ hz
      rw [MeromorphicOn.divisor_fun_mul hconst.meromorphicOn hlin.meromorphicOn
        hconst_nt hlin_nt,
        divisor_eq_zero_of_ne_zero_on hconst (fun _ _ ↦ hR_ne), zero_add]
    ext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R'
    · rw [hB_div]
      have hsum_apply :
          (∑ a ∈ S, (m a) • MeromorphicOn.divisor (bfac a) (Metric.ball (0 : ℂ) R')) z =
          ∑ a ∈ S, (m a : ℤ) * (if z = a then 1 else 0) := by
        rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, hbfac_div a ha,
          divisor_sub_const_ball z hz, nsmul_eq_mul]
      rw [hsum_apply]
      have hxi_z : MeromorphicOn.divisor xiShifted (Metric.ball (0 : ℂ) R') z = (m z : ℤ) :=
        MeromorphicOn.divisor_eq_analyticOrderNatAt
          (xiShifted_anal.mono (Set.subset_univ _)).meromorphicOn
          (xiShifted_anal z (Set.mem_univ z)) hz
      rw [hxi_z]
      by_cases hzS : z ∈ S
      · rw [Finset.sum_eq_single z]
        · simp
        · intro a _ haz; simp [Ne.symm haz]
        · intro h; exact absurd hzS h
      · have hz_ne0 : xiShifted z ≠ 0 := by
          intro h0
          have hz_lt : ‖z‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have hzZ1 : z ∈ Z1 := (hZ1 z).mpr ⟨by linarith, h0⟩
          have hleR : ‖z‖ ≤ R := by
            by_contra hgt; push Not at hgt
            linarith [hR'_no_extra z hzZ1 hgt]
          have hltR : ‖z‖ < R := lt_of_le_of_ne hleR (hno_sphere z h0)
          exact hzS ((hS_iff z).mpr ⟨h0, hltR⟩)
        have hmz : m z = 0 := by
          simp [m, analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz_ne0)]
        rw [hmz, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hza : z ≠ a := fun heq ↦ hzS (heq ▸ ha)
        simp [hza]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  -- Properties of `B` at `0`, on `sphere 0 R`, and evenness.
  have hB0_ne : B 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero (m a) ?_
    simp only [bfac, zero_sub, mul_zero, sub_zero]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
      (neg_ne_zero.mpr (hS_ne0 a ha))) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR_pos.ne'))
  have hB0_norm : ‖B 0‖ ≤ 1 := by
    rw [norm_prod]
    refine finset_prod_le_one_of_nonneg S _ (fun _ _ ↦ norm_nonneg _) fun a ha ↦ ?_
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    simp only [bfac, zero_sub, mul_zero, sub_zero, norm_div, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hlt : ‖a‖ < R := ((hS_iff a).mp ha).2
    rw [div_le_one (by positivity)]
    nlinarith
  have hB_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖B w‖ = 1 := by
    intro w hw
    have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [norm_prod]
    refine Finset.prod_eq_one fun a ha ↦ ?_
    rw [norm_pow]
    have h1 : ‖bfac a w‖ = 1 := by
      have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := ((hS_iff a).mp ha).2; rw [← h, hw_norm] at this; exact lt_irrefl _ this
      have hR2 : (R : ℂ) ^ 2 = w * conj w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]; push_cast; ring
      have hden_eq : (R : ℂ) ^ 2 - conj a * w = w * conj (w - a) := by
        rw [hR2, map_sub]; ring
      dsimp only [bfac]
      rw [hden_eq, norm_div, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, hw_norm, Complex.norm_conj]
      exact div_self (mul_ne_zero hR_pos.ne' (norm_ne_zero_iff.mpr hwa))
    rw [h1, one_pow]
  have hB_even : ∀ w : ℂ, B (-w) = B w := by
    have hsign : ∀ w : ℂ, B (-w) = (-1 : ℂ) ^ (∑ a ∈ S, m a) * B w := by
      intro w
      have h1 : B (-w) = ∏ a ∈ S, (-1 : ℂ) ^ m a * (bfac (-a) w) ^ m (-a) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        have hma : m (-a) = m a := analyticOrderNatAt_xiShifted_neg a
        rw [hma, ← mul_pow]
        congr 1
        simp only [bfac, map_neg]
        ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.prod_bij (fun a _ ↦ -a) (fun a ha ↦ (hS_sym a ha).1)
        (fun a₁ _ a₂ _ h ↦ neg_injective h)
        (fun b hb ↦ ⟨-b, (hS_sym b hb).1, neg_neg b⟩) (fun _ _ ↦ rfl)
    have heps : (-1 : ℂ) ^ (∑ a ∈ S, m a) = 1 := by
      have h0 := hsign 0
      rw [neg_zero] at h0
      exact mul_right_cancel₀ hB0_ne (by simpa using h0.symm)
    intro w
    rw [hsign w, heps, one_mul]
  -- Step 4: Factor `xiShifted = B * exp L` on `ball 0 R'`.
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) R') :=
    (convex_ball (0 : ℂ) R').isSimplyConnected ⟨0, Metric.mem_ball_self hR'_pos⟩
  obtain ⟨L, hL_diff, hfac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hsc Metric.isOpen_ball (xiShifted_anal.mono (Set.subset_univ _)) hB_anal
    ⟨0, Metric.mem_ball_self hR'_pos, xiShifted_zero_ne_zero⟩
    ⟨0, Metric.mem_ball_self hR'_pos, hB0_ne⟩ hdiv_eq
  -- `deriv L 0 = 0` from evenness of `xiShifted` and `B`.
  have hderivL0 : deriv L 0 = 0 := by
    have hB_cont : ContinuousAt B 0 :=
      (hB_anal 0 (Metric.mem_ball_self hR'_pos)).continuousAt
    have hev_ball : ∀ᶠ w in 𝓝 (0 : ℂ),
        w ∈ Metric.ball (0 : ℂ) R' ∧ -w ∈ Metric.ball (0 : ℂ) R' ∧ B w ≠ 0 := by
      have h1 : Metric.ball (0 : ℂ) R' ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hR'_pos
      have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), B w ≠ 0 := hB_cont.eventually_ne hB0_ne
      filter_upwards [h1, h2] with w hw hBw
      refine ⟨hw, ?_, hBw⟩
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hexp_ev :
        (fun w ↦ Complex.exp (L (-w))) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.exp (L w) := by
      filter_upwards [hev_ball] with w ⟨hw, hnw, hBw⟩
      have h1 : xiShifted w = B w * Complex.exp (L w) := hfac hw
      have h2 : xiShifted (-w) = B (-w) * Complex.exp (L (-w)) := hfac hnw
      rw [xiShifted_even, hB_even] at h2
      exact mul_left_cancel₀ hBw (h2.symm.trans h1)
    have hLd0 : DifferentiableAt ℂ L 0 :=
      hL_diff.differentiableAt (Metric.ball_mem_nhds 0 hR'_pos)
    have hd1 : HasDerivAt (fun w ↦ Complex.exp (L w)) (Complex.exp (L 0) * deriv L 0) 0 :=
      hLd0.hasDerivAt.cexp
    have hd2 : HasDerivAt (fun w ↦ Complex.exp (L (-w)))
        (Complex.exp (L 0) * (deriv L 0 * (-1))) 0 := by
      have hneg : HasDerivAt (fun w : ℂ ↦ -w) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
      have hLd0' : HasDerivAt L (deriv L 0) (-0) := by simpa using hLd0.hasDerivAt
      have hcomp : HasDerivAt (fun w ↦ L (-w)) (deriv L 0 * (-1)) 0 :=
        hLd0'.comp (0 : ℂ) hneg
      simpa using hcomp.cexp
    have hdeq : Complex.exp (L 0) * (deriv L 0 * (-1)) = Complex.exp (L 0) * deriv L 0 := by
      rw [← hd2.deriv, ← hd1.deriv, hexp_ev.deriv_eq]
    have hcancel := mul_left_cancel₀ (Complex.exp_ne_zero (L 0)) hdeq
    linear_combination -hcancel / 2
  -- Step 5: Bound `‖deriv L w‖` on `closedBall 0 (R / 4)` via Borel–Carathéodory + Cauchy.
  set g : ℂ → ℂ := fun w ↦ L w - L 0
  set M_R : ℝ := 2 * (R + 3) * Real.log (R + 3) + 15 - Real.log ‖xiShifted 0‖
  have hM_pos : 0 < M_R := by
    have h0le : ‖xiShifted 0‖ ≤ Real.exp (2 * (0 + 3) * Real.log (0 + 3) + 14) := by
      simpa using norm_xiShifted_le 0
    have hlog0 : Real.log ‖xiShifted 0‖ ≤ 2 * (0 + 3) * Real.log (0 + 3) + 14 := by
      rw [← Real.log_exp (2 * (0 + 3) * Real.log (0 + 3) + 14)]
      exact Real.log_le_log (norm_pos_iff.mpr xiShifted_zero_ne_zero) h0le
    have hlogR : Real.log (0 + 3) ≤ Real.log (R + 3) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog3_nn : 0 ≤ Real.log (0 + 3) := Real.log_nonneg (by norm_num)
    simp only [M_R]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R') :=
    hL_diff.sub (differentiableOn_const _)
  have hg_re_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) R, (g w).re ≤ M_R := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R' := by
      have : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      simpa [Metric.mem_ball, dist_zero_right, this] using hR'_gt
    have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hfw : ‖xiShifted w‖ = Real.exp (L w).re := by
      have hfw_eq : xiShifted w = B w * Complex.exp (L w) := hfac hw_ball
      rw [hfw_eq, norm_mul, hB_sphere w hw, one_mul, Complex.norm_exp]
    have hLw_re : (L w).re ≤ 2 * (R + 3) * Real.log (R + 3) + 14 := by
      rw [← Real.exp_le_exp, ← hfw, ← hw_norm]
      exact norm_xiShifted_le w
    have hL0_re : Real.log ‖xiShifted 0‖ ≤ (L 0).re := by
      have h0 : xiShifted 0 = B 0 * Complex.exp (L 0) := hfac (Metric.mem_ball_self hR'_pos)
      have hnorm0 : ‖xiShifted 0‖ ≤ Real.exp (L 0).re := by
        rw [h0, norm_mul, Complex.norm_exp]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hB0_norm
      have := Real.log_le_log (norm_pos_iff.mpr xiShifted_zero_ne_zero) hnorm0
      rwa [Real.log_exp] at this
    simp only [g, Complex.sub_re, M_R]
    linarith
  have hg_re_ball : ∀ w ∈ Metric.ball (0 : ℂ) R, (g w).re ≤ M_R := by
    intro w hw
    have hexp_dc : DiffContOnCl ℂ (fun z ↦ Complex.exp (g z)) (Metric.ball (0 : ℂ) R) := by
      have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) R' :=
        Metric.closedBall_subset_ball hR'_gt
      have hd :
          DifferentiableOn ℂ (fun z ↦ Complex.exp (g z)) (Metric.closedBall (0 : ℂ) R) :=
        (hg_diff.mono hsub).cexp
      refine ⟨hd.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (0 : ℂ) hR_pos.ne']
      exact hd.continuousOn
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball) hexp_dc (C := Real.exp M_R) (fun z hz ↦ by
        rw [frontier_ball (0 : ℂ) hR_pos.ne'] at hz
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (hg_re_sphere z hz))
      (subset_closure hw)
    rw [Complex.norm_exp] at hmax
    exact Real.exp_le_exp.mp hmax
  have hg_norm_half : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖g w‖ ≤ 2 * M_R := by
    intro w hw
    have hw_norm : ‖w‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖w‖ < R)
    have hbc := Complex.borelCaratheodory_zero hM_pos
      (hg_diff.mono (Metric.ball_subset_ball hR'_gt.le))
      (fun z hz ↦ hg_re_ball z hz) hR_pos hw_ball (by simp [g])
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hderiv2_bound : ∀ c ∈ Metric.closedBall (0 : ℂ) (R / 4),
      ‖deriv (deriv g) c‖ ≤ 64 * M_R / R ^ 2 := by
    intro c hc
    have hc_norm : ‖c‖ ≤ R / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
    have hsub : Metric.closedBall c (R / 4) ⊆ Metric.closedBall (0 : ℂ) (R / 2) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz' : ‖z - c‖ ≤ R / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
      linarith
    have hdc : DiffContOnCl ℂ g (Metric.ball c (R / 4)) := by
      have hd : DifferentiableOn ℂ g (Metric.closedBall c (R / 4)) :=
        hg_diff.mono (hsub.trans (Metric.closedBall_subset_ball (by linarith)))
      refine ⟨hd.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball c (by positivity)]
      exact hd.continuousOn
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (by positivity : 0 < R / 4) hdc (C := 2 * M_R)
      (fun z hz ↦ hg_norm_half z (hsub (Metric.sphere_subset_closedBall hz)))
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hcauchy
    refine hcauchy.trans ?_
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2]
    have hcalc : 2 * (2 * M_R) / (R / 4) ^ 2 = 64 * M_R / R ^ 2 := by field_simp; ring
    linarith
  have hderivL_bound :
      ∀ w : ℂ, ‖w‖ ≤ R / 4 → ‖deriv L w‖ ≤ 64 * M_R * ‖w‖ / R ^ 2 := by
    intro w hw
    have hdg_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 4), deriv g z = deriv L z := by
      intro z hz
      have hz' : z ∈ Metric.ball (0 : ℂ) R' :=
        Metric.closedBall_subset_ball (by linarith) hz
      exact (hL_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz')).hasDerivAt.sub_const
        (L 0) |>.deriv
    have hdg_diff :
        ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 4), DifferentiableAt ℂ (deriv g) z := by
      intro z hz
      have hz' : z ∈ Metric.ball (0 : ℂ) R' := Metric.closedBall_subset_ball (by linarith) hz
      have ha : AnalyticAt ℂ g z :=
        (hg_diff.analyticOnNhd Metric.isOpen_ball) z hz'
      exact ha.deriv.differentiableAt
    have hmvt := (convex_closedBall (0 : ℂ) (R / 4)).norm_image_sub_le_of_norm_deriv_le
      hdg_diff hderiv2_bound (Metric.mem_closedBall_self (by positivity))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    rw [hdg_eq w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw),
      hdg_eq 0 (Metric.mem_closedBall_self (by positivity)), hderivL0, sub_zero, sub_zero] at hmvt
    calc ‖deriv L w‖ ≤ 64 * M_R / R ^ 2 * ‖w‖ := hmvt
      _ = 64 * M_R * ‖w‖ / R ^ 2 := by ring
  -- Step 6: Jensen zero-count bound on `∑ a ∈ S, m a`.
  have hjensen : (∑ a ∈ S, (m a : ℝ)) ≤
      (2 * (2 * R + 3) * Real.log (2 * R + 3) + 14 - Real.log ‖xiShifted 0‖) / Real.log 2 := by
    set M2 : ℝ := Real.exp (2 * (2 * R + 3) * Real.log (2 * R + 3) + 14)
    have hM2_ge1 : 1 ≤ M2 := Real.one_le_exp (by
      have : 0 ≤ Real.log (2 * R + 3) := Real.log_nonneg (by linarith)
      nlinarith)
    have hJ := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := R) (R := 2 * R) (M := M2)
      (by rw [abs_of_pos hR_pos]; exact hR_pos)
      (by rw [abs_of_pos hR_pos, abs_of_pos (by linarith)]; linarith)
      hM2_ge1 (xiShifted_anal.mono (Set.subset_univ _)) xiShifted_zero_ne_zero
      (fun z hz ↦ by
        have hzn : ‖z‖ = 2 * R := by
          simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos (by linarith : 0 < 2 * R)] using hz
        simpa [M2, hzn] using norm_xiShifted_le z)
    rw [abs_of_pos hR_pos] at hJ
    have hlogM2 : Real.log (M2 / ‖xiShifted 0‖) =
        2 * (2 * R + 3) * Real.log (2 * R + 3) + 14 - Real.log ‖xiShifted 0‖ := by
      rw [Real.log_div (Real.exp_pos _).ne' (norm_pos_iff.mpr xiShifted_zero_ne_zero).ne',
        Real.log_exp]
    have hlog2 : Real.log (2 * R / R) = Real.log 2 := by
      rw [mul_div_cancel_right₀ 2 hR_pos.ne']
    rw [hlogM2, hlog2] at hJ
    refine le_trans ?_ hJ
    set D := MeromorphicOn.divisor xiShifted (Metric.closedBall (0 : ℂ) R)
    have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall 0 R)
    have hD_nn : ∀ u, (0 : ℤ) ≤ D u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg (xiShifted_anal.mono (Set.subset_univ _))
    have hS_le : (∑ a ∈ S, (m a : ℤ)) ≤ ∑ᶠ u, D u := by
      rw [finsum_eq_sum _ hD_fin]
      have hsub : S ⊆ hD_fin.toFinset := by
        intro a ha
        rw [hD_fin.mem_toFinset, Function.mem_support]
        have ha_cb : a ∈ Metric.closedBall (0 : ℂ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using ((hS_iff a).mp ha).2.le
        rw [MeromorphicOn.divisor_eq_analyticOrderNatAt
          (xiShifted_anal.mono (Set.subset_univ _)).meromorphicOn
          (xiShifted_anal a (Set.mem_univ a)) ha_cb]
        have h0 := ((hS_iff a).mp ha).1
        have hne_top := xiShifted_analyticOrderAt_ne_top a
        have hne0 : analyticOrderAt xiShifted a ≠ 0 :=
          analyticOrderAt_ne_zero.mpr ⟨xiShifted_anal a (Set.mem_univ a), h0⟩
        have hnat : analyticOrderNatAt xiShifted a ≠ 0 := fun hz ↦
          hne0 (by rw [← Nat.cast_analyticOrderNatAt hne_top, hz, Nat.cast_zero])
        exact_mod_cast hnat
      calc ∑ a ∈ S, (m a : ℤ)
          = ∑ a ∈ S, D a := Finset.sum_congr rfl fun a ha ↦ by
              have ha_cb : a ∈ Metric.closedBall (0 : ℂ) R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using ((hS_iff a).mp ha).2.le
              exact (MeromorphicOn.divisor_eq_analyticOrderNatAt
                (xiShifted_anal.mono (Set.subset_univ _)).meromorphicOn
                (xiShifted_anal a (Set.mem_univ a)) ha_cb).symm
        _ ≤ ∑ a ∈ hD_fin.toFinset, D a := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun u _ _ ↦ hD_nn u)
    exact_mod_cast hS_le
  -- Step 7: Assemble the final `logDeriv` bound on `‖w‖ ≤ R / 4`.
  have hxi0_eq : xiShifted 0 = TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ) := by
    simp [xiShifted]
  refine ⟨R, S, hR_gt, hR_lt, hS_iff, hno_sphere, hS_sym,
    fun a ↦ ⟨analyticOrderNatAt_xiShifted_neg a, analyticOrderNatAt_xiShifted_neg_conj a⟩,
    by rw [← hxi0_eq]; exact hjensen, ?_⟩
  intro w hw_le hw_ne
  have hw_ball : w ∈ Metric.ball (0 : ℂ) R' := by
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖w‖ < R')
  have hB_ne : B w ≠ 0 := by
    intro h0
    have hfw : xiShifted w = B w * Complex.exp (L w) := hfac hw_ball
    rw [h0, zero_mul] at hfw
    exact hw_ne hfw
  have hxi_ld : logDeriv TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + w) =
      logDeriv xiShifted w := by
    rw [logDeriv_apply, logDeriv_apply]
    have hd : HasDerivAt xiShifted
        (deriv TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + w)) w := by
      have h1 := (TauCeti.LFunctions.differentiable_zetaEntireCompletion
        ((1 / 2 : ℂ) + w)).hasDerivAt
      have h2 := h1.comp w ((hasDerivAt_id w).const_add (1 / 2 : ℂ))
      rw [mul_one] at h2
      exact h2
    rw [hd.deriv]; rfl
  have hld_fac : logDeriv xiShifted w = logDeriv B w + deriv L w := by
    have hev : xiShifted =ᶠ[𝓝 w] fun z ↦ B z * Complex.exp (L z) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) fun z hz ↦ hfac hz
    have hLd : DifferentiableAt ℂ L w :=
      hL_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)
    have hBd : DifferentiableAt ℂ B w := (hB_anal w hw_ball).differentiableAt
    rw [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds, ← logDeriv_apply,
      logDeriv_fun_mul w hB_ne (Complex.exp_ne_zero (L w)) hBd hLd.cexp]
    congr 1
    rw [logDeriv_apply, hLd.hasDerivAt.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hld_B : logDeriv B w =
      (∑ a ∈ S, (m a : ℂ) / (w - a)) +
      (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) := by
    have hprod_ne : ∀ a ∈ S, (bfac a w) ^ m a ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hB_ne
    have hbfac_ne : ∀ a ∈ S, bfac a w ≠ 0 := by
      intro a ha h0
      have hwa : w - a ≠ 0 := by
        intro h; have heq : w = a := sub_eq_zero.mp h
        exact hw_ne (heq ▸ ((hS_iff a).mp ha).1)
      exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') hwa)
        (hden_ne a ha w hw_ball) h0
    rw [show B = fun z ↦ ∏ a ∈ S, (bfac a z) ^ m a from rfl,
      logDeriv_fun_prod (s := S) (f := fun a z ↦ (bfac a z) ^ m a)
        (fun a ha ↦ hprod_ne a ha)
        (fun a ha ↦ ((hbfac_anal a ha w hw_ball).differentiableAt).pow (m a)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [logDeriv_pow_eq (hbfac_anal a ha w hw_ball).differentiableAt (hbfac_ne a ha) (m a)]
    have hwa : w - a ≠ 0 := by
      intro h; exact hw_ne ((sub_eq_zero.mp h) ▸ ((hS_iff a).mp ha).1)
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hnum_d : DifferentiableAt ℂ (fun z : ℂ ↦ (R : ℂ) * (z - a)) w :=
      (differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))
    have hden_d : DifferentiableAt ℂ (fun z : ℂ ↦ (R : ℂ) ^ 2 - conj a * z) w :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
    have hbf : logDeriv (bfac a) w =
        1 / (w - a) + conj a / ((R : ℂ) ^ 2 - conj a * w) := by
      rw [show bfac a = fun z ↦ ((R : ℂ) * (z - a)) / ((R : ℂ) ^ 2 - conj a * z) from rfl,
        logDeriv_fun_div (f := fun z : ℂ ↦ (R : ℂ) * (z - a))
          (g := fun z : ℂ ↦ (R : ℂ) ^ 2 - conj a * z)
          w (mul_ne_zero hR_ne hwa) (hden_ne a ha w hw_ball) hnum_d hden_d]
      have hd1 : HasDerivAt (fun z : ℂ ↦ (R : ℂ) * (z - a)) (R : ℂ) w := by
        simpa using ((hasDerivAt_id w).sub_const a).const_mul (R : ℂ)
      have hd2 : HasDerivAt (fun z : ℂ ↦ (R : ℂ) ^ 2 - conj a * z) (-conj a) w := by
        simpa using ((hasDerivAt_id w).const_mul (conj a)).const_sub ((R : ℂ) ^ 2)
      rw [logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
      field_simp [hR_ne, hwa, hden_ne a ha w hw_ball]
      ring
    rw [hbf]; ring
  -- Pair `a` with `-a` in the Blaschke remainder sum.
  have hrem_pair :
      (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) =
      ∑ a ∈ S, (m a : ℂ) * ((conj a) ^ 2 * w / ((R : ℂ) ^ 4 - (conj a * w) ^ 2)) := by
    have hswap :
        (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) =
        ∑ a ∈ S, (m a : ℂ) * (-conj a) / ((R : ℂ) ^ 2 + conj a * w) := by
      refine Finset.sum_bij (fun a _ ↦ -a) (fun a ha ↦ (hS_sym a ha).1)
        (fun a₁ _ a₂ _ h ↦ neg_injective h)
        (fun b hb ↦ ⟨-b, (hS_sym b hb).1, neg_neg b⟩) (fun a _ ↦ ?_)
      dsimp only [m]
      rw [analyticOrderNatAt_xiShifted_neg, map_neg]
      ring
    have htwo :
        (2 : ℂ) * (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) =
        (2 : ℂ) * ∑ a ∈ S,
          (m a : ℂ) * ((conj a) ^ 2 * w / ((R : ℂ) ^ 4 - (conj a * w) ^ 2)) := by
      calc (2 : ℂ) * (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w))
          = (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) +
            (∑ a ∈ S, (m a : ℂ) * (-conj a) / ((R : ℂ) ^ 2 + conj a * w)) := by
              rw [← hswap]; ring
        _ = ∑ a ∈ S, ((m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w) +
              (m a : ℂ) * (-conj a) / ((R : ℂ) ^ 2 + conj a * w)) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ a ∈ S, (2 : ℂ) * ((m a : ℂ) * ((conj a) ^ 2 * w /
              ((R : ℂ) ^ 4 - (conj a * w) ^ 2))) := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have hd1 : (R : ℂ) ^ 2 - conj a * w ≠ 0 := hden_ne a ha w hw_ball
              have hd2 : (R : ℂ) ^ 2 + conj a * w ≠ 0 := by
                have h := hden_ne (-a) (hS_sym a ha).1 w hw_ball
                simpa [map_neg] using h
              have hfac4 : (R : ℂ) ^ 4 - (conj a * w) ^ 2 =
                  ((R : ℂ) ^ 2 - conj a * w) * ((R : ℂ) ^ 2 + conj a * w) := by ring
              rw [hfac4]
              field_simp [hd1, hd2]
              ring
        _ = (2 : ℂ) * ∑ a ∈ S, (m a : ℂ) * ((conj a) ^ 2 * w /
              ((R : ℂ) ^ 4 - (conj a * w) ^ 2)) := by
              rw [Finset.mul_sum]
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) htwo
  have hrem_norm :
      ‖∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)‖ ≤
        (2 * ‖w‖ / R ^ 2) * ∑ a ∈ S, (m a : ℝ) := by
    rw [hrem_pair, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha_lt : ‖a‖ < R := ((hS_iff a).mp ha).2
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_pow, Complex.norm_conj]
    have hden_lb : R ^ 4 / 2 ≤ ‖(R : ℂ) ^ 4 - (conj a * w) ^ 2‖ := by
      have h1 :
          ‖(R : ℂ) ^ 4‖ - ‖(conj a * w) ^ 2‖ ≤ ‖(R : ℂ) ^ 4 - (conj a * w) ^ 2‖ :=
        norm_sub_norm_le _ _
      have hR4 : ‖(R : ℂ) ^ 4‖ = R ^ 4 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      have haw : ‖(conj a * w) ^ 2‖ ≤ R ^ 4 / 16 := by
        rw [norm_pow, norm_mul, Complex.norm_conj]
        have hprod : ‖a‖ * ‖w‖ ≤ R ^ 2 / 4 := by
          calc ‖a‖ * ‖w‖ ≤ R * (R / 4) :=
                mul_le_mul ha_lt.le hw_le (norm_nonneg _) hR_pos.le
            _ = R ^ 2 / 4 := by ring
        nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg w)]
      have hR4_pos : 0 < R ^ 4 := by positivity
      rw [hR4] at h1
      linarith
    have hterm :
        ‖a‖ ^ 2 * ‖w‖ / ‖(R : ℂ) ^ 4 - (conj a * w) ^ 2‖ ≤ 2 * ‖w‖ / R ^ 2 := by
      calc ‖a‖ ^ 2 * ‖w‖ / ‖(R : ℂ) ^ 4 - (conj a * w) ^ 2‖
          ≤ R ^ 2 * ‖w‖ / (R ^ 4 / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a]) (norm_nonneg w))
              (by positivity) hden_lb
        _ = 2 * ‖w‖ / R ^ 2 := by field_simp [hR_pos.ne']
    have hmnn : (0 : ℝ) ≤ (m a : ℝ) := Nat.cast_nonneg _
    calc (m a : ℝ) * (‖a‖ ^ 2 * ‖w‖ / ‖(R : ℂ) ^ 4 - (conj a * w) ^ 2‖)
        ≤ (m a : ℝ) * (2 * ‖w‖ / R ^ 2) := mul_le_mul_of_nonneg_left hterm hmnn
      _ = 2 * ‖w‖ / R ^ 2 * (m a : ℝ) := by ring
  -- Combine `hrem_norm`, `hjensen`, and `hderivL_bound`.
  rw [hxi_ld, hld_fac, hld_B]
  change ‖((∑ a ∈ S, (m a : ℂ) / (w - a)) +
      (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) + deriv L w) -
      (∑ a ∈ S, (m a : ℂ) / (w - a))‖ ≤
    68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 -
      Real.log ‖TauCeti.LFunctions.zetaEntireCompletion (1 / 2 : ℂ)‖) * ‖w‖ / R ^ 2
  have hsub_eq :
      ((∑ a ∈ S, (m a : ℂ) / (w - a)) +
        (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) + deriv L w) -
      (∑ a ∈ S, (m a : ℂ) / (w - a)) =
      (∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) + deriv L w := by ring
  rw [hsub_eq, ← hxi0_eq]
  set M_big : ℝ := 2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖xiShifted 0‖
  have hMR_le : M_R ≤ M_big := by
    simp only [M_R, M_big]
    have hlog_le : Real.log (R + 3) ≤ Real.log (2 * R + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (R + 3) := Real.log_nonneg (by linarith)
    nlinarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hMbig_pos : 0 < M_big := lt_of_lt_of_le hM_pos hMR_le
  have hsum_le : (∑ a ∈ S, (m a : ℝ)) ≤ 2 * M_big := by
    refine hjensen.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hnum_le :
        2 * (2 * R + 3) * Real.log (2 * R + 3) + 14 - Real.log ‖xiShifted 0‖ ≤ M_big := by
      simp only [M_big]; linarith
    nlinarith
  calc ‖(∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)) + deriv L w‖
      ≤ ‖∑ a ∈ S, (m a : ℂ) * conj a / ((R : ℂ) ^ 2 - conj a * w)‖ +
          ‖deriv L w‖ :=
        norm_add_le _ _
    _ ≤ (2 * ‖w‖ / R ^ 2) * (∑ a ∈ S, (m a : ℝ)) + 64 * M_R * ‖w‖ / R ^ 2 :=
        add_le_add hrem_norm (hderivL_bound w hw_le)
    _ ≤ (2 * ‖w‖ / R ^ 2) * (2 * M_big) + 64 * M_big * ‖w‖ / R ^ 2 := by
        gcongr
    _ = 68 * M_big * ‖w‖ / R ^ 2 := by ring

end

end ExplicitPrimeAbundancy
