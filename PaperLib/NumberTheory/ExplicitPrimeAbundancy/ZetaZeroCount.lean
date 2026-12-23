module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBlaschke
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Zero-Counting Function and Riemann–Siegel Theta Function

This module defines the Riemann–Siegel theta function `riemannSiegelTheta` and the zero-counting
function `zetaZeroCount` (counting zeros of `zetaEntireCompletion` with `0 < Im ρ ≤ T` with
multiplicity), and proves:

1. Exact L-path argument principle identity `pi_mul_zetaZeroCount_eq` relating `π * N(T)` to
   `θ(T) + π + arg ζ(2 + iT) - ∫_{1/2}^2 Im(ζ'/ζ(x + iT)) dx`.
2. Exact zero count `abs_zetaZeroCount_sub_lt_half_of_re_pos`: whenever `Re ζ(σ + iT) > 0` for
   all `σ ∈ [1/2, 2]`, `|N(T) - (θ(T) / π + 1)| < 1 / 2`.
3. Explicit Stirling bound `abs_riemannSiegelTheta_sub_le` for `θ(T)` (`T ≥ 1`).
4. Finite-height RH bridge `riemannHypothesis_of_zetaZeroCount_le_card`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace ExplicitPrimeAbundancy

public section

/-- The Riemann–Siegel theta function
`θ(T) = Im(logGamma(1/4 + i T / 2)) - (T / 2) log π`. -/
noncomputable def riemannSiegelTheta (T : ℝ) : ℝ :=
  (TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im - (T / 2) * Real.log π

/-- Defining formula for `riemannSiegelTheta`. -/
theorem riemannSiegelTheta_eq (T : ℝ) :
    riemannSiegelTheta T =
      (TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im -
        (T / 2) * Real.log π := by
  rw [riemannSiegelTheta]

/-- Number of nontrivial zeros of the Riemann zeta function with `0 < Im ρ ≤ T`,
counted with multiplicity via `zetaEntireCompletion`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0

/-- Defining formula for `zetaZeroCount`. -/
theorem zetaZeroCount_eq (T : ℝ) :
    zetaZeroCount T =
      ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
        analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0 := by
  rw [zetaZeroCount]

@[simp]
theorem riemannSiegelTheta_zero : riemannSiegelTheta 0 = 0 := by
  simp only [riemannSiegelTheta, zero_div, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
  have hq : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [hq, TauCeti.logGamma_ofReal (by norm_num : (0 : ℝ) < 1 / 4), Complex.ofReal_im]

/-- The Riemann–Siegel theta function is continuous on `ℝ`. -/
theorem continuous_riemannSiegelTheta : Continuous riemannSiegelTheta := by
  have hmap : Continuous (fun T : ℝ ↦ (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
  have hslit : ∀ T : ℝ, ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I) ∈ slitPlane := fun T ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  have hlg : Continuous (fun T : ℝ ↦
      TauCeti.logGamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)) :=
    TauCeti.differentiableOn_logGamma.continuousOn.comp_continuous hmap hslit
  exact (Complex.continuous_im.comp hlg).sub
    ((continuous_id.div_const 2).mul continuous_const)

/-! ### 1. Basic properties of zeros of `zetaEntireCompletion` -/

private theorem zetaEntireCompletion_anal :
    AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
  TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd isOpen_univ

private theorem zetaEntireCompletion_analyticOrderAt_ne_top (s : ℂ) :
    analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion s ≠ ⊤ := by
  intro htop
  have hev := analyticOrderAt_eq_top.mp htop
  have heq : EqOn TauCeti.LFunctions.zetaEntireCompletion 0 Set.univ :=
    zetaEntireCompletion_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hev
  exact zetaEntireCompletion_half_ne_zero (heq (Set.mem_univ (1 / 2 : ℂ)))

private theorem analyticOrderNatAt_zetaEntireCompletion_pos {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) :
    1 ≤ analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
  have hne_top := zetaEntireCompletion_analyticOrderAt_ne_top ρ
  have hne_zero : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 := by
    rw [ne_eq, (zetaEntireCompletion_anal ρ (Set.mem_univ ρ)).analyticOrderAt_eq_zero]
    exact not_not.mpr hρ
  have hnat_ne : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 := by
    intro h0
    have hcoe : (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℕ∞) =
        analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ :=
      ENat.natCast_toNat hne_top
    rw [h0, Nat.cast_zero] at hcoe
    exact hne_zero hcoe.symm
  exact Nat.one_le_iff_ne_zero.mpr hnat_ne

private theorem analyticOrderNatAt_zetaEntireCompletion_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  rw [analyticOrderNatAt,
    (zetaEntireCompletion_anal ρ (Set.mem_univ ρ)).analyticOrderAt_eq_zero.mpr hρ,
    ENat.toNat_zero]

private theorem zetaEntireCompletion_ne_zero_of_im_eq_zero {s : ℂ} (hs : s.im = 0) :
    TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
  intro h0
  obtain ⟨hre0, hre1, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero h0
  have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [hs])
  have hlt := TauCeti.riemannZeta_lt_zero hre0 hre1
  rw [← hsr, hζ0] at hlt
  exact lt_irrefl _ hlt

/-- The set of zeros of `zetaEntireCompletion` with `|Im ρ| ≤ T` is finite. -/
theorem finite_zeros_zetaEntireCompletion_strip (T : ℝ) :
    {ρ : ℂ | TauCeti.LFunctions.zetaEntireCompletion ρ = 0 ∧ |ρ.im| ≤ T}.Finite := by
  obtain ⟨R, S, hRgt, _, hS_iff, _⟩ :=
    exists_finite_blaschke_logDeriv_zetaEntireCompletion (max 4 (|T| + 2)) (le_max_left _ _)
  refine (S.image (fun a : ℂ ↦ (1 / 2 : ℂ) + a)).finite_toSet.subset ?_
  intro ρ ⟨hρ0, hρim⟩
  obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ0
  have hmem : ρ - (1 / 2 : ℂ) ∈ S := by
    refine (hS_iff _).mpr ⟨by simpa using hρ0, ?_⟩
    have hre : |(ρ - (1 / 2 : ℂ)).re| ≤ 1 / 2 := by
      rw [show (ρ - (1 / 2 : ℂ)).re = ρ.re - 1 / 2 by simp, abs_le]
      constructor <;> linarith
    have him : |(ρ - (1 / 2 : ℂ)).im| ≤ |T| := by
      rw [show (ρ - (1 / 2 : ℂ)).im = ρ.im by simp]
      exact hρim.trans (le_abs_self T)
    calc ‖ρ - (1 / 2 : ℂ)‖ ≤ |(ρ - (1 / 2 : ℂ)).re| + |(ρ - (1 / 2 : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + |T| := add_le_add hre him
      _ < R := lt_of_lt_of_le (by linarith [le_max_right (4 : ℝ) (|T| + 2)]) hRgt.le
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨ρ - (1 / 2 : ℂ), hmem, by ring⟩

private theorem finite_support_zetaZeroCount (T : ℝ) :
    (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0).Finite := by
  refine (finite_zeros_zetaEntireCompletion_strip T).subset ?_
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  split_ifs at hρ with hcond
  · refine ⟨?_, ?_⟩
    · by_contra hne
      exact hρ (analyticOrderNatAt_zetaEntireCompletion_eq_zero hne)
    · rw [abs_of_pos hcond.1]; exact hcond.2
  · exact (hρ rfl).elim

/-- The zero-counting function `zetaZeroCount` is monotone nondecreasing. -/
theorem zetaZeroCount_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    zetaZeroCount T₁ ≤ zetaZeroCount T₂ := by
  have hfin1 := finite_support_zetaZeroCount T₁
  have hfin2 := finite_support_zetaZeroCount T₂
  set U : Finset ℂ := hfin1.toFinset ∪ hfin2.toFinset
  unfold zetaZeroCount
  rw [finsum_eq_sum_of_support_subset _
      (show _ ⊆ (U : Set ℂ) by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hx))),
    finsum_eq_sum_of_support_subset _
      (show _ ⊆ (U : Set ℂ) by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hx)))]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 ⟨h1.1, h1.2.trans h⟩).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- `zetaZeroCount` is constant across intervals `(T₁, T₂]` containing no zeros of
`zetaEntireCompletion`. -/
theorem zetaZeroCount_eq_of_no_zeros {T₁ T₂ : ℝ} (h : T₁ ≤ T₂)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
      ¬(T₁ < ρ.im ∧ ρ.im ≤ T₂)) :
    zetaZeroCount T₁ = zetaZeroCount T₂ := by
  unfold zetaZeroCount
  congr 1
  ext ρ
  by_cases h1 : 0 < ρ.im ∧ ρ.im ≤ T₁
  · have h2 : 0 < ρ.im ∧ ρ.im ≤ T₂ := ⟨h1.1, h1.2.trans h⟩
    simp [h1, h2]
  · by_cases h2 : 0 < ρ.im ∧ ρ.im ≤ T₂
    · have hgt : T₁ < ρ.im := by
        by_contra hle
        exact h1 ⟨h2.1, not_lt.mp hle⟩
      have hne : TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0 :=
        fun h0 ↦ hno ρ h0 ⟨hgt, h2.2⟩
      simp [h2, analyticOrderNatAt_zetaEntireCompletion_eq_zero hne]
    · simp [h1, h2]

/-! ### 2. Symmetries, continuity helpers, and L-path argument principle -/

private theorem analyticOrderNatAt_zetaEntireCompletion_conj (s : ℂ) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion s := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfa : AnalyticAt ℂ ξ s := zetaEntireCompletion_anal s (Set.mem_univ s)
  have hfca : AnalyticAt ℂ ξ (conj s) :=
    zetaEntireCompletion_anal (conj s) (Set.mem_univ (conj s))
  obtain ⟨g, hg, hg0, hfg⟩ :=
    hfa.analyticOrderAt_ne_top.mp (zetaEntireCompletion_analyticOrderAt_ne_top s)
  obtain ⟨r, hr, hgr⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hhd : DifferentiableOn ℂ (fun z ↦ conj (g (conj z))) (Metric.ball (conj s) r) := by
    intro z hz
    have hcz : conj z ∈ Metric.ball s r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hnorm : ‖conj z - s‖ = ‖z - conj s‖ := by
        rw [← Complex.norm_conj (z - conj s), map_sub, Complex.conj_conj]
      rwa [hnorm]
    have hd : DifferentiableAt ℂ (fun w ↦ conj (g (conj w))) (conj (conj z)) :=
      (hgr hcz).differentiableAt.conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableWithinAt
  have hha : AnalyticAt ℂ (fun z ↦ conj (g (conj z))) (conj s) :=
    hhd.analyticOnNhd Metric.isOpen_ball (conj s) (Metric.mem_ball_self hr)
  rw [hfca.analyticOrderNatAt_eq_iff (zetaEntireCompletion_analyticOrderAt_ne_top (conj s))]
  refine ⟨fun z ↦ conj (g (conj z)), hha, ?_, ?_⟩
  · dsimp only
    rw [Complex.conj_conj]
    intro h0; exact hg0 (by simpa using congrArg conj h0)
  · have hmap : Tendsto (fun z : ℂ ↦ conj z) (𝓝 (conj s)) (𝓝 s) := by
      have h1 := (Complex.continuous_conj.continuousAt (x := conj s)).tendsto
      rwa [Complex.conj_conj] at h1
    filter_upwards [hmap.eventually hfg] with z hz
    have h1 : ξ z = conj (ξ (conj z)) := by
      simp only [ξ, zetaEntireCompletion_conj, Complex.conj_conj]
    rw [h1, hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

private theorem logDeriv_zetaEntireCompletion_one_sub (s : ℂ) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) =
      -logDeriv TauCeti.LFunctions.zetaEntireCompletion s := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfun : (fun z : ℂ ↦ ξ (1 - z)) = ξ :=
    funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
  have hd : HasDerivAt (fun z : ℂ ↦ ξ (1 - z)) (deriv ξ (1 - s) * (-1)) s := by
    have h1 := (TauCeti.LFunctions.differentiable_zetaEntireCompletion (1 - s)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z) (-1) s :=
      (hasDerivAt_id' s).const_sub (1 : ℂ)
    exact h1.comp s h2
  have hder : deriv ξ (1 - s) = -deriv ξ s := by
    have h3 : deriv (fun z : ℂ ↦ ξ (1 - z)) s = deriv ξ (1 - s) * (-1) := hd.deriv
    rw [hfun] at h3
    rw [h3]; ring
  simp only [logDeriv_apply, hder, ξ, TauCeti.LFunctions.zetaEntireCompletion_one_sub]
  ring

private theorem logDeriv_zetaEntireCompletion_conj (s : ℂ) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      conj (logDeriv TauCeti.LFunctions.zetaEntireCompletion s) := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfun : (conj ∘ ξ ∘ conj) = ξ := by
    ext z; simp only [Function.comp_apply, ξ, zetaEntireCompletion_conj, Complex.conj_conj]
  have hder : deriv ξ (conj s) = conj (deriv ξ s) := by
    have h1 := congrFun (deriv_conj_conj (f := ξ)) (conj s)
    rw [hfun] at h1
    simpa [Function.comp_apply, Complex.conj_conj] using h1
  simp only [logDeriv_apply, hder, ξ, zetaEntireCompletion_conj, map_div₀]

private theorem hasDerivAt_im_vertical {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * I)).im) f'.re y := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) y := Complex.ofRealCLM.hasDerivAt
    convert (h1.mul_const I).const_add (x : ℂ) using 1
    simp
  have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hf.scomp y hpath)
  have hfun : (⇑Complex.imCLM ∘ f ∘ fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) =
      fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * I)).im := by
    ext t; simp [Complex.imCLM_apply]
  have hval : Complex.imCLM (I • f') = f'.re := by simp [Complex.imCLM_apply]
  rwa [hfun, hval] at hcomp

private theorem hasDerivAt_im_horizontal {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * I)).im) f'.im x := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.scomp x hpath)
  have hfun : (⇑Complex.imCLM ∘ f ∘ fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) =
      fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * I)).im := by
    ext t; simp [Complex.imCLM_apply]
  have hval : Complex.imCLM ((1 : ℂ) • f') = f'.im := by simp [Complex.imCLM_apply]
  rwa [hfun, hval] at hcomp

private theorem continuousAt_digamma_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt Complex.digamma z := by
  have hlg_an : AnalyticAt ℂ TauCeti.logGamma z := TauCeti.analyticOnNhd_logGamma z hz
  have heq : ∀ᶠ w in 𝓝 z, Complex.digamma w = deriv TauCeti.logGamma w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact (TauCeti.deriv_logGamma hw).symm
  exact hlg_an.deriv.continuousAt.congr (heq.mono fun _ h ↦ h.symm)

/-- Continuity of `x ↦ Im(ζ'/ζ(x + iT))` on a real interval avoiding zeros of `ζ`. -/
theorem continuousOn_logDeriv_zeta_horiz {T a b : ℝ} (hT : 0 < T)
    (hne : ∀ x ∈ Icc a b, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0) :
    ContinuousOn
      (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) (Icc a b) := by
  intro x hx
  have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hanal : AnalyticAt ℂ riemannZeta ((x : ℂ) + (T : ℂ) * I) :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
  have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hld : ContinuousAt (logDeriv riemannZeta) ((x : ℂ) + (T : ℂ) * I) :=
    hanal.deriv.continuousAt.div hanal.continuousAt (hne x hx)
  exact (Complex.continuous_im.continuousAt.comp
    (hld.comp (f := fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) hline.continuousAt)).continuousWithinAt

private theorem continuousOn_logDeriv_zeta_vert (T : ℝ) :
    ContinuousOn
      (fun y : ℝ ↦ (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re) (Icc 0 T) := by
  intro y _
  have hre := third_le_re_riemannZeta_of_two_le_re (s := (2 : ℂ) + (y : ℂ) * I) (by simp)
  have hζne : riemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre; linarith
  have hne1 : (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hanal : AnalyticAt ℂ riemannZeta ((2 : ℂ) + (y : ℂ) * I) :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
  have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hld : ContinuousAt (logDeriv riemannZeta) ((2 : ℂ) + (y : ℂ) * I) :=
    hanal.deriv.continuousAt.div hanal.continuousAt hζne
  exact (Complex.continuous_re.continuousAt.comp
    (hld.comp (f := fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) hline.continuousAt)).continuousWithinAt

private noncomputable def xiPrefactorLog (s : ℂ) : ℂ :=
  Complex.log s + Complex.log (s - 1) + TauCeti.logGamma (s / 2) -
    (s / 2) * ((Real.log π : ℝ) : ℂ)

private noncomputable def xiPrefactorDeriv (s : ℂ) : ℂ :=
  1 / s + 1 / (s - 1) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
    ((Real.log π / 2 : ℝ) : ℂ)

private theorem hasDerivAt_xiPrefactorLog {s : ℂ}
    (hs : s ∈ slitPlane) (hs1 : s - 1 ∈ slitPlane) (hs2 : s / 2 ∈ slitPlane) :
    HasDerivAt xiPrefactorLog (xiPrefactorDeriv s) s := by
  have h1 : HasDerivAt Complex.log s⁻¹ s := Complex.hasDerivAt_log hs
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.log (z - 1)) (s - 1)⁻¹ s := by
    have h2' := ((hasDerivAt_id' s).sub_const (1 : ℂ)).clog hs1
    rwa [one_div] at h2'
  have h3 : HasDerivAt (fun z : ℂ ↦ TauCeti.logGamma (z / 2))
      (Complex.digamma (s / 2) * (1 / 2 : ℂ)) s := by
    have hlg : HasDerivAt TauCeti.logGamma (Complex.digamma (s / 2)) (s / 2) := by
      rw [← TauCeti.deriv_logGamma hs2]
      exact (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hs2)).hasDerivAt
    have hdiv : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id' s).div_const (2 : ℂ)
    exact hlg.comp s hdiv
  have h4 : HasDerivAt (fun z : ℂ ↦ (z / 2) * ((Real.log π : ℝ) : ℂ))
      (((Real.log π / 2 : ℝ) : ℂ)) s := by
    have hdiv : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id' s).div_const (2 : ℂ)
    convert hdiv.mul_const ((Real.log π : ℝ) : ℂ) using 1
    push_cast; ring
  unfold xiPrefactorLog xiPrefactorDeriv
  convert ((h1.add h2).add h3).sub h4 using 1
  simp only [one_div]; ring

private theorem logDeriv_zetaEntireCompletion_eq_add_logDeriv_zeta {s : ℂ}
    (hs : s ∈ slitPlane) (hs1 : s - 1 ∈ slitPlane) (hs2 : s / 2 ∈ slitPlane)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      xiPrefactorDeriv s + logDeriv riemannZeta s := by
  have hs1' : s ≠ 1 := sub_ne_zero.mp (Complex.slitPlane_ne_zero hs1)
  have hF_exp : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ Complex.exp (xiPrefactorLog z) * riemannZeta z := by
    have hU : IsOpen {z : ℂ | z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z / 2 ∈ slitPlane} := by
      have h1 : IsOpen {z : ℂ | z - 1 ∈ slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
      have h2 : IsOpen {z : ℂ | z / 2 ∈ slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_id.div_const 2)
      exact Complex.isOpen_slitPlane.inter (h1.inter h2)
    filter_upwards [hU.mem_nhds ⟨hs, hs1, hs2⟩] with z ⟨hz, hz1, hz2⟩
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hz1' : z ≠ 1 := sub_ne_zero.mp (Complex.slitPlane_ne_zero hz1)
    have hGz : Gammaℝ z ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
        exact Complex.exp_ne_zero _
      · rw [← TauCeti.exp_logGamma hz2]; exact Complex.exp_ne_zero _
    have hexp : Complex.exp (xiPrefactorLog z) = z * (z - 1) * Gammaℝ z := by
      simp only [xiPrefactorLog, Gammaℝ_def]
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add,
        Complex.exp_log hz0, Complex.exp_log (Complex.slitPlane_ne_zero hz1),
        TauCeti.exp_logGamma hz2,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        Complex.ofReal_log Real.pi_pos.le, div_eq_mul_inv, ← Complex.exp_neg]
      have harg : -(z / 2 * Complex.log (π : ℂ)) = Complex.log (π : ℂ) * (-z / 2) := by ring
      rw [harg]
      ring
    rw [hexp, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1',
      riemannZeta_def_of_ne_zero hz0]
    field_simp [hGz]
  have hd_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (xiPrefactorLog z))
      (Complex.exp (xiPrefactorLog s) * xiPrefactorDeriv s) s :=
    (hasDerivAt_xiPrefactorLog hs hs1 hs2).cexp
  have hld_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      logDeriv (fun z : ℂ ↦ Complex.exp (xiPrefactorLog z) * riemannZeta z) s := by
    simp only [logDeriv_apply, hF_exp.self_of_nhds, hF_exp.deriv_eq]
  rw [hld_eq, logDeriv_fun_mul (f := fun z : ℂ ↦ Complex.exp (xiPrefactorLog z))
    (g := riemannZeta) s (Complex.exp_ne_zero _) hζ
    hd_exp.differentiableAt (differentiableAt_riemannZeta hs1')]
  simp only [logDeriv_apply, hd_exp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

private theorem pi_mul_zetaZeroCount_eq_L_xi {T : ℝ} (hT : 0 < T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T) :
    π * (zetaZeroCount T : ℝ) =
      (∫ y : ℝ in (0 : ℝ)..T,
        (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((2 : ℂ) + (y : ℂ) * I)).re) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2,
        (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((x : ℂ) + (T : ℂ) * I)).im) := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  set z₀ : ℂ := (-1 : ℂ) - (T : ℂ) * I
  set w₀ : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = -1 := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = 2 := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have hfr_ne : ∀ s ∈ frontier (Rectangle z₀ w₀), ξ s ≠ 0 := by
    intro s hs h0
    obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero h0
    rw [Complex.frontier_rectangle] at hs
    rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
    · simp only [mem_preimage, hz₀_im, hw₀_im, mem_insert_iff, mem_singleton_iff] at him
      rcases him with him | him
      · have hc0 : ξ (conj s) = 0 := by simp only [ξ, zetaEntireCompletion_conj, h0, map_zero]
        exact hno (conj s) hc0 (by simp [him])
      · exact hno s h0 him
    · simp only [mem_preimage, hz₀_re, hw₀_re, mem_insert_iff, mem_singleton_iff] at hre
      rcases hre with hre | hre <;> linarith
  set U : Set ℂ := Metric.ball (0 : ℂ) (T + 4)
  have hRU : Rectangle z₀ w₀ ⊆ U := by
    intro s hs
    simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
      uIcc_of_le (by linarith : (-1 : ℝ) ≤ 2),
      uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hs
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 2 + T := add_le_add (abs_le.mpr ⟨by linarith, hs.1.2⟩) (abs_le.mpr hs.2)
      _ < T + 4 := by linarith
  have hfinU := finite_zeros_zetaEntireCompletion_strip (T + 4)
  set S : Finset ℂ := hfinU.toFinset
  have hzerosU : ∀ s ∈ U, ξ s = 0 → s ∈ S := by
    intro s hs h0
    rw [hfinU.mem_toFinset]
    refine ⟨h0, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hs
    exact (Complex.abs_im_le_norm s).trans hs.le
  have hAP := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (z := z₀) (w := w₀) (U := U) (S := S) (f := ξ)
    (by simp [hz₀_re, hw₀_re]; norm_num) (by simp [hz₀_im, hw₀_im]; linarith)
    Metric.isOpen_ball hRU (zetaEntireCompletion_anal.mono (Set.subset_univ U))
    hzerosU hfr_ne
  have hsum_rect : (∑ s ∈ S with s ∈ Rectangle z₀ w₀, (analyticOrderNatAt ξ s : ℂ)) =
      (2 * zetaZeroCount T : ℕ) := by
    set S_pos : Finset ℂ := S.filter (fun s ↦ 0 < s.im ∧ s.im ≤ T)
    set S_neg : Finset ℂ := S.filter (fun s ↦ -T ≤ s.im ∧ s.im < 0)
    have hsplit : S.filter (fun s ↦ s ∈ Rectangle z₀ w₀) = S_pos ∪ S_neg := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_union, S_pos, S_neg]
      constructor
      · rintro ⟨hsS, hsR⟩
        have hξ0 : ξ s = 0 := (hfinU.mem_toFinset.mp hsS).1
        have him_ne : s.im ≠ 0 := fun h ↦ zetaEntireCompletion_ne_zero_of_im_eq_zero h hξ0
        simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
          uIcc_of_le (by linarith : (-1 : ℝ) ≤ 2),
          uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hsR
        rcases lt_or_gt_of_ne him_ne with hlt | hgt
        · exact Or.inr ⟨hsS, hsR.2.1, hlt⟩
        · exact Or.inl ⟨hsS, hgt, hsR.2.2⟩
      · rintro (⟨hsS, h1, h2⟩ | ⟨hsS, h1, h2⟩)
        · obtain ⟨hre0, hre1, _⟩ :=
            zero_strip_of_zetaEntireCompletion_eq_zero (hfinU.mem_toFinset.mp hsS).1
          refine ⟨hsS, ?_⟩
          simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
            uIcc_of_le (by linarith : (-1 : ℝ) ≤ 2),
            uIcc_of_le (by linarith : -T ≤ T), mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h2⟩⟩
        · obtain ⟨hre0, hre1, _⟩ :=
            zero_strip_of_zetaEntireCompletion_eq_zero (hfinU.mem_toFinset.mp hsS).1
          refine ⟨hsS, ?_⟩
          simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
            uIcc_of_le (by linarith : (-1 : ℝ) ≤ 2),
            uIcc_of_le (by linarith : -T ≤ T), mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩⟩
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [S_pos, S_neg, Finset.mem_filter] at h1 h2
      linarith [h1.2.1, h2.2.2]
    have hneg_eq_pos :
        ∑ s ∈ S_neg, analyticOrderNatAt ξ s = ∑ s ∈ S_pos, analyticOrderNatAt ξ s :=
      Finset.sum_bij (fun s _ ↦ conj s)
        (fun s hs ↦ by
          simp only [S_neg, S_pos, Finset.mem_filter] at hs ⊢
          have hξ0 : ξ s = 0 := (hfinU.mem_toFinset.mp hs.1).1
          have hξc : ξ (conj s) = 0 := by simp only [ξ, zetaEntireCompletion_conj, hξ0, map_zero]
          refine ⟨hfinU.mem_toFinset.mpr ⟨hξc, ?_⟩, ?_, ?_⟩
          · rw [Complex.conj_im, abs_neg]; exact (hfinU.mem_toFinset.mp hs.1).2
          · simp [hs.2.2]
          · simp; linarith [hs.2.1])
        (fun _ _ _ _ h ↦ by simpa using congrArg conj h)
        (fun s hs ↦ ⟨conj s, by
          simp only [S_neg, S_pos, Finset.mem_filter] at hs ⊢
          have hξ0 : ξ s = 0 := (hfinU.mem_toFinset.mp hs.1).1
          have hξc : ξ (conj s) = 0 := by simp only [ξ, zetaEntireCompletion_conj, hξ0, map_zero]
          refine ⟨hfinU.mem_toFinset.mpr ⟨hξc, ?_⟩, ?_, ?_⟩
          · rw [Complex.conj_im, abs_neg]; exact (hfinU.mem_toFinset.mp hs.1).2
          · simp; linarith [hs.2.2]
          · simp [hs.2.1], Complex.conj_conj s⟩)
        (fun s _ ↦ (analyticOrderNatAt_zetaEntireCompletion_conj s).symm)
    have hpos_eq : ∑ s ∈ S_pos, analyticOrderNatAt ξ s = zetaZeroCount T := by
      unfold zetaZeroCount
      rw [finsum_eq_sum_of_support_subset _ (show _ ⊆ (S_pos : Set ℂ) by
        intro ρ hρ
        simp only [Function.mem_support, ne_eq] at hρ
        split_ifs at hρ with hcond
        · have hξ0 : ξ ρ = 0 := by
            by_contra hne; exact hρ (analyticOrderNatAt_zetaEntireCompletion_eq_zero hne)
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨hfinU.mem_toFinset.mpr ⟨hξ0, ?_⟩, hcond⟩
          rw [abs_of_pos hcond.1]; linarith [hcond.2]
        · exact (hρ rfl).elim)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [S_pos, Finset.mem_filter] at hs
      simp [hs.2, ξ]
    have hnat : ∑ s ∈ S.filter (fun s ↦ s ∈ Rectangle z₀ w₀), analyticOrderNatAt ξ s =
        2 * zetaZeroCount T := by
      rw [hsplit, Finset.sum_union hdisj, hneg_eq_pos, hpos_eq, two_mul]
    rw [← Nat.cast_sum, hnat]
  have hcont_fr : ContinuousOn (logDeriv ξ) (frontier (Rectangle z₀ w₀)) := by
    intro s hs
    have hξd := TauCeti.LFunctions.differentiable_zetaEntireCompletion s
    have hder_c := (zetaEntireCompletion_anal s (Set.mem_univ s)).deriv.continuousAt
    exact (hder_c.div hξd.continuousAt (hfr_ne s hs)).continuousWithinAt
  have hrect := Complex.integral_rectBoundary (z := z₀) (w := w₀) hcont_fr
  rw [hrect, hsum_rect, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hAP
  have hcont_right :
      ContinuousOn (fun y : ℝ ↦ logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)) (Icc (-T) T) := by
    have hpath : Continuous (fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine hcont_fr.comp hpath.continuousOn fun y hy ↦ ?_
    rw [Complex.frontier_rectangle]
    refine Or.inr ⟨by simp [hw₀_re], ?_⟩
    simp only [hz₀_im, hw₀_im, uIcc_of_le (by linarith : -T ≤ T)]
    simpa using hy
  have hcont_top :
      ContinuousOn (fun x : ℝ ↦ logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) (Icc (-1) 2) := by
    refine hcont_fr.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun x hx ↦ ?_
    rw [Complex.frontier_rectangle]
    refine Or.inl ⟨?_, by simp [hw₀_im]⟩
    simp only [hz₀_re, hw₀_re, uIcc_of_le (by linarith : (-1 : ℝ) ≤ 2)]
    simpa using hx
  have hleft_eq : ∫ y : ℝ in (-T)..T, logDeriv ξ ((-1 : ℂ) + (y : ℂ) * I) =
      -(∫ y : ℝ in (-T)..T, logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ logDeriv ξ ((-1 : ℂ) + (y : ℂ) * I)) (a := -T) (b := T)
    rw [neg_neg] at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hpt : (-1 : ℂ) + ((-y : ℝ) : ℂ) * I = 1 - ((2 : ℂ) + (y : ℂ) * I) := by
      push_cast; ring
    rw [hpt, logDeriv_zetaEntireCompletion_one_sub]
  have hright_sym : (∫ y : ℝ in (-T)..T, logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re =
      2 * ∫ y : ℝ in (0 : ℝ)..T, (logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re := by
    have hint1 : IntervalIntegrable
        (fun y : ℝ ↦ logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)) volume (-T) 0 :=
      (hcont_right.mono (Icc_subset_Icc_right hT.le)).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable
        (fun y : ℝ ↦ logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)) volume 0 T :=
      (hcont_right.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hT.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, Complex.add_re]
    have hneg_re : (∫ y : ℝ in (-T)..0, logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re =
        (∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)) (a := 0) (b := T)
      rw [neg_zero] at h1
      rw [← h1]
      have hconj_int :
          ∫ y : ℝ in (0 : ℝ)..T, logDeriv ξ ((2 : ℂ) + ((-y : ℝ) : ℂ) * I) =
          ∫ y : ℝ in (0 : ℝ)..T, conj (logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hpt : (2 : ℂ) + ((-y : ℝ) : ℂ) * I = conj ((2 : ℂ) + (y : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [hpt, logDeriv_zetaEntireCompletion_conj]
      rw [hconj_int]
      have hint2_conj : IntervalIntegrable
          (fun y : ℝ ↦ conj (logDeriv ξ ((2 : ℂ) + (y : ℂ) * I))) volume 0 T :=
        (Complex.conjCLE.continuous.comp_continuousOn
          (hcont_right.mono (Icc_subset_Icc_left (by linarith)))).intervalIntegrable_of_Icc hT.le
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint2_conj,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint2]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [Complex.reCLM_apply]
    rw [hneg_re, ← two_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint2]
    rfl
  have hbot_eq : ∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
      ∫ x : ℝ in (-1 : ℝ)..2, conj (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpt : (x : ℂ) + ((-T : ℝ) : ℂ) * I = conj ((x : ℂ) + (T : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hpt, logDeriv_zetaEntireCompletion_conj]
  have htop_sym : ∫ x : ℝ in (-1 : ℝ)..2, (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
      2 * ∫ x : ℝ in (1 / 2 : ℝ)..2, (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im := by
    have hcont_im : ContinuousOn (fun x : ℝ ↦ (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im)
        (Icc (-1) 2) := Complex.continuous_im.comp_continuousOn hcont_top
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im) volume (-1) (1 / 2) :=
      (hcont_im.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im) volume (1 / 2) 2 :=
      (hcont_im.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hsym_l :
        ∫ x : ℝ in (-1 : ℝ)..(1 / 2 : ℝ), (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
        ∫ x : ℝ in (1 / 2 : ℝ)..2, (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im) (1 : ℝ)
        (a := 1 / 2) (b := 2)
      norm_num at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hpt : (1 : ℂ) - (x : ℂ) + (T : ℂ) * I = 1 - conj ((x : ℂ) + (T : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [hpt, logDeriv_zetaEntireCompletion_one_sub, logDeriv_zetaEntireCompletion_conj]
      simp [ξ]
    rw [hsym_l, two_mul]
  have hAP_im := congrArg Complex.im hAP
  have hint_top : IntervalIntegrable
      (fun x : ℝ ↦ logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) volume (-1) 2 :=
    hcont_top.intervalIntegrable_of_Icc (by norm_num)
  have hint_bot : IntervalIntegrable
      (fun x : ℝ ↦ conj (logDeriv ξ ((x : ℂ) + (T : ℂ) * I))) volume (-1) 2 :=
    (Complex.conjCLE.continuous.comp_continuousOn hcont_top).intervalIntegrable_of_Icc (by norm_num)
  have hbot_im : (∫ x : ℝ in (-1 : ℝ)..2, conj (logDeriv ξ ((x : ℂ) + (T : ℂ) * I))).im =
      -(∫ x : ℝ in (-1 : ℝ)..2, (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_bot,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Complex.imCLM_apply]
  have htop_im : (∫ x : ℝ in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
      ∫ x : ℝ in (-1 : ℝ)..2, (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_top]
    rfl
  rw [hbot_eq] at hAP_im
  simp only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one] at hAP_im
  rw [hleft_eq] at hAP_im
  simp only [Complex.sub_im, Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, add_zero, Complex.neg_re,
    sub_neg_eq_add, hbot_im, htop_im, htop_sym, hright_sym, Nat.cast_mul, Nat.cast_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, mul_zero] at hAP_im
  linarith [hAP_im]

private theorem xiPrefactor_vertical_integral {T : ℝ} (hT : 0 < T) :
    ∫ y : ℝ in (0 : ℝ)..T, (xiPrefactorDeriv ((2 : ℂ) + (y : ℂ) * I)).re =
      (xiPrefactorLog ((2 : ℂ) + (T : ℂ) * I)).im := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun t : ℝ ↦ (xiPrefactorLog ((2 : ℂ) + (t : ℂ) * I)).im)
      (xiPrefactorDeriv ((2 : ℂ) + (y : ℂ) * I)).re y := fun y _ ↦
    hasDerivAt_im_vertical (hasDerivAt_xiPrefactorLog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))))
  have hcont : ContinuousOn (fun y : ℝ ↦ (xiPrefactorDeriv ((2 : ℂ) + (y : ℂ) * I)).re)
      (Icc 0 T) := by
    intro y _
    have hs : (2 : ℂ) + (y : ℂ) * I ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hs1 : ((2 : ℂ) + (y : ℂ) * I) - 1 ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hs2 : ((2 : ℂ) + (y : ℂ) * I) / 2 ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc1 : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) / ((2 : ℂ) + (t : ℂ) * I)) y :=
      continuousAt_const.div hline.continuousAt (Complex.slitPlane_ne_zero hs)
    have hc2 : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) / (((2 : ℂ) + (t : ℂ) * I) - 1)) y :=
      continuousAt_const.div (hline.continuousAt.sub continuousAt_const)
        (Complex.slitPlane_ne_zero hs1)
    have hdg : ContinuousAt (fun t : ℝ ↦ Complex.digamma (((2 : ℂ) + (t : ℂ) * I) / 2)) y :=
      (continuousAt_digamma_slitPlane hs2).comp
        (f := fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I) / 2) (hline.div_const 2).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (((hc1.add hc2).add (continuousAt_const.mul hdg)).sub continuousAt_const)).continuousWithinAt
  have hF2_im : (xiPrefactorLog (2 : ℂ)).im = 0 := by
    have harg2 : (2 : ℂ).arg = 0 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    simp only [xiPrefactorLog, Complex.sub_im, Complex.add_im, Complex.log_im,
      show (2 : ℂ) - 1 = 1 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num,
      Complex.arg_one, harg2, one_mul, Complex.ofReal_im]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      TauCeti.logGamma_ofReal (by norm_num : (0 : ℝ) < 1), Complex.ofReal_im]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable_of_Icc hT.le)
  simpa [hF2_im] using hftc

private theorem xiPrefactor_horizontal_integral {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ in (1 / 2 : ℝ)..2, (xiPrefactorDeriv ((x : ℂ) + (T : ℂ) * I)).im =
      (xiPrefactorLog ((2 : ℂ) + (T : ℂ) * I)).im - (riemannSiegelTheta T + π) := by
  have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) 2, HasDerivAt
      (fun t : ℝ ↦ (xiPrefactorLog ((t : ℂ) + (T : ℂ) * I)).im)
      (xiPrefactorDeriv ((x : ℂ) + (T : ℂ) * I)).im x := fun x _ ↦
    hasDerivAt_im_horizontal (hasDerivAt_xiPrefactorLog
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne'])))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne'])))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne']))))
  have hcont : ContinuousOn (fun x : ℝ ↦ (xiPrefactorDeriv ((x : ℂ) + (T : ℂ) * I)).im)
      (Icc (1 / 2) 2) := by
    intro x _
    have hs : (x : ℂ) + (T : ℂ) * I ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne']))
    have hs1 : ((x : ℂ) + (T : ℂ) * I) - 1 ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne']))
    have hs2 : ((x : ℂ) + (T : ℂ) * I) / 2 ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne']))
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hc1 : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) + (T : ℂ) * I)) x :=
      continuousAt_const.div hline.continuousAt (Complex.slitPlane_ne_zero hs)
    have hc2 : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) / (((t : ℂ) + (T : ℂ) * I) - 1)) x :=
      continuousAt_const.div (hline.continuousAt.sub continuousAt_const)
        (Complex.slitPlane_ne_zero hs1)
    have hdg : ContinuousAt (fun t : ℝ ↦ Complex.digamma (((t : ℂ) + (T : ℂ) * I) / 2)) x :=
      (continuousAt_digamma_slitPlane hs2).comp
        (f := fun t : ℝ ↦ ((t : ℂ) + (T : ℂ) * I) / 2) (hline.div_const 2).continuousAt
    exact (Complex.continuous_im.continuousAt.comp
      (((hc1.add hc2).add (continuousAt_const.mul hdg)).sub continuousAt_const)).continuousWithinAt
  have hFhalf_im : (xiPrefactorLog ((1 / 2 : ℂ) + (T : ℂ) * I)).im =
      riemannSiegelTheta T + π := by
    simp only [xiPrefactorLog, riemannSiegelTheta, Complex.sub_im, Complex.add_im, Complex.log_im]
    have hdiv2 :
        ((1 / 2 : ℂ) + (T : ℂ) * I) / 2 = (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    have hmul_im : ((((1 / 2 : ℂ) + (T : ℂ) * I) / 2) * ((Real.log π : ℝ) : ℂ)).im =
        (T / 2) * Real.log π := by
      rw [hdiv2]; simp
    have harg_sum : ((1 / 2 : ℂ) + (T : ℂ) * I).arg +
        (((1 / 2 : ℂ) + (T : ℂ) * I) - 1).arg = π := by
      set u : ℂ := (1 / 2 : ℂ) + (T : ℂ) * I
      have hu_sub : u - 1 = -conj u := by apply Complex.ext <;> simp [u]; ring
      have hcu_im : (conj u).im < 0 := by simp [u, hT]
      have hu_arg_ne : u.arg ≠ π := by
        intro hpi
        have him0 := (Complex.arg_eq_pi_iff.mp hpi).2
        simp [u] at him0; linarith
      rw [hu_sub, Complex.arg_neg_eq_arg_add_pi_of_im_neg hcu_im, Complex.arg_conj]
      simp [hu_arg_ne]
    rw [hmul_im, hdiv2]
    linarith [harg_sum]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable_of_Icc (by norm_num))
  rw [hftc, show ((2 : ℝ) : ℂ) = 2 by norm_num,
    show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; norm_num, hFhalf_im]

/-- Exact L-path argument principle identity: for `0 < T` with no zero of
`zetaEntireCompletion` on `Im s = T`,
`π * N(T) = θ(T) + π + arg ζ(2 + iT) - ∫_{1/2}^2 Im(ζ'/ζ(x + iT)) dx`. -/
theorem pi_mul_zetaZeroCount_eq {T : ℝ} (hT : 0 < T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T) :
    π * (zetaZeroCount T : ℝ) =
      riemannSiegelTheta T + π + (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hxi_L := pi_mul_zetaZeroCount_eq_L_xi hT hno
  have hζ_vert :
      ∫ y : ℝ in (0 : ℝ)..T, (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re =
        (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) T, HasDerivAt
        (fun t : ℝ ↦ (Complex.log (riemannZeta ((2 : ℂ) + (t : ℂ) * I))).im)
        (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re y := by
      intro y _
      have hre := third_le_re_riemannZeta_of_two_le_re (s := (2 : ℂ) + (y : ℂ) * I) (by simp)
      have hslit : riemannZeta ((2 : ℂ) + (y : ℂ) * I) ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
      have hne1 : (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have hlogd : HasDerivAt (fun z : ℂ ↦ Complex.log (riemannZeta z))
          (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)) ((2 : ℂ) + (y : ℂ) * I) :=
        (differentiableAt_riemannZeta hne1).hasDerivAt.clog hslit
      exact hasDerivAt_im_vertical hlogd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_logDeriv_zeta_vert T).intervalIntegrable_of_Icc hT.le)
    have harg2 : (riemannZeta (2 : ℂ)).arg = 0 := by
      have him2 : (riemannZeta (2 : ℂ)).im = 0 := by
        have hc := riemannZeta_conj (s := (2 : ℂ)) (by norm_num)
        have h2c : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
        rw [h2c] at hc
        exact Complex.conj_eq_iff_im.mp hc.symm
      have hre2 : 0 ≤ (riemannZeta (2 : ℂ)).re := by
        have := third_le_re_riemannZeta_of_two_le_re (s := (2 : ℂ)) (by simp); linarith
      exact Complex.arg_eq_zero_iff.mpr ⟨hre2, him2⟩
    simpa [Complex.log_im, harg2] using hftc
  have hvert_split : ∀ y ∈ Icc (0 : ℝ) T,
      (logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re =
        (xiPrefactorDeriv ((2 : ℂ) + (y : ℂ) * I)).re +
          (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re := by
    intro y _
    have hζne : riemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := by
      have hre := third_le_re_riemannZeta_of_two_le_re (s := (2 : ℂ) + (y : ℂ) * I) (by simp)
      intro h0; rw [h0, Complex.zero_re] at hre; linarith
    rw [logDeriv_zetaEntireCompletion_eq_add_logDeriv_zeta
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))) hζne, Complex.add_re]
  have hζne_horiz :
      ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro x hx h0
    have hre_pos : 0 < ((x : ℂ) + (T : ℂ) * I).re := by simp; linarith [hx.1]
    have him_eq : ((x : ℂ) + (T : ℂ) * I).im = T := by simp
    exact hno _ (zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero h0 hre_pos) him_eq
  have hhoriz_split : ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
        (xiPrefactorDeriv ((x : ℂ) + (T : ℂ) * I)).im +
          (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im := by
    intro x hx
    rw [logDeriv_zetaEntireCompletion_eq_add_logDeriv_zeta
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne'])))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne'])))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne']))) (hζne_horiz x hx),
      Complex.add_im]
  have hξ_vert_int : IntervalIntegrable
      (fun y : ℝ ↦ (logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re) volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT.le fun y _ ↦ ?_
    have hξne : ξ ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 ↦ by
      have := (zero_strip_of_zetaEntireCompletion_eq_zero h0).2.1; simp at this
    have hanal := zetaEntireCompletion_anal ((2 : ℂ) + (y : ℂ) * I) (Set.mem_univ _)
    have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld : ContinuousAt (logDeriv ξ) ((2 : ℂ) + (y : ℂ) * I) :=
      hanal.deriv.continuousAt.div hanal.continuousAt hξne
    exact (Complex.continuous_re.continuousAt.comp
      (hld.comp (f := fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) hline.continuousAt)).continuousWithinAt
  have hξ_horiz_int : IntervalIntegrable
      (fun x : ℝ ↦ (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im) volume (1 / 2) 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun x _ ↦ ?_
    have hξne : ξ ((x : ℂ) + (T : ℂ) * I) ≠ 0 := fun h0 ↦ hno _ h0 (by simp)
    have hanal := zetaEntireCompletion_anal ((x : ℂ) + (T : ℂ) * I) (Set.mem_univ _)
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hld : ContinuousAt (logDeriv ξ) ((x : ℂ) + (T : ℂ) * I) :=
      hanal.deriv.continuousAt.div hanal.continuousAt hξne
    exact (Complex.continuous_im.continuousAt.comp
      (hld.comp (f := fun t : ℝ ↦ (t : ℂ) + (T : ℂ) * I) hline.continuousAt)).continuousWithinAt
  have hint_ζ_vert : IntervalIntegrable
      (fun y : ℝ ↦ (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re) volume 0 T :=
    (continuousOn_logDeriv_zeta_vert T).intervalIntegrable_of_Icc hT.le
  have hint_ζ_horiz : IntervalIntegrable
      (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) volume (1 / 2) 2 :=
    (continuousOn_logDeriv_zeta_horiz hT hζne_horiz).intervalIntegrable_of_Icc (by norm_num)
  have hint_p_vert : IntervalIntegrable
      (fun y : ℝ ↦ (xiPrefactorDeriv ((2 : ℂ) + (y : ℂ) * I)).re) volume 0 T :=
    (hξ_vert_int.sub hint_ζ_vert).congr fun y hy ↦ by
      have hy' : y ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self (by rwa [uIoc_of_le hT.le] at hy)
      linarith [hvert_split y hy']
  have hint_p_horiz : IntervalIntegrable
      (fun x : ℝ ↦ (xiPrefactorDeriv ((x : ℂ) + (T : ℂ) * I)).im) volume (1 / 2) 2 :=
    (hξ_horiz_int.sub hint_ζ_horiz).congr fun x hx ↦ by
      have hx' : x ∈ Icc (1 / 2 : ℝ) 2 :=
        Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num)] at hx)
      linarith [hhoriz_split x hx']
  have hvert_eq :
      ∫ y : ℝ in (0 : ℝ)..T, (logDeriv ξ ((2 : ℂ) + (y : ℂ) * I)).re =
        (xiPrefactorLog ((2 : ℂ) + (T : ℂ) * I)).im +
          (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg := by
    rw [intervalIntegral.integral_congr fun y hy ↦
        hvert_split y (by rwa [uIcc_of_le hT.le] at hy),
      intervalIntegral.integral_add hint_p_vert hint_ζ_vert,
      xiPrefactor_vertical_integral hT, hζ_vert]
  have hhoriz_eq :
      ∫ x : ℝ in (1 / 2 : ℝ)..2, (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
        (xiPrefactorLog ((2 : ℂ) + (T : ℂ) * I)).im - (riemannSiegelTheta T + π) +
          ∫ x : ℝ in (1 / 2 : ℝ)..2,
            (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im := by
    rw [intervalIntegral.integral_congr fun x hx ↦
        hhoriz_split x (by rwa [uIcc_of_le (by norm_num)] at hx),
      intervalIntegral.integral_add hint_p_horiz hint_ζ_horiz,
      xiPrefactor_horizontal_integral hT]
  rw [hxi_L, hvert_eq, hhoriz_eq]
  ring

/-! ### 3. Exact zero count when `Re ζ(σ + iT) > 0` on `[1/2, 2]` -/

/-- If `Re ζ(σ + iT) > 0` for all `σ ∈ [1/2, 2]`, then `ζ` has no zeros on `Im s = T` and
`|N(T) - (θ(T) / π + 1)| < 1 / 2`, which uniquely pins down `N(T)`. -/
theorem abs_zetaZeroCount_sub_lt_half_of_re_pos {T : ℝ} (hT : 0 < T)
    (hre : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re) :
    |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| < 1 / 2 := by
  have hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T := by
    intro ρ hρ him
    obtain ⟨hre0, hre1, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    rcases le_or_gt (1 / 2 : ℝ) ρ.re with hge | hlt
    · have hpos := hre ρ.re hge (by linarith)
      have hpt : (ρ.re : ℂ) + (T : ℂ) * I = ρ := Complex.ext (by simp) (by simp [him])
      rw [hpt, hζ0, Complex.zero_re] at hpos
      exact lt_irrefl _ hpos
    · set ρ' : ℂ := 1 - conj ρ
      have hρ'0 : TauCeti.LFunctions.zetaEntireCompletion ρ' = 0 := by
        rw [show ρ' = 1 - conj ρ from rfl, TauCeti.LFunctions.zetaEntireCompletion_one_sub,
          zetaEntireCompletion_conj, hρ, map_zero]
      obtain ⟨_, _, hζ'0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ'0
      have hpos := hre (1 - ρ.re) (by linarith) (by linarith)
      have hpt : ((1 - ρ.re : ℝ) : ℂ) + (T : ℂ) * I = ρ' := by
        apply Complex.ext <;> simp [ρ', him]
      rw [hpt, hζ'0, Complex.zero_re] at hpos
      exact lt_irrefl _ hpos
  have hid := pi_mul_zetaZeroCount_eq hT hno
  have hζne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 :=
    fun x hx h0 ↦ by
      have := hre x hx.1 hx.2; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hhoriz :
      ∫ x : ℝ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im =
        (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
          (riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * I)).arg := by
    have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) 2, HasDerivAt
        (fun t : ℝ ↦ (Complex.log (riemannZeta ((t : ℂ) + (T : ℂ) * I))).im)
        (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im x := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have hslit : riemannZeta ((x : ℂ) + (T : ℂ) * I) ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (hre x hx.1 hx.2))
      have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hlogd : HasDerivAt (fun z : ℂ ↦ Complex.log (riemannZeta z))
          (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) ((x : ℂ) + (T : ℂ) * I) :=
        (differentiableAt_riemannZeta hne1).hasDerivAt.clog hslit
      exact hasDerivAt_im_horizontal hlogd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_logDeriv_zeta_horiz hT hζne).intervalIntegrable_of_Icc (by norm_num))
    rw [hftc, show ((2 : ℝ) : ℂ) = 2 by norm_num,
      show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; norm_num]
    simp only [Complex.log_im]
  have hpi_eq : π * ((zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)) =
      (riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * I)).arg := by
    rw [hhoriz] at hid
    have hpi_mul : π * (riemannSiegelTheta T / π + 1) = riemannSiegelTheta T + π := by
      rw [mul_add, mul_div_cancel₀ _ Real.pi_pos.ne', mul_one]
    linarith [hid, hpi_mul]
  have hre_half : 0 < (riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * I)).re := by
    have h1 := hre (1 / 2) le_rfl (by norm_num)
    rwa [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; norm_num] at h1
  have harg_lt : |(riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * I)).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_half)
  have habs_eq : |(zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)| =
      |(riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * I)).arg| / π := by
    rw [← hpi_eq, abs_mul, abs_of_pos Real.pi_pos, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  rw [habs_eq, div_lt_iff₀ Real.pi_pos]
  linarith [harg_lt]

/-! ### 4. Stirling approximation for `riemannSiegelTheta` -/

/-- Explicit Stirling approximation for the Riemann–Siegel theta function: for `1 ≤ T`,
`|θ(T) - ((T / 2) log (T / (2π)) - T / 2 - π / 8)| ≤ 5 / T`. -/
theorem abs_riemannSiegelTheta_sub_le {T : ℝ} (hT : 1 ≤ T) :
    |riemannSiegelTheta T - ((T / 2) * Real.log (T / (2 * π)) - T / 2 - π / 8)| ≤ 5 / T := by
  set s : ℂ := (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hs_re : s.re = 1 / 4 := by simp [s]
  have hs_im : s.im = T / 2 := by simp [s]
  have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hs_re] at this
  have hT_pos : 0 < T := by linarith
  have hs_arg_abs : |s.arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hs_re]))
  have hs_arg_lt : s.arg < π / 2 := (abs_lt.mp hs_arg_abs).2
  have hs_arg_gt : -(π / 2) < s.arg := (abs_lt.mp hs_arg_abs).1
  have hs_arg_pos : 0 < s.arg := by
    by_contra hle
    have hsin_le : Real.sin s.arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) (by linarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin s.arg := by
      rw [Complex.sin_arg, hs_im]
      exact div_pos (by linarith) (norm_pos_iff.mpr hs_ne)
    linarith
  have hs_abs_arg : |s.arg| ≤ π - π / 2 := by rw [abs_of_pos hs_arg_pos]; linarith
  have hs_norm_ge : T / 2 ≤ ‖s‖ := by
    have h1 := Complex.abs_im_le_norm s
    rw [hs_im, abs_of_pos (by linarith)] at h1
    exact h1
  have hs_norm_pos : 0 < ‖s‖ := lt_of_lt_of_le (by linarith) hs_norm_ge
  have hstir := TauCeti.norm_logGamma_sub_stirling_le (s := s) (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos]) hs_abs_arg hs_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hstir
  have hstir_im : |(TauCeti.logGamma s).im -
      ((T / 2) * Real.log ‖s‖ - (1 / 4) * s.arg - T / 2)| ≤ 4 / T := by
    have him_st : ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * π) / 2 : ℝ)).im =
        (T / 2) * Real.log ‖s‖ - (1 / 4) * s.arg - T / 2 := by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.sub_re,
        Complex.div_ofNat_re, Complex.one_re, Complex.log_re, Complex.log_im,
        Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero, add_zero,
        hs_re, hs_im]
      ring
    have h1 : |(TauCeti.logGamma s).im -
        ((T / 2) * Real.log ‖s‖ - (1 / 4) * s.arg - T / 2)| ≤
        ‖TauCeti.logGamma s -
          ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * π) / 2 : ℝ))‖ := by
      rw [← him_st, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have h2 : 2 / ‖s‖ ≤ 4 / T := by
      rw [div_le_div_iff₀ hs_norm_pos hT_pos]
      linarith [hs_norm_ge]
    exact h1.trans (hstir.trans h2)
  have hnorm_sq : ‖s‖ ^ 2 = (T / 2) ^ 2 * (1 + 1 / (4 * T ^ 2)) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]
    field_simp [hT_pos.ne']
    ring
  have hlog_norm : 0 ≤ (T / 2) * Real.log (‖s‖ / (T / 2)) ∧
      (T / 2) * Real.log (‖s‖ / (T / 2)) ≤ 1 / (16 * T) := by
    have hratio_ge : 1 ≤ ‖s‖ / (T / 2) := (one_le_div (by linarith)).mpr hs_norm_ge
    constructor
    · exact mul_nonneg (by linarith) (Real.log_nonneg hratio_ge)
    · have hlog_sq : Real.log ((‖s‖ / (T / 2)) ^ 2) = 2 * Real.log (‖s‖ / (T / 2)) := by
        rw [Real.log_pow]; norm_num
      have hsq_eq : (‖s‖ / (T / 2)) ^ 2 = 1 + 1 / (4 * T ^ 2) := by
        rw [div_pow, hnorm_sq, mul_div_cancel_left₀ _ (by positivity)]
      have hlog_ub : Real.log (1 + 1 / (4 * T ^ 2)) ≤ 1 / (4 * T ^ 2) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (4 * T ^ 2))
        linarith
      have hlog1 : Real.log (‖s‖ / (T / 2)) ≤ 1 / (8 * T ^ 2) := by
        rw [hsq_eq] at hlog_sq
        have hhalf : 2 * (1 / (8 * T ^ 2)) = 1 / (4 * T ^ 2) := by ring
        linarith [hlog_sq, hlog_ub, hhalf]
      calc (T / 2) * Real.log (‖s‖ / (T / 2))
          ≤ (T / 2) * (1 / (8 * T ^ 2)) := mul_le_mul_of_nonneg_left hlog1 (by linarith)
        _ = 1 / (16 * T) := by field_simp [hT_pos.ne']; ring
  have harg_err :
      0 ≤ (1 / 4) * (π / 2 - s.arg) ∧ (1 / 4) * (π / 2 - s.arg) ≤ 1 / (4 * T) := by
    have hφ0 : 0 ≤ π / 2 - s.arg := by linarith [hs_arg_lt]
    have hφ1 : π / 2 - s.arg ≤ π / 2 := by linarith [hs_arg_pos]
    constructor
    · positivity
    · have hsin : Real.sin (π / 2 - s.arg) = (1 / 4) / ‖s‖ := by
        rw [Real.sin_pi_div_two_sub, Complex.cos_arg hs_ne, hs_re]
      have hsin_le : Real.sin (π / 2 - s.arg) ≤ 1 / (2 * T) := by
        rw [hsin, div_le_div_iff₀ hs_norm_pos (by positivity)]
        linarith [hs_norm_ge]
      have hφ_le : π / 2 - s.arg ≤ π / (4 * T) := by
        have h1 := (Real.mul_le_sin hφ0 hφ1).trans hsin_le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π / 2)
        have hlhs : (π / 2) * ((2 / π) * (π / 2 - s.arg)) = π / 2 - s.arg := by
          field_simp [Real.pi_pos.ne']
        have hrhs : (π / 2) * (1 / (2 * T)) = π / (4 * T) := by ring
        rwa [hlhs, hrhs] at h2
      have hpi4 : π < 4 := Real.pi_lt_four
      calc (1 / 4) * (π / 2 - s.arg) ≤ (1 / 4) * (π / (4 * T)) :=
            mul_le_mul_of_nonneg_left hφ_le (by norm_num)
        _ ≤ (1 / 4) * (4 / (4 * T)) := by gcongr
        _ = 1 / (4 * T) := by field_simp [hT_pos.ne']
  have hlog_split : Real.log ‖s‖ - Real.log π =
      Real.log (T / (2 * π)) + Real.log (‖s‖ / (T / 2)) := by
    have h1 : ‖s‖ / π = (T / (2 * π)) * (‖s‖ / (T / 2)) := by
      field_simp [Real.pi_pos.ne', hT_pos.ne']
    rw [← Real.log_div hs_norm_pos.ne' Real.pi_pos.ne', h1,
      Real.log_mul (by positivity) (by positivity)]
  have hdecomp : riemannSiegelTheta T - ((T / 2) * Real.log (T / (2 * π)) - T / 2 - π / 8) =
      ((TauCeti.logGamma s).im - ((T / 2) * Real.log ‖s‖ - (1 / 4) * s.arg - T / 2)) +
      (T / 2) * Real.log (‖s‖ / (T / 2)) + (1 / 4) * (π / 2 - s.arg) := by
    simp only [riemannSiegelTheta]
    have h2 : (T / 2) * Real.log ‖s‖ - (T / 2) * Real.log π =
        (T / 2) * Real.log (T / (2 * π)) + (T / 2) * Real.log (‖s‖ / (T / 2)) := by
      linear_combination (T / 2) * hlog_split
    linarith [h2]
  rw [hdecomp]
  calc |((TauCeti.logGamma s).im - ((T / 2) * Real.log ‖s‖ - (1 / 4) * s.arg - T / 2)) +
        (T / 2) * Real.log (‖s‖ / (T / 2)) + (1 / 4) * (π / 2 - s.arg)|
      ≤ |(TauCeti.logGamma s).im - ((T / 2) * Real.log ‖s‖ - (1 / 4) * s.arg - T / 2)| +
        |(T / 2) * Real.log (‖s‖ / (T / 2))| + |(1 / 4) * (π / 2 - s.arg)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 4 / T + 1 / (16 * T) + 1 / (4 * T) := by
          rw [abs_of_nonneg hlog_norm.1, abs_of_nonneg harg_err.1]
          linarith [hstir_im, hlog_norm.2, harg_err.2]
    _ ≤ 5 / T := by
          have : 4 / T + 1 / (16 * T) + 1 / (4 * T) = (69 / 16) / T := by
            field_simp [hT_pos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by norm_num) hT_pos.le

/-! ### 5. Finite-height Riemann Hypothesis bridge from certified critical-line zeros -/

/-- If `Z` is a finite set of real heights in `(0, T]` at which `ζ(1/2 + it) = 0`, and
`zetaZeroCount T ≤ Z.card`, then every zero `ρ` of `riemannZeta` with `0 < Re ρ` and
`|Im ρ| ≤ T` lies on the critical line `Re ρ = 1 / 2` with `|Im ρ| ∈ Z`. -/
theorem riemannHypothesis_of_zetaZeroCount_le_card {T : ℝ} {Z : Finset ℝ}
    (hZ_pos : ∀ t ∈ Z, 0 < t ∧ t ≤ T)
    (hZ_zero : ∀ t ∈ Z, riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0)
    (hcount : zetaZeroCount T ≤ Z.card)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re) (him : |ρ.im| ≤ T) :
    ρ.re = 1 / 2 ∧ |ρ.im| ∈ Z := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hξρ : ξ ρ = 0 := zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hρ hre
  have him_ne : ρ.im ≠ 0 := fun h ↦ zetaEntireCompletion_ne_zero_of_im_eq_zero h hξρ
  set ρ₀ : ℂ := if 0 < ρ.im then ρ else conj ρ
  have hξρ₀ : ξ ρ₀ = 0 := by
    simp only [ρ₀]
    split_ifs
    · exact hξρ
    · simp only [ξ, zetaEntireCompletion_conj, hξρ, map_zero]
  have hρ₀_re : ρ₀.re = ρ.re := by simp only [ρ₀]; split_ifs <;> simp
  have hρ₀_im : ρ₀.im = |ρ.im| := by
    simp only [ρ₀]
    split_ifs with h
    · exact (abs_of_pos h).symm
    · have hlt : ρ.im < 0 := lt_of_le_of_ne (not_lt.mp h) him_ne
      simp [abs_of_neg hlt]
  have hρ₀_range : 0 < ρ₀.im ∧ ρ₀.im ≤ T :=
    ⟨by rw [hρ₀_im]; exact abs_pos.mpr him_ne, by rwa [hρ₀_im]⟩
  set f : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + (t : ℂ) * I
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have := congrArg Complex.im h; simpa [f] using this
  set S_crit : Finset ℂ := Z.image f
  have hS_card : S_crit.card = Z.card := Finset.card_image_of_injective Z hf_inj
  have hS_prop : ∀ s ∈ S_crit, 0 < s.im ∧ s.im ≤ T ∧ 1 ≤ analyticOrderNatAt ξ s := by
    intro s hs
    obtain ⟨t, htZ, rfl⟩ := Finset.mem_image.mp hs
    have hξt : ξ (f t) = 0 := zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero
      (hZ_zero t htZ) (by simp [f])
    exact ⟨by simpa [f] using (hZ_pos t htZ).1, by simpa [f] using (hZ_pos t htZ).2,
      analyticOrderNatAt_zetaEntireCompletion_pos hξt⟩
  have hρ₀_mem : ρ₀ ∈ S_crit := by
    by_contra hnot
    have hfin := finite_support_zetaZeroCount T
    set S_all : Finset ℂ := insert ρ₀ S_crit
    have hsub : S_all ⊆ hfin.toFinset := by
      intro s hs
      rw [hfin.mem_toFinset, Function.mem_support, ne_eq]
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · simp only [hρ₀_range, and_self, ↓reduceIte]
        exact Nat.ne_of_gt (analyticOrderNatAt_zetaEntireCompletion_pos hξρ₀)
      · obtain ⟨h1, h2, h3⟩ := hS_prop s hsS
        simp only [h1, h2, and_self, ↓reduceIte]
        exact Nat.ne_of_gt h3
    have hle_count : S_all.card ≤ zetaZeroCount T := by
      unfold zetaZeroCount
      rw [finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
      calc S_all.card = ∑ _s ∈ S_all, 1 := by simp
        _ ≤ ∑ s ∈ S_all, if 0 < s.im ∧ s.im ≤ T then analyticOrderNatAt ξ s else 0 := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rcases Finset.mem_insert.mp hs with rfl | hsS
            · simp only [hρ₀_range, and_self, ↓reduceIte]
              exact analyticOrderNatAt_zetaEntireCompletion_pos hξρ₀
            · obtain ⟨h1, h2, h3⟩ := hS_prop s hsS
              simp only [h1, h2, and_self, ↓reduceIte]
              exact h3
        _ ≤ ∑ s ∈ hfin.toFinset,
              if 0 < s.im ∧ s.im ≤ T then analyticOrderNatAt ξ s else 0 :=
            Finset.sum_le_sum_of_subset hsub
    have hcard_all : S_all.card = Z.card + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hS_card]
    omega
  obtain ⟨t, htZ, hft⟩ := Finset.mem_image.mp hρ₀_mem
  have hre_eq : ρ.re = 1 / 2 := by
    have := congrArg Complex.re hft
    simpa [f, hρ₀_re] using this.symm
  have him_eq : |ρ.im| = t := by
    have := congrArg Complex.im hft
    simpa [f, hρ₀_im] using this.symm
  exact ⟨hre_eq, him_eq ▸ htZ⟩

end

end ExplicitPrimeAbundancy
