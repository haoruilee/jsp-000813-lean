module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Calculus.Deriv.Fract

/-!
# Explicit Growth, Reflection, and Vertical-Line Bounds for the Riemann Zeta Function

This module develops explicit analytic bounds for `riemannZeta` and its entire completion
`TauCeti.LFunctions.zetaEntireCompletion`:

1. **First-order Euler–Maclaurin continuation** on `Re s > 0`, `s ≠ 1`:
   $$\zeta(s) = \frac{1}{s - 1} + s \int_1^\infty (1 - \{t\})\, t^{-(s + 1)}\, dt,$$
   yielding explicit norm bounds on `Re s > 0` and `Re s ≥ 2`, together with a global order-1
   growth bound on `zetaEntireCompletion`.
2. **Schwarz reflection symmetry** (`riemannZeta_conj`, `zetaEntireCompletion_conj`), explicit
   polynomial growth on `Re s ≥ -1/2`, `|Im s| ≥ 2` (`norm_riemannZeta_le_of_neg_half_le_re`),
   and an explicit bound on `‖logDeriv riemannZeta (-1/2 + t * I)‖` via
   `logDeriv_riemannZeta_one_sub`.
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

/-! ### 1. First-order Euler–Maclaurin continuation and explicit zeta bounds -/

section ZetaBounds

/-- On `Re s > 0`, each unit interval `[n, n + 1]` (`n ≥ 1`) satisfies the first-order
Euler–Maclaurin identity
`n^{-s} - ∫_n^{n+1} t^{-s} dt = s ∫_n^{n+1} (n + 1 - t) t^{-(s+1)} dt`. -/
private lemma riemannZeta_em_step {s : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℂ) ^ (-s)) - ∫ t in (n : ℝ)..(n + 1 : ℝ), (t : ℂ) ^ (-s) =
      s * ∫ t in (n : ℝ)..(n + 1 : ℝ),
        (((n : ℝ) + 1 - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ t ∈ Set.uIcc (n : ℝ) (n + 1 : ℝ), (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at ht
    linarith [ht.1]
  have hu : ∀ t ∈ Set.uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (((n : ℝ) + 1 - x : ℝ) : ℂ)) (-1) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) + 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub ((n : ℝ) + 1)
    simpa using h1.ofReal_comp
  have hv : ∀ t ∈ Set.uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    have ht0 := hpos t ht
    have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := -s)
        (Or.inl (by exact_mod_cast ht0 : (0 : ℝ) < (t : ℂ).re))).hasDerivAt
    refine h1.comp_ofReal.congr_deriv ?_
    rw [show -s - 1 = -(s + 1) by ring]
  have hint_u' : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℂ)) volume (n : ℝ) (n + 1 : ℝ) :=
    intervalIntegrable_const
  have hcont_v' : ContinuousOn (fun t : ℝ ↦ (-s) * (t : ℂ) ^ (-(s + 1)))
      (Set.uIcc (n : ℝ) (n + 1 : ℝ)) := by
    refine continuousOn_const.mul fun t ht ↦ ?_
    have ht0 := hpos t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr ht0.ne')).continuousWithinAt
  have hibp := integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ (((n : ℝ) + 1 - t : ℝ) : ℂ))
    (u' := fun _ : ℝ ↦ (-1 : ℂ))
    (v := fun t : ℝ ↦ (t : ℂ) ^ (-s))
    (v' := fun t : ℝ ↦ (-s) * (t : ℂ) ^ (-(s + 1)))
    hu hv hint_u' hcont_v'.intervalIntegrable
  have h1 : (((n : ℝ) + 1 - ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by norm_num
  have h2 : (((n : ℝ) + 1 - (n : ℝ) : ℝ) : ℂ) = 1 := by norm_num
  rw [h1, zero_mul, h2, one_mul, zero_sub] at hibp
  have h3 : ∫ t in (n : ℝ)..(n + 1 : ℝ),
      (((n : ℝ) + 1 - t : ℝ) : ℂ) * ((-s) * (t : ℂ) ^ (-(s + 1))) =
      (-s) * ∫ t in (n : ℝ)..(n + 1 : ℝ),
        (((n : ℝ) + 1 - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with t; ring
  have h4 : ∫ t in (n : ℝ)..(n + 1 : ℝ), (-1 : ℂ) * (t : ℂ) ^ (-s) =
      -∫ t in (n : ℝ)..(n + 1 : ℝ), (t : ℂ) ^ (-s) := by
    simp [intervalIntegral.integral_neg]
  rw [h3, h4] at hibp
  have hcast : ((n : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by simp
  rw [hcast] at hibp
  linear_combination hibp

/-- On `(n, n + 1)`, `1 - Int.fract t = n + 1 - t`. -/
private lemma one_sub_fract_eq_on_Ioo {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ)) :
    1 - Int.fract t = (n : ℝ) + 1 - t := by
  have hfl : ⌊t⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1.le, by exact_mod_cast ht.2⟩
  rw [Int.fract, hfl]
  push_cast
  ring

/-- Integrability of `(1 - {t}) * t^{-(s+1)}` on `(1, ∞)` for `Re s > 0`. -/
private lemma integrableOn_one_sub_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine (Complex.measurable_ofReal.comp (measurable_const.sub measurable_fract)).mul ?_
    exact (Complex.measurable_ofReal.pow_const _).comp measurable_id
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [Int.fract_lt_one t]),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (by linarith [Int.fract_nonneg t])

/-- Holomorphy of `s ↦ ∫_{1}^∞ (1 - {t}) t^{-(s+1)} dt` on `{s : ℂ | 0 < s.re}`. -/
private lemma differentiableOn_em_integral :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ),
        ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hσ
  have hmem : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  suffices HasDerivAt
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ),
        ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (∫ t in Set.Ioi (1 : ℝ),
        ((1 - Int.fract t : ℝ) : ℂ) * (-(Complex.log t) * (t : ℂ) ^ (-(s₀ + 1)))) s₀ by
    exact this.differentiableAt.differentiableWithinAt
  have hbound_int :
      IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-(r + 1))) (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 / r) * t ^ (-(r / 2 + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / r)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg ht0.le _))]
    have hlog_le : Real.log t ≤ (2 / r) * t ^ (r / 2) := by
      have h1 : Real.log (t ^ (r / 2)) ≤ t ^ (r / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)
      rw [Real.log_rpow ht0] at h1
      have h2 : (r / 2) * Real.log t ≤ t ^ (r / 2) := by linarith
      calc Real.log t = (2 / r) * ((r / 2) * Real.log t) := by field_simp
        _ ≤ (2 / r) * t ^ (r / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc Real.log t * t ^ (-(r + 1))
        ≤ ((2 / r) * t ^ (r / 2)) * t ^ (-(r + 1)) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg ht0.le _)
      _ = (2 / r) * (t ^ (r / 2) * t ^ (-(r + 1))) := by ring
      _ = (2 / r) * t ^ (-(r / 2 + 1)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (F := fun s t ↦ ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t ↦
      ((1 - Int.fract t : ℝ) : ℂ) * (-(Complex.log t) * (t : ℂ) ^ (-(s + 1))))
    (bound := fun t ↦ Real.log t * t ^ (-(r + 1)))
    hmem
    (Eventually.of_forall fun s ↦ by
      refine Measurable.aestronglyMeasurable ?_
      exact (Complex.measurable_ofReal.comp (measurable_const.sub measurable_fract)).mul
        ((Complex.measurable_ofReal.pow_const _).comp measurable_id))
    (integrableOn_one_sub_fract_mul_cpow hσ)
    (by
      refine Measurable.aestronglyMeasurable ?_
      exact (Complex.measurable_ofReal.comp (measurable_const.sub measurable_fract)).mul
        ((Complex.measurable_log.comp Complex.measurable_ofReal).neg.mul
          ((Complex.measurable_ofReal.pow_const _).comp measurable_id)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      have hsre : r < s.re := by
        have hdist : ‖s - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have h1 := (abs_lt.mp (hre_diff.trans_lt hdist)).1
        have hr_eq : r = s₀.re / 2 := rfl
        linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [Int.fract_lt_one t]),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hlogc : ‖Complex.log (t : ℂ)‖ = Real.log t := by
        rw [← Complex.ofReal_log ht0.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg ht.le)]
      rw [hlogc, show (-(s + 1)).re = -(s.re + 1) by simp]
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      calc (1 - Int.fract t) * (Real.log t * t ^ (-(s.re + 1)))
          ≤ 1 * (Real.log t * t ^ (-(r + 1))) := by
            refine mul_le_mul (by linarith [Int.fract_nonneg t])
              (mul_le_mul_of_nonneg_left hpow (Real.log_nonneg ht.le))
              (mul_nonneg (Real.log_nonneg ht.le) (Real.rpow_nonneg ht0.le _)) zero_le_one
        _ = Real.log t * t ^ (-(r + 1)) := one_mul _)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      have h1 : HasDerivAt (fun z : ℂ ↦ -(z + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have h2 := h1.const_cpow (Or.inl (by exact_mod_cast ht0.ne' : (t : ℂ) ≠ 0))
      refine (h2.const_mul _).congr_deriv ?_
      ring)
  exact h.2

/-- **First-order Euler–Maclaurin formula for the Riemann zeta function.**
For every `s` with `0 < s.re` and `s ≠ 1`,
$$\zeta(s) = \frac{1}{s - 1} + s \int_1^\infty (1 - \{t\})\, t^{-(s + 1)}\, dt.$$ -/
theorem riemannZeta_eq_inv_sub_one_add_integral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ +
      s * ∫ t in Set.Ioi (1 : ℝ), ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  set I : ℂ → ℂ := fun z ↦
    ∫ t in Set.Ioi (1 : ℝ), ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hgt : ∀ z : ℂ, 1 < z.re → riemannZeta z = (z - 1)⁻¹ + z * I z := by
    intro z hz
    have hz0 : 0 < z.re := zero_lt_one.trans hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
    have hsum_zeta : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (-z)) (riemannZeta z) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
      have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ z) := by
        have h1 : LSeriesSummable (1 : ℕ → ℂ) z := LSeriesSummable_one_iff.mpr hz
        have h2 : Summable (fun n : ℕ ↦ LSeries.term (1 : ℕ → ℂ) z (n + 1)) :=
          (summable_nat_add_iff 1).mpr h1
        refine h2.congr fun n ↦ ?_
        simp [LSeries.term]
      refine hsumm.hasSum.congr_fun fun n ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, one_div, cpow_neg]
    have hint_pow (N : ℕ) :
        ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (t : ℂ) ^ (-z) =
          (z - 1)⁻¹ * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - z)) := by
      have hF : ∀ t ∈ Set.uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ ↦ (1 - z)⁻¹ * (x : ℂ) ^ (1 - z)) ((t : ℂ) ^ (-z)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.succ_pos N : (1 : ℝ) ≤ (N + 1 : ℕ))] at ht
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
        have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (1 - z))
            ((1 - z) * (t : ℂ) ^ (1 - z - 1)) (t : ℂ) :=
          (Complex.hasStrictDerivAt_cpow_const (c := 1 - z)
            (Or.inl (by exact_mod_cast ht0 : (0 : ℝ) < (t : ℂ).re))).hasDerivAt
        have h1z : (1 : ℂ) - z ≠ 0 := by intro h; exact hz1 (by linear_combination -h)
        refine (h1.comp_ofReal.const_mul (1 - z)⁻¹).congr_deriv ?_
        rw [show (1 : ℂ) - z - 1 = -z by ring]
        field_simp [h1z]
      have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-z))
          (Set.uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ)) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.succ_pos N : (1 : ℝ) ≤ (N + 1 : ℕ))] at ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-z)
          (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
      have h1z : (1 : ℂ) - z = -(z - 1) := by ring
      rw [Complex.ofReal_one, Complex.one_cpow, h1z, inv_neg, Complex.ofReal_natCast]
      ring
    have hpartial (N : ℕ) :
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-z)) -
          (z - 1)⁻¹ * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - z)) =
          z * ∫ t in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
            ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      rw [← hint_pow N]
      induction N with
      | zero => simp
      | succ m ih =>
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (m + 1)
        have hcont_p : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
            IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-z)) volume a b := by
          intro a b ha hab
          refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
          rw [Set.uIcc_of_le hab] at ht
          exact (Complex.continuousAt_ofReal_cpow_const t (-z)
            (Or.inr (zero_lt_one.trans_le (ha.trans ht.1)).ne')).continuousWithinAt
        rw [Finset.sum_range_succ,
          ← intervalIntegral.integral_add_adjacent_intervals (hcont_p 1 _ le_rfl hm1)
            (hcont_p _ _ hm1 hm2)]
        have hstep := riemannZeta_em_step (s := z) (n := m + 1) (Nat.succ_pos m)
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        have hstep_fract :
            ∫ t in ((m + 1 : ℕ) : ℝ)..(((m + 1 : ℕ) : ℝ) + 1),
              ((((m + 1 : ℕ) : ℝ) + 1 - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            ∫ t in Set.Ioc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ),
              ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [hcast, intervalIntegral.integral_of_le hm2]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne : ∀ᵐ t ∂volume, t ≠ ((m + 2 : ℕ) : ℝ) := by simp [ae_iff]
          filter_upwards [hne] with t ht hmem
          have hmem' : t ∈ Set.Ioo ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := by
            refine ⟨hmem.1, ?_⟩
            rw [hcast]
            exact lt_of_le_of_ne hmem.2 ht
          rw [one_sub_fract_eq_on_Ioo hmem', hcast]
        rw [hstep_fract, hcast] at hstep
        have hsplit :
            ∫ t in Set.Ioc (1 : ℝ) ((m + 2 : ℕ) : ℝ),
              ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            (∫ t in Set.Ioc (1 : ℝ) ((m + 1 : ℕ) : ℝ),
              ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) +
            (∫ t in Set.Ioc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ),
              ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
          have hdisj : Disjoint (Set.Ioc (1 : ℝ) ((m + 1 : ℕ) : ℝ))
              (Set.Ioc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
          rw [← Set.Ioc_union_Ioc_eq_Ioc hm1 hm2,
            setIntegral_union hdisj measurableSet_Ioc
              ((integrableOn_one_sub_fract_mul_cpow hz0).mono_set Set.Ioc_subset_Ioi_self)
              ((integrableOn_one_sub_fract_mul_cpow hz0).mono_set
                (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hm1)))]
        have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast2, hsplit, mul_add]
        linear_combination ih + hstep
    have hlim_lhs : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-z)) -
          (z - 1)⁻¹ * (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - z)))
        atTop (𝓝 (riemannZeta z - (z - 1)⁻¹)) := by
      have htail : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hrew : (fun N : ℕ ↦ ‖((N + 1 : ℕ) : ℂ) ^ (1 - z)‖) =
            fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-(z.re - 1)) := by
          funext N
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
          congr 1; simp
        rw [hrew]
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h2 := (htail.const_sub (1 : ℂ)).const_mul (z - 1)⁻¹
      rw [sub_zero, mul_one] at h2
      exact hsum_zeta.tendsto_sum_nat.sub h2
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        z * ∫ t in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
        atTop (𝓝 (z * I z)) := by
      refine Tendsto.const_mul z ?_
      have h := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        (integrableOn_one_sub_fract_mul_cpow hz0)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine h.congr fun N ↦ ?_
      change ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), _ = _
      rw [intervalIntegral.integral_of_le (by exact_mod_cast Nat.succ_pos N)]
    have heq := tendsto_nhds_unique (hlim_lhs.congr hpartial) hlim_rhs
    linear_combination heq
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 + (z - 1) * (z * I z)) {z : ℂ | 0 < z.re} :=
    ((differentiableOn_const 1).add
      ((differentiableOn_id.sub_const 1).mul
        (differentiableOn_id.mul differentiableOn_em_integral))).analyticOnNhd hopen
  have hZ : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : (fun z : ℂ ↦ 1 + (z - 1) * (z * I z)) =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have h1 := hgt z hz
    rw [riemannZeta_eq_inv_sub_mul hz1] at h1
    field_simp [hz1'] at h1 ⊢
    linear_combination -h1
  have h := hG.eqOn_of_preconnected_of_eventuallyEq hZ (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  rw [riemannZeta_eq_inv_sub_mul hs1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']
  linear_combination h.symm

/-- Elementary explicit bound on `‖ζ(s)‖` in the right half-plane `Re s > 0`, `s ≠ 1`:
`‖ζ(s)‖ ≤ ‖s - 1‖⁻¹ + ‖s‖ / s.re`. -/
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + ‖s‖ / s.re := by
  rw [riemannZeta_eq_inv_sub_one_add_integral hs hs1]
  calc ‖(s - 1)⁻¹ + s * ∫ t in Set.Ioi (1 : ℝ),
        ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
    ≤ ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ),
        ((1 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ ‖s - 1‖⁻¹ + ‖s‖ * ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
          rw [norm_inv]
          gcongr
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on (integrableOn_one_sub_fract_mul_cpow hs).norm
            (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) measurableSet_Ioi ?_
          intro t ht
          have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [Int.fract_lt_one t]),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          rw [show (-(s + 1)).re = -(s.re + 1) by simp]
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _)
            (by linarith [Int.fract_nonneg t])
    _ = ‖s - 1‖⁻¹ + ‖s‖ / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one]
          have h1 : -(s.re + 1) + 1 = -s.re := by ring
          rw [h1, Real.one_rpow, neg_div, div_neg, neg_neg, mul_one_div]

/-- Explicit bound on `(s - 1) * ζ(s)` for `0 < s.re` (including at `s = 1` via `riemannZeta₁`):
`‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ / s.re`. -/
theorem norm_riemannZeta₁_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ / s.re := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [riemannZeta₁_one]; norm_num
  · have h1 := norm_riemannZeta_le_of_re_pos hs hs1
    have h2 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1]
      field_simp [sub_ne_zero.mpr hs1]
    rw [h2, norm_mul]
    have hne : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)
    calc ‖s - 1‖ * ‖riemannZeta s‖
        ≤ ‖s - 1‖ * (‖s - 1‖⁻¹ + ‖s‖ / s.re) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = 1 + ‖s - 1‖ * ‖s‖ / s.re := by field_simp [hne]

/-- On `Re s ≥ 2`, `‖ζ(s) - 1‖ ≤ π^2 / 6 - 1 < 2 / 3`, hence `1 / 3 ≤ (ζ(s)).re` and
`‖ζ(s)‖ ≤ 2`. -/
theorem norm_riemannZeta_sub_one_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ π ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
    have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs1
    refine ((summable_nat_add_iff 1).mpr h1).congr fun n ↦ ?_
    simp [LSeries.term]
  rw [hsumm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hsumm2 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
    refine ((summable_nat_add_iff 2).mpr h).congr fun n ↦ ?_
    simp only [one_div, Real.rpow_two, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring_nf
  have hnorm_le : ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ)) := by
    intro n
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    rw [norm_div, norm_one,
      show (((n + 1 : ℕ) : ℂ) + 1) = ((((n + 1 : ℕ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hn hs)
  have hle : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      ∑' n : ℕ, 1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ)) := by
    have hsumm_shift : Summable (fun n : ℕ ↦ ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (hsumm.comp_injective Nat.succ_injective).norm
    exact (norm_tsum_le_tsum_norm hsumm_shift).trans
      (hsumm_shift.tsum_le_tsum hnorm_le hsumm2)
  refine hle.trans_eq ?_
  have hz2 := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 2) (by norm_num)
  have hre2 : (riemannZeta (2 : ℝ)).re = π ^ 2 / 6 := by
    have h : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [← h, riemannZeta_two]
    norm_cast
  rw [hre2] at hz2
  have hsplit := hz2.tsum_eq
  rw [hz2.summable.tsum_eq_zero_add] at hsplit
  simp only [Nat.cast_zero, zero_add, Real.one_rpow] at hsplit
  have heq : (∑' n : ℕ, 1 / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ))) =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-(2 : ℝ)) := by
    congr 1 with n
    rw [Real.rpow_neg (by positivity), one_div]
  rw [heq]
  linarith

/-- On `Re s ≥ 2`, `1 / 3 ≤ (ζ(s)).re`. -/
theorem third_le_re_riemannZeta_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 3 : ℝ) ≤ (riemannZeta s).re := by
  have h1 := norm_riemannZeta_sub_one_le_of_two_le_re hs
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi2 : π ^ 2 / 6 - 1 ≤ 2 / 3 := by nlinarith [Real.pi_pos]
  have habs : |(riemannZeta s - 1).re| ≤ 2 / 3 :=
    (Complex.abs_re_le_norm _).trans (h1.trans hpi2)
  rw [sub_re, one_re] at habs
  linarith [(abs_le.mp habs).1]

/-- On `Re s ≥ 2`, `‖ζ(s)‖ ≤ 2`. -/
theorem norm_riemannZeta_le_two_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 2 := by
  have h1 := norm_riemannZeta_sub_one_le_of_two_le_re hs
  have hpi2 : π ^ 2 / 6 - 1 ≤ 1 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  calc ‖riemannZeta s‖ = ‖(riemannZeta s - 1) + 1‖ := by ring_nf
    _ ≤ ‖riemannZeta s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

/-- On `0 < z.re`, `|z.arg| ≤ π / 2`. -/
private lemma abs_arg_le_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |z.arg| ≤ π / 2 :=
  Complex.abs_arg_le_pi_div_two_iff.mpr hz.le

/-- For any complex number `z`, `0 ≤ z.im * z.arg`. -/
lemma im_mul_arg_nonneg (z : ℂ) : 0 ≤ z.im * z.arg := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (Complex.arg_neg_iff.mpr h).le
  · simp [h]
  · exact mul_nonneg h.le (Complex.arg_nonneg_iff.mpr h.le)

/-- Stirling upper bound for `‖Γ(z)‖` in the right half-plane `0 < z.re`:
`log ‖Γ(z)‖ ≤ (z.re - 1 / 2) * log ‖z‖ - z.re + log (2π) / 2 + 2 / ‖z‖`. -/
theorem log_norm_Gamma_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - z.re + Real.log (2 * π) / 2 + 2 / ‖z‖ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg : |z.arg| ≤ π - π / 2 := by
    have := abs_arg_le_pi_div_two_of_re_pos hz; linarith
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg hz0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have h1 := (abs_le.mp hst).2
  linarith [im_mul_arg_nonneg z]

/-- Global order-1 growth bound on `ξ(s) = TauCeti.LFunctions.zetaEntireCompletion s`:
for all `s : ℂ`, `‖ξ(s)‖ ≤ exp (2 * (‖s‖ + 2) * log (‖s‖ + 2) + 14)`. -/
theorem norm_zetaEntireCompletion_le (s : ℂ) :
    ‖TauCeti.LFunctions.zetaEntireCompletion s‖ ≤
      Real.exp (2 * (‖s‖ + 2) * Real.log (‖s‖ + 2) + 14) := by
  -- By `ξ(1 - s) = ξ(s)`, reduce to the half-plane `1 / 2 ≤ s.re`.
  suffices hhalf : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re →
      ‖TauCeti.LFunctions.zetaEntireCompletion z‖ ≤
        Real.exp ((‖z‖ + 2) * Real.log (‖z‖ + 2) + 12) by
    rcases le_total (1 / 2 : ℝ) s.re with hs | hs
    · refine (hhalf s hs).trans (Real.exp_le_exp.mpr ?_)
      have hlog : 0 ≤ Real.log (‖s‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg s])
      nlinarith [norm_nonneg s]
    · have h1s : (1 / 2 : ℝ) ≤ (1 - s).re := by simp; linarith
      rw [← TauCeti.LFunctions.zetaEntireCompletion_one_sub s]
      refine (hhalf (1 - s) h1s).trans (Real.exp_le_exp.mpr ?_)
      have hns : ‖1 - s‖ ≤ ‖s‖ + 1 := by
        calc ‖1 - s‖ = ‖(1 : ℂ) + (-s)‖ := by ring_nf
          _ ≤ ‖(1 : ℂ)‖ + ‖-s‖ := norm_add_le _ _
          _ = ‖s‖ + 1 := by rw [norm_one, norm_neg]; ring
      have hlog2 : (69 / 100 : ℝ) < Real.log (‖s‖ + 2) :=
        lt_of_lt_of_le (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [norm_nonneg s]))
      have h13 : ‖1 - s‖ + 2 ≤ ‖s‖ + 3 := by linarith
      have hlog_step :
          Real.log (‖1 - s‖ + 2) ≤ Real.log (‖s‖ + 2) + 1 / (‖s‖ + 2) := by
        have hpos : 0 < ‖s‖ + 2 := by positivity
        calc Real.log (‖1 - s‖ + 2) ≤ Real.log (‖s‖ + 3) :=
              Real.log_le_log (by positivity) h13
          _ = Real.log (‖s‖ + 2) + Real.log ((‖s‖ + 3) / (‖s‖ + 2)) := by
              rw [← Real.log_mul hpos.ne' (by positivity), mul_div_cancel₀ _ hpos.ne']
          _ ≤ Real.log (‖s‖ + 2) + ((‖s‖ + 3) / (‖s‖ + 2) - 1) := by
              have hdiv_pos : 0 < (‖s‖ + 3) / (‖s‖ + 2) := by positivity
              linarith [Real.log_le_sub_one_of_pos hdiv_pos]
          _ = Real.log (‖s‖ + 2) + 1 / (‖s‖ + 2) := by field_simp; ring
      have hmul_le : (‖1 - s‖ + 2) * Real.log (‖1 - s‖ + 2) ≤
          (‖s‖ + 3) * (Real.log (‖s‖ + 2) + 1 / (‖s‖ + 2)) := by
        refine mul_le_mul h13 hlog_step
          (Real.log_nonneg (by linarith [norm_nonneg (1 - s)])) (by positivity)
      have hdiv_le : (‖s‖ + 3) * (1 / (‖s‖ + 2)) ≤ 3 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith [norm_nonneg s]
      have h32 : (‖s‖ + 3) * Real.log (‖s‖ + 2) ≤
          2 * (‖s‖ + 2) * Real.log (‖s‖ + 2) := by
        nlinarith [norm_nonneg s]
      nlinarith
  -- Now prove `hhalf` for `1 / 2 ≤ z.re`.
  intro z hz
  rcases eq_or_ne z 1 with rfl | hz1
  · rw [TauCeti.LFunctions.zetaEntireCompletion_one, norm_one]
    refine Real.one_le_exp ?_
    have hlog : 0 ≤ Real.log (‖(1 : ℂ)‖ + 2) := Real.log_nonneg (by norm_num)
    positivity
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; norm_num at hz
  have hξ : TauCeti.LFunctions.zetaEntireCompletion z =
      z * Gammaℝ z * riemannZeta₁ z := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1]
    have hΓ := riemannZeta_def_of_ne_zero hz0
    rw [riemannZeta_eq_inv_sub_mul hz1] at hΓ
    have hGne : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hΛ : completedRiemannZeta z = (z - 1)⁻¹ * riemannZeta₁ z * Gammaℝ z := by
      have := congrArg (· * Gammaℝ z) hΓ
      simpa [div_mul_cancel₀ _ hGne] using this.symm
    rw [hΛ]
    field_simp [sub_ne_zero.mpr hz1]
  rw [hξ, norm_mul, norm_mul]
  have hz2_re : 0 < (z / 2).re := by simp; linarith
  have hz2_norm : (1 / 4 : ℝ) ≤ ‖z / 2‖ := by
    have h1 : (z / 2).re ≤ ‖z / 2‖ := Complex.re_le_norm (z / 2)
    have h2 : (z / 2).re = z.re / 2 := by simp
    linarith
  have hΓR : ‖Gammaℝ z‖ ≤ Real.exp (((z.re - 1) / 2) * Real.log (‖z‖ + 2) + 10) := by
    rw [Gammaℝ_def, norm_mul]
    have hpi_pow : ‖(π : ℂ) ^ (-z / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
      simp; linarith
    have hlogG := log_norm_Gamma_le_of_re_pos hz2_re
    have hGpos : 0 < ‖Complex.Gamma (z / 2)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz2_re)
    have hG_le : ‖Complex.Gamma (z / 2)‖ ≤
        Real.exp (((z.re - 1) / 2) * Real.log (‖z‖ + 2) + 10) := by
      rw [← Real.exp_log hGpos]
      refine Real.exp_le_exp.mpr (hlogG.trans ?_)
      have hre2 : (z / 2).re = z.re / 2 := by simp
      rw [hre2]
      have h2div : 2 / ‖z / 2‖ ≤ 8 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hlog2pi : Real.log (2 * π) / 2 ≤ 1 := by
        have : 2 * π ≤ Real.exp 2 := by
          have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.pi_lt_d2]
        have := Real.log_le_log (by positivity) this
        rw [Real.log_exp] at this
        linarith
      have hcoeff : (z.re / 2 - 1 / 2) = (z.re - 1) / 2 := by ring
      rw [hcoeff]
      have hlog_cmp : ((z.re - 1) / 2) * Real.log ‖z / 2‖ ≤
          ((z.re - 1) / 2) * Real.log (‖z‖ + 2) + 1 := by
        rcases le_total 1 z.re with hz1' | hz1'
        · have hnz : ‖z / 2‖ ≤ ‖z‖ + 2 := by
            rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg z]
          have := mul_le_mul_of_nonneg_left
            (Real.log_le_log (by linarith) hnz) (by linarith : 0 ≤ (z.re - 1) / 2)
          linarith
        · have hneg : (z.re - 1) / 2 ≤ 0 := by linarith
          have hge : -(1 / 4 : ℝ) ≤ (z.re - 1) / 2 := by linarith
          have hratio : ‖z‖ + 2 ≤ 10 * ‖z / 2‖ := by
            rw [norm_div, Complex.norm_ofNat]
            have hzn : (1 / 2 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
            linarith
          have hlog_diff : Real.log (‖z‖ + 2) - Real.log 10 ≤ Real.log ‖z / 2‖ := by
            have := Real.log_le_log (by positivity) hratio
            rw [Real.log_mul (by norm_num) (by linarith)] at this
            linarith
          have hlog10 : Real.log 10 ≤ 4 := by
            have : (10 : ℝ) ≤ Real.exp 4 := by
              have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have he2 : (7 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
              have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
                rw [← Real.exp_add, ← Real.exp_add]; norm_num
              rw [h4]; nlinarith
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
          nlinarith
      linarith
    calc ‖(π : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖
        ≤ 1 * Real.exp (((z.re - 1) / 2) * Real.log (‖z‖ + 2) + 10) :=
          mul_le_mul hpi_pow hG_le (norm_nonneg _) zero_le_one
      _ = Real.exp (((z.re - 1) / 2) * Real.log (‖z‖ + 2) + 10) := one_mul _
  have hζ1 : ‖riemannZeta₁ z‖ ≤ 2 * (‖z‖ + 2) ^ 2 := by
    refine (norm_riemannZeta₁_le_of_re_pos (by linarith)).trans ?_
    have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ = ‖z + (-1 : ℂ)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by simp
    have hdiv : ‖z - 1‖ * ‖z‖ / z.re ≤ 2 * ((‖z‖ + 1) * ‖z‖) := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : ‖z - 1‖ * ‖z‖ ≤ (‖z‖ + 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
      have hnn : 0 ≤ (‖z‖ + 1) * ‖z‖ := by positivity
      have hmul2 : (‖z‖ + 1) * ‖z‖ ≤ 2 * ((‖z‖ + 1) * ‖z‖) * z.re := by nlinarith
      linarith
    nlinarith [norm_nonneg z]
  have hpoly : ‖z‖ * ‖riemannZeta₁ z‖ ≤ Real.exp (3 * Real.log (‖z‖ + 2) + 1) := by
    have h1 : ‖z‖ * ‖riemannZeta₁ z‖ ≤ 2 * (‖z‖ + 2) ^ 3 := by
      calc ‖z‖ * ‖riemannZeta₁ z‖ ≤ (‖z‖ + 2) * (2 * (‖z‖ + 2) ^ 2) :=
            mul_le_mul (by linarith) hζ1 (norm_nonneg _) (by positivity)
        _ = 2 * (‖z‖ + 2) ^ 3 := by ring
    refine h1.trans ?_
    have h3log :
        (3 : ℝ) * Real.log (‖z‖ + 2) = (3 : ℕ) * Real.log (‖z‖ + 2) := by norm_num
    rw [Real.exp_add, h3log, Real.exp_nat_mul, Real.exp_log (by positivity), mul_comm]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hprod : ‖z‖ * ‖Gammaℝ z‖ * ‖riemannZeta₁ z‖ =
      ‖Gammaℝ z‖ * (‖z‖ * ‖riemannZeta₁ z‖) := by ring
  rw [hprod]
  calc ‖Gammaℝ z‖ * (‖z‖ * ‖riemannZeta₁ z‖)
      ≤ Real.exp (((z.re - 1) / 2) * Real.log (‖z‖ + 2) + 10) *
          Real.exp (3 * Real.log (‖z‖ + 2) + 1) :=
        mul_le_mul hΓR hpoly (by positivity) (Real.exp_pos _).le
    _ = Real.exp (((z.re + 5) / 2) * Real.log (‖z‖ + 2) + 11) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((‖z‖ + 2) * Real.log (‖z‖ + 2) + 12) := by
        refine Real.exp_le_exp.mpr ?_
        have hzr : z.re ≤ ‖z‖ := Complex.re_le_norm z
        have hlog : 0 ≤ Real.log (‖z‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg z])
        rcases le_total 1 ‖z‖ with h1 | h1
        · nlinarith
        · have hlog3 : Real.log (‖z‖ + 2) ≤ 2 := by
            have : ‖z‖ + 2 ≤ Real.exp 2 := by
              have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
            exact (Real.log_le_iff_le_exp (by positivity)).mpr this
          have hhalf_le : (1 / 2 : ℝ) ≤ ‖z‖ := hz.trans hzr
          nlinarith

end ZetaBounds

/-! ### 2. Conjugation symmetry, strip growth on `Re s ≥ -1/2`, and `ζ'/ζ` on `Re s = -1/2` -/

section ReflectionAndVerticalBounds

/-- Schwarz reflection for `Gammaℝ`: `Gammaℝ (conj s) = conj (Gammaℝ s)`. -/
theorem Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul,
    show conj s / 2 = conj (s / 2) by rw [map_div₀, map_ofNat], Complex.Gamma_conj]
  congr 1
  have hpi : (π : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h1 := Complex.cpow_conj (π : ℂ) (-s / 2) hpi
  rw [Complex.conj_ofReal, map_div₀, map_neg, map_ofNat] at h1
  exact h1

/-- Schwarz reflection for `riemannZeta₁`: `riemannZeta₁ (conj s) = conj (riemannZeta₁ s)`. -/
theorem riemannZeta₁_conj (s : ℂ) : riemannZeta₁ (conj s) = conj (riemannZeta₁ s) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ conj (riemannZeta₁ (conj z))) Set.univ :=
    (TauCeti.differentiableOn_conj_conj differentiable_riemannZeta₁.differentiableOn).mono
      fun z _ ↦ ⟨conj z, Set.mem_univ _, Complex.conj_conj z⟩
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ conj (riemannZeta₁ (conj z))) Set.univ :=
    hdiff.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have heq :
      (fun z : ℂ ↦ conj (riemannZeta₁ (conj z))) =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hcz1 : conj z ≠ 1 := fun h ↦ hz1 (by simpa using congrArg conj h)
    have hz_re : 1 < (conj z).re := by simpa using hz
    have hL : riemannZeta (conj z) = conj (riemannZeta z) := by
      rw [← LSeries_one_eq_riemannZeta hz_re, ← LSeries_one_eq_riemannZeta hz]
      have hst := TauCeti.LSeries.LSeries_star (1 : ℕ → ℂ) z
      have h1star : star (1 : ℕ → ℂ) = 1 := by ext n; simp
      rw [h1star] at hst
      simpa [Complex.star_def] using hst
    have h1z : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have h1cz : riemannZeta₁ (conj z) = (conj z - 1) * riemannZeta (conj z) := by
      rw [riemannZeta_eq_inv_sub_mul hcz1]; field_simp [sub_ne_zero.mpr hcz1]
    rw [h1cz, hL, h1z, map_mul, map_sub, map_one, Complex.conj_conj, Complex.conj_conj]
  have h := h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) heq (Set.mem_univ s)
  simpa [Complex.conj_conj] using congrArg conj h

/-- Schwarz reflection for `riemannZeta` away from `s = 1`. -/
theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hcs : conj s ≠ 1 := fun h ↦ hs (by simpa using congrArg conj h)
  rw [riemannZeta_eq_inv_sub_mul hcs, riemannZeta_eq_inv_sub_mul hs,
    riemannZeta₁_conj s, map_mul, map_inv₀, map_sub, map_one]

/-- Schwarz reflection for `TauCeti.LFunctions.zetaEntireCompletion`. -/
theorem zetaEntireCompletion_conj (s : ℂ) :
    TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      conj (TauCeti.LFunctions.zetaEntireCompletion s) := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ conj (ξ (conj z))) Set.univ :=
    (TauCeti.differentiableOn_conj_conj
      TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn).mono
      fun z _ ↦ ⟨conj z, Set.mem_univ _, Complex.conj_conj z⟩
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ conj (ξ (conj z))) Set.univ :=
    hdiff.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ ξ Set.univ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd
      isOpen_univ
  have heq : (fun z : ℂ ↦ conj (ξ (conj z))) =ᶠ[𝓝 (2 : ℂ)] ξ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hcz0 : conj z ≠ 0 := fun h ↦ hz0 (by simpa using congrArg conj h)
    have hcz1 : conj z ≠ 1 := fun h ↦ hz1 (by simpa using congrArg conj h)
    have hform : ∀ w : ℂ, 0 < w.re → w ≠ 0 → w ≠ 1 →
        ξ w = w * Gammaℝ w * riemannZeta₁ w := by
      intro w hw hw0 hw1
      dsimp only [ξ]
      rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hw0 hw1]
      have hΓ := riemannZeta_def_of_ne_zero hw0
      rw [riemannZeta_eq_inv_sub_mul hw1] at hΓ
      have hGne : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos hw
      have hΛ : completedRiemannZeta w = (w - 1)⁻¹ * riemannZeta₁ w * Gammaℝ w := by
        have := congrArg (· * Gammaℝ w) hΓ
        simpa [div_mul_cancel₀ _ hGne] using this.symm
      rw [hΛ]
      field_simp [sub_ne_zero.mpr hw1]
    have hcz_re : 0 < (conj z).re := by simp; linarith
    rw [hform (conj z) hcz_re hcz0 hcz1, hform z (by linarith) hz0 hz1,
      Gammaℝ_conj, riemannZeta₁_conj]
    simp only [map_mul, Complex.conj_conj]
  have h := h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) heq (Set.mem_univ s)
  simpa [Complex.conj_conj] using congrArg conj h

/-- For `w` with `0 < w.re`, `|w.im| * (π / 2 - |w.arg|) ≤ (π / 2) * w.re`. -/
lemma abs_im_mul_pi_div_two_sub_abs_arg_le {w : ℂ} (hw : 0 < w.re) :
    |w.im| * (π / 2 - |w.arg|) ≤ (π / 2) * w.re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| ≤ π / 2 := abs_arg_le_pi_div_two_of_re_pos hw
  have hθ0 : 0 ≤ π / 2 - |w.arg| := by linarith
  have hθ1 : π / 2 - |w.arg| ≤ π / 2 := by linarith [abs_nonneg w.arg]
  have hsin := Real.mul_le_sin hθ0 hθ1
  rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hw0] at hsin
  have hle : π / 2 - |w.arg| ≤ (π / 2) * (w.re / ‖w‖) := by
    have hpi : 0 < π / 2 := half_pos Real.pi_pos
    have h1 := mul_le_mul_of_nonneg_left hsin hpi.le
    have h2 : (π / 2) * (2 / π * (π / 2 - |w.arg|)) = π / 2 - |w.arg| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  calc |w.im| * (π / 2 - |w.arg|)
      ≤ |w.im| * ((π / 2) * (w.re / ‖w‖)) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = (π / 2) * w.re * (|w.im| / ‖w‖) := by ring
    _ ≤ (π / 2) * w.re * 1 := by
        refine mul_le_mul_of_nonneg_left ((div_le_one hnw).mpr him) (by positivity)
    _ = (π / 2) * w.re := mul_one _

/-- Explicit polynomial bound for `ζ(s)` on `Re s ≥ -1 / 2`, `|Im s| ≥ 2`:
`‖riemannZeta s‖ ≤ 200 * (|s.im| + 2) ^ 2`. -/
theorem norm_riemannZeta_le_of_neg_half_le_re {s : ℂ}
    (hre : -(1 / 2 : ℝ) ≤ s.re) (him : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 200 * (|s.im| + 2) ^ 2 := by
  have hhalf_case : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ 3 * (|z.im| + 2) := by
    intro z hz hzim
    rcases le_total 2 z.re with hz2 | hz2
    · exact (norm_riemannZeta_le_two_of_two_le_re hz2).trans (by linarith)
    · have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hzim; norm_num at hzim
      refine (norm_riemannZeta_le_of_re_pos (by linarith) hz1).trans ?_
      have h1 : 2 ≤ ‖z - 1‖ := by
        have h2 : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
        exact hzim.trans h2
      have hinv : ‖z - 1‖⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h1
      have hnz : ‖z‖ ≤ |z.im| + 2 := by
        have hre_abs : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz2⟩
        exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
      have hdiv : ‖z‖ / z.re ≤ 2 * (|z.im| + 2) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg z.im]
      linarith
  rcases le_total (1 / 2 : ℝ) s.re with hs | hs
  · exact (hhalf_case s hs him).trans (by nlinarith [abs_nonneg s.im])
  · set w : ℂ := 1 - s
    have hw_re1 : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_re2 : w.re ≤ 3 / 2 := by simp [w]; linarith
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_im2 : 2 ≤ |w.im| := by linarith
    have hw_ne_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      rw [Complex.one_im] at this
      rw [this, abs_zero] at hw_im2
      linarith
    have hfe := riemannZeta_one_sub hw_ne_neg hw_ne_one
    have h1w : 1 - w = s := by simp [w]
    rw [h1w] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h2pi : ‖(2 * (π : ℂ)) ^ (-w)‖ ≤ 1 := by
      have hpos : (0 : ℝ) < 2 * π := by positivity
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
      simp; linarith
    have hcos : ‖Complex.cos (π * w / 2)‖ ≤ Real.exp (π * |w.im| / 2) := by
      rw [Complex.cos]
      have h1 : ‖Complex.exp (π * w / 2 * I)‖ = Real.exp (-(π * w.im / 2)) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
      have h2' : ‖Complex.exp (-(π * w / 2) * I)‖ = Real.exp (π * w.im / 2) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
      calc ‖(Complex.exp (π * w / 2 * I) + Complex.exp (-(π * w / 2) * I)) / 2‖
          ≤ (‖Complex.exp (π * w / 2 * I)‖ + ‖Complex.exp (-(π * w / 2) * I)‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ = (Real.exp (-(π * w.im / 2)) + Real.exp (π * w.im / 2)) / 2 := by rw [h1, h2']
        _ ≤ (Real.exp (π * |w.im| / 2) + Real.exp (π * |w.im| / 2)) / 2 := by
            gcongr
            · nlinarith [neg_le_abs w.im, Real.pi_pos]
            · nlinarith [le_abs_self w.im, Real.pi_pos]
        _ = Real.exp (π * |w.im| / 2) := by ring
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re1; norm_num at hw_re1
    have hnw_lo : 2 ≤ ‖w‖ := hw_im2.trans (Complex.abs_im_le_norm w)
    have hnw_hi : ‖w‖ ≤ |s.im| + 2 := by
      have hre_abs : |w.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hw_re2⟩
      exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
    have hGcos : ‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖ ≤ 30 * (|s.im| + 2) := by
      have harg : |w.arg| ≤ π - π / 2 := by
        have := abs_arg_le_pi_div_two_of_re_pos (by linarith : 0 < w.re); linarith
      have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
        (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg hw0
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
      have hGpos : 0 < ‖Complex.Gamma w‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
      have hlogG : Real.log ‖Complex.Gamma w‖ ≤
          Real.log (|s.im| + 2) - w.im * w.arg - w.re + 2 := by
        have hupper := (abs_le.mp hst).2
        have h1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ Real.log (|s.im| + 2) := by
          have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg (by linarith)
          calc (w.re - 1 / 2) * Real.log ‖w‖
              ≤ 1 * Real.log ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) hlog_nn
            _ = Real.log ‖w‖ := one_mul _
            _ ≤ Real.log (|s.im| + 2) := Real.log_le_log (by linarith) hnw_hi
        have h2div : 2 / ‖w‖ ≤ 1 := (div_le_one (by linarith)).mpr hnw_lo
        have hlog2pi : Real.log (2 * π) / 2 ≤ 1 := by
          have : 2 * π ≤ Real.exp 2 := by
            have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.pi_lt_d2]
          have := Real.log_le_log (by positivity) this
          rw [Real.log_exp] at this; linarith
        linarith
      have him_arg : w.im * w.arg = |w.im| * |w.arg| := by
        rcases le_total 0 w.im with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
        · rw [abs_of_nonpos h, abs_of_nonpos (by
            rcases eq_or_lt_of_le h with h0 | hlt
            · exact (Complex.arg_eq_zero_iff.mpr ⟨by linarith, h0⟩).le
            · exact (Complex.arg_neg_iff.mpr hlt).le)]
          ring
      have hcancel : π * |w.im| / 2 - w.im * w.arg - w.re ≤ 1 := by
        rw [him_arg]
        have hstep := abs_im_mul_pi_div_two_sub_abs_arg_le (by linarith : 0 < w.re)
        have : π * |w.im| / 2 - |w.im| * |w.arg| = |w.im| * (π / 2 - |w.arg|) := by ring
        rw [this]
        nlinarith [Real.pi_lt_d2]
      have hG_le : ‖Complex.Gamma w‖ ≤
          (|s.im| + 2) * Real.exp (-w.im * w.arg - w.re + 2) := by
        rw [← Real.exp_log hGpos]
        calc Real.exp (Real.log ‖Complex.Gamma w‖)
            ≤ Real.exp (Real.log (|s.im| + 2) + (-w.im * w.arg - w.re + 2)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (|s.im| + 2) * Real.exp (-w.im * w.arg - w.re + 2) := by
              rw [Real.exp_add, Real.exp_log (by positivity)]
      have hexp3 : Real.exp 3 ≤ 30 := by
        have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have he0 : 0 < Real.exp 1 := Real.exp_pos 1
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [h3]
        have h2 : Real.exp 1 * Real.exp 1 < 7.4 := by nlinarith
        nlinarith
      calc ‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖
          ≤ ((|s.im| + 2) * Real.exp (-w.im * w.arg - w.re + 2)) * Real.exp (π * |w.im| / 2) :=
            mul_le_mul hG_le hcos (norm_nonneg _) (by positivity)
        _ = (|s.im| + 2) * Real.exp (π * |w.im| / 2 - w.im * w.arg - w.re + 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (|s.im| + 2) * Real.exp 3 := by gcongr; linarith
        _ ≤ 30 * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
    have hζw : ‖riemannZeta w‖ ≤ 3 * (|s.im| + 2) := by
      simpa [hw_im] using hhalf_case w hw_re1 hw_im2
    rw [h2]
    have hprod : 2 * ‖(2 * (π : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
        ‖Complex.cos (π * w / 2)‖ * ‖riemannZeta w‖ =
        2 * ‖(2 * (π : ℂ)) ^ (-w)‖ *
          (‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖) *
          ‖riemannZeta w‖ := by ring
    rw [hprod]
    calc 2 * ‖(2 * (π : ℂ)) ^ (-w)‖ *
          (‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖) *
          ‖riemannZeta w‖
        ≤ 2 * 1 * (30 * (|s.im| + 2)) * (3 * (|s.im| + 2)) := by
          gcongr
      _ = 180 * (|s.im| + 2) ^ 2 := by ring
      _ ≤ 200 * (|s.im| + 2) ^ 2 := by nlinarith [abs_nonneg s.im]

/-- Identity `‖Complex.tan (3 * π / 4 + y * I)‖ = 1` for every real `y`. -/
lemma norm_tan_three_pi_div_four_add_mul_I (y : ℝ) :
    ‖Complex.tan ((3 * π / 4 : ℝ) + (y : ℂ) * I)‖ = 1 := by
  set z : ℂ := ((3 * π / 4 : ℝ) : ℂ) + (y : ℂ) * I
  have hcos : Complex.cos z =
      ((Real.cos (3 * π / 4) * Real.cosh y : ℝ) : ℂ) -
        ((Real.sin (3 * π / 4) * Real.sinh y : ℝ) : ℂ) * I := by
    simp only [z, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.ofReal_mul]
    ring
  have hsin : Complex.sin z =
      ((Real.sin (3 * π / 4) * Real.cosh y : ℝ) : ℂ) +
        ((Real.cos (3 * π / 4) * Real.sinh y : ℝ) : ℂ) * I := by
    simp only [z, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.ofReal_mul]
    ring
  have hc34 : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs34 : Real.sin (3 * π / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hns_cos : Complex.normSq (Complex.cos z) =
      (Real.cosh y ^ 2 + Real.sinh y ^ 2) / 2 := by
    rw [hcos, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, sub_self, zero_sub, hc34, hs34]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hns_sin : Complex.normSq (Complex.sin z) =
      (Real.cosh y ^ 2 + Real.sinh y ^ 2) / 2 := by
    rw [hsin, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, hc34, hs34]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos : 0 < Complex.normSq (Complex.cos z) := by
    rw [hns_cos]
    have hch := Real.cosh_pos y
    nlinarith [sq_nonneg (Real.sinh y)]
  rw [Complex.tan_eq_sin_div_cos, norm_div, Complex.norm_def, Complex.norm_def,
    hns_sin, ← hns_cos, div_self (Real.sqrt_pos.mpr hpos).ne']

/-- Explicit bound on `‖logDeriv riemannZeta (-1 / 2 + t * I)‖` for every real `t`:
`‖logDeriv riemannZeta (-1 / 2 + t * I)‖ ≤ Real.log (|t| + 2) + 28`. -/
theorem norm_logDeriv_riemannZeta_neg_half (t : ℝ) :
    ‖logDeriv riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.log (|t| + 2) + 28 := by
  set s : ℂ := (3 / 2 : ℂ) - (t : ℂ) * I
  have hs_re : s.re = 3 / 2 := by simp [s]
  have hs_im : s.im = -t := by simp [s]
  have hs_int : ∀ n : ℤ, s ≠ n := fun n h ↦ by
    have := congrArg Complex.re h
    rw [hs_re, Complex.intCast_re] at this
    have : (3 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (n : ℝ))
    omega
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hfe := logDeriv_riemannZeta_one_sub hs_int hζs
  have h1s : 1 - s = -(1 / 2 : ℂ) + (t : ℂ) * I := by simp [s]; ring
  rw [h1s] at hfe
  have heq : logDeriv riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I) =
      -logDeriv riemannZeta s + Complex.log (2 * π) - Complex.digamma s +
        (π / 2 : ℂ) * Complex.tan (π * s / 2) := by
    linear_combination hfe
  rw [heq]
  have hterm1 : ‖-logDeriv riemannZeta s‖ ≤ 20 := by
    rw [norm_neg, logDeriv_apply]
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (by linarith : 1 < s.re)
    have hnegL : deriv riemannZeta s / riemannZeta s =
        -LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
      rw [hL]; ring
    rw [hnegL, norm_neg, LSeries]
    have hsumm_dom : Summable (fun n : ℕ ↦ 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
    have hterm_le : ∀ n : ℕ,
        ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ ≤
        4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · rw [LSeries.norm_term_eq]
        simp only [hn, ↓reduceIte, hs_re, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hn0 : (0 : ℝ) < n := by linarith
        have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log
        have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
          rw [Real.log_rpow hn0] at h1
          linarith
        calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)
            ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_right (hΛ.trans hlog_le) (by positivity)
          _ = 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
              rw [mul_div_assoc, ← Real.rpow_sub hn0,
                show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hn0.le]
    have hsumm_norm : Summable (fun n : ℕ ↦
        ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
      hsumm_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine (hsumm_norm.tsum_le_tsum hterm_le hsumm_dom).trans ?_
    rw [tsum_mul_left]
    have hz54 : ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤ 5 := by
      have hhas := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (s := 5 / 4) (by norm_num)
      have heq_sum :
          (∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) = (riemannZeta (5 / 4 : ℝ)).re := by
        rw [← hhas.tsum_eq]
        congr 1 with n
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
      rw [heq_sum]
      refine (Complex.re_le_norm _).trans ?_
      have hne : ((5 / 4 : ℝ) : ℂ) ≠ 1 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      have hb := norm_riemannZeta_le_of_re_pos (s := ((5 / 4 : ℝ) : ℂ)) (by norm_num) hne
      have h1 : ‖((5 / 4 : ℝ) : ℂ) - 1‖ = 1 / 4 := by
        rw [show ((5 / 4 : ℝ) : ℂ) - 1 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real]
        norm_num
      have h2 : ‖((5 / 4 : ℝ) : ℂ)‖ = 5 / 4 := by rw [Complex.norm_real]; norm_num
      rw [h1, h2] at hb
      norm_num at hb
      simpa using hb
    linarith
  have hterm2 : ‖Complex.log (2 * (π : ℂ))‖ ≤ 2 := by
    have hpos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log hpos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have : 2 * π ≤ Real.exp 2 := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.pi_lt_d2]
    exact (Real.log_le_iff_le_exp hpos).mpr this
  have hterm3 : ‖Complex.digamma s‖ ≤ Real.log (|t| + 2) + 4 := by
    have harg : |s.arg| ≤ π - π / 2 := by
      have := abs_arg_le_pi_div_two_of_re_pos (by linarith : 0 < s.re); linarith
    have hdig := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
      (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hdig
    have hns_lo : (3 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.re_le_norm s; linarith
    have hns_hi : ‖s‖ ≤ |t| + 2 := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hs_re, hs_im, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at this
      linarith
    have hlog_norm : ‖Complex.log s‖ ≤ Real.log (|t| + 2) + π / 2 := by
      have h1 : ‖Complex.log s‖ ≤ |Real.log ‖s‖| + |s.arg| := by
        simpa [Complex.log_re, Complex.log_im] using
          Complex.norm_le_abs_re_add_abs_im (Complex.log s)
      have hlog_nn : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
      rw [abs_of_nonneg hlog_nn] at h1
      have hlog_le : Real.log ‖s‖ ≤ Real.log (|t| + 2) := Real.log_le_log (by linarith) hns_hi
      have harg2 := abs_arg_le_pi_div_two_of_re_pos (by linarith : 0 < s.re)
      linarith
    have hinv_le : ‖(2 * s)⁻¹‖ ≤ 1 / 3 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2div : 2 / ‖s‖ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    set d : ℂ := Complex.digamma s - Complex.log s + (2 * s)⁻¹
    have htri : ‖Complex.digamma s‖ ≤ ‖d‖ + ‖Complex.log s‖ + ‖(2 * s)⁻¹‖ := by
      have hrew : Complex.digamma s = d + Complex.log s + (-(2 * s)⁻¹) := by
        simp only [d]; ring
      calc ‖Complex.digamma s‖
          ≤ ‖d + Complex.log s‖ + ‖-(2 * s)⁻¹‖ := by
            conv_lhs => rw [hrew]
            exact norm_add_le _ _
        _ ≤ ‖d‖ + ‖Complex.log s‖ + ‖(2 * s)⁻¹‖ := by
            rw [norm_neg]; gcongr; exact norm_add_le _ _
    linarith [Real.pi_lt_d2]
  have hterm4 : ‖(π / 2 : ℂ) * Complex.tan (π * s / 2)‖ ≤ 2 := by
    rw [norm_mul, show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (half_pos Real.pi_pos).le]
    have harg : (π : ℂ) * s / 2 =
        ((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I := by
      simp only [s]; push_cast; ring
    rw [harg, norm_tan_three_pi_div_four_add_mul_I, mul_one]
    linarith [Real.pi_lt_d2]
  calc ‖-logDeriv riemannZeta s + Complex.log (2 * π) - Complex.digamma s +
        (π / 2 : ℂ) * Complex.tan (π * s / 2)‖
      ≤ ‖-logDeriv riemannZeta s + Complex.log (2 * π) - Complex.digamma s‖ +
        ‖(π / 2 : ℂ) * Complex.tan (π * s / 2)‖ := norm_add_le _ _
    _ ≤ (‖-logDeriv riemannZeta s + Complex.log (2 * π)‖ + ‖Complex.digamma s‖) +
        ‖(π / 2 : ℂ) * Complex.tan (π * s / 2)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((‖-logDeriv riemannZeta s‖ + ‖Complex.log (2 * π)‖) + ‖Complex.digamma s‖) +
        ‖(π / 2 : ℂ) * Complex.tan (π * s / 2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ Real.log (|t| + 2) + 28 := by linarith

end ReflectionAndVerticalBounds

end ExplicitPrimeAbundancy
