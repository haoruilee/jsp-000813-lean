module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

/-!
# Cesàro-1 (Once-Integrated) Perron Formula

This module develops the Cesàro-1 (once-integrated) Perron formula for absolutely convergent
Dirichlet series, together with its vertical-line truncation estimate and a bounded-coefficient
unsmoothing inequality (Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*,
GSM 163, Ch. II.5; Titchmarsh, *The Theory of the Riemann Zeta-Function*, Ch. III).

Integrating the standard Perron kernel `x ^ s / s` once in `x` introduces the second denominator
factor `s + 1`, yielding the absolutely integrable kernel
`cesaroPerronIntegrand x c t = x ^ (c + i t + 1) / ((c + i t) * (c + i t + 1))`.
Its partial-fraction decomposition
`y ^ (s + 1) / (s * (s + 1)) = y * (y ^ s / s) - y ^ (s + 1) / (s + 1)`
evaluates the kernel directly from the truncated Perron step limit at abscissas `c` and `c + 1`.
Absolute `L¹` integrability on the full vertical line `Re s = c` then justifies termwise
integration of any absolutely convergent `L`-series and gives an elementary `O(x ^ (c + 1) / T)`
truncation error.

## Main declarations

- `AnalyticNumberTheory.cesaroPerronIntegrand`: the kernel
  `x ^ (c + i t + 1) / ((c + i t) * (c + i t + 1))` on the vertical line `Re s = c`.
- `AnalyticNumberTheory.cesaroPerron_kernel`: exact evaluation
  `(2 π)⁻¹ ∫_{-∞}^∞ cesaroPerronIntegrand y c t dt = max (y - 1) 0` for `0 < y`, `0 < c`.
- `AnalyticNumberTheory.cesaroPerron_LSeries`: the Cesàro-1 Perron formula expressing
  `∑_{1 ≤ n ≤ x} a n * (x - n)` as `(2 π)⁻¹ ∫_{-∞}^∞ L(a, c + i t) * cesaroPerronIntegrand x c t`.
- `AnalyticNumberTheory.norm_cesaroPerron_tail_le`: truncation error bound
  `(x ^ (c + 1) / (π * T)) * ∑' n, ‖LSeries.term a c n‖` for truncating to `[-T, T]`.
- `AnalyticNumberTheory.norm_sum_sub_cesaroDiff_le_of_bound` and
  `AnalyticNumberTheory.norm_sum_sub_cesaroDiff_le`: finite-difference unsmoothing inequalities
  recovering `∑_{1 ≤ n ≤ x} a n` from `(I(x + h) - I(x)) / h`.
-/

public section

namespace AnalyticNumberTheory

open Complex Filter MeasureTheory Topology
open scoped ENNReal Real

/-! ### The Cesàro-1 Perron Integrand -/

/-- The Cesàro-1 (once-integrated) Perron integrand
`x ^ (s + 1) / (s * (s + 1))` evaluated on the vertical line `s = c + i t`. -/
noncomputable def cesaroPerronIntegrand (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + t * Complex.I + 1) /
    (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1))

/-- Defining equation of `cesaroPerronIntegrand`. -/
theorem cesaroPerronIntegrand_def (x c t : ℝ) :
    cesaroPerronIntegrand x c t =
      (x : ℂ) ^ ((c : ℂ) + t * Complex.I + 1) /
        (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1)) :=
  (rfl)

/-- The Cesàro-1 Perron integrand vanishes at `x = 0`. -/
@[simp]
theorem cesaroPerronIntegrand_zero (c t : ℝ) : cesaroPerronIntegrand 0 c t = 0 := by
  rw [cesaroPerronIntegrand_def, Complex.ofReal_zero]
  by_cases h : (c : ℂ) + t * Complex.I + 1 = 0
  · rw [h, mul_zero, div_zero]
  · rw [Complex.zero_cpow h, zero_div]

private lemma ofReal_add_mul_I_ne_zero_of_ne {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    (a : ℂ) + t * Complex.I ≠ 0 := fun h ↦
  ha (by simpa using congrArg Complex.re h)

private lemma cesaroPerronIntegrand_eq_sub_perronIntegrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c)
    (t : ℝ) :
    cesaroPerronIntegrand y c t =
      (y : ℂ) * TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand y (c + 1) t := by
  have hs : (c : ℂ) + t * Complex.I ≠ 0 := ofReal_add_mul_I_ne_zero_of_ne hc.ne' t
  have hs1 : (c : ℂ) + t * Complex.I + 1 ≠ 0 := by
    have h := ofReal_add_mul_I_ne_zero_of_ne (by linarith : c + 1 ≠ 0) t
    convert h using 1
    push_cast
    ring
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpow : (y : ℂ) ^ ((c : ℂ) + t * Complex.I + 1) =
      (y : ℂ) * (y : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
    rw [Complex.cpow_add _ _ hy0, Complex.cpow_one, mul_comm]
  have hshift : ((c + 1 : ℝ) : ℂ) + t * Complex.I = (c : ℂ) + t * Complex.I + 1 := by
    push_cast
    ring
  rw [cesaroPerronIntegrand_def, TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def,
    hshift, hpow]
  field_simp [hs, hs1]
  ring

/-- Exact modulus of `cesaroPerronIntegrand` for `0 < x`. -/
theorem norm_cesaroPerronIntegrand {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖cesaroPerronIntegrand x c t‖ =
      x ^ (c + 1) / (Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2)) := by
  have hre : ((c : ℂ) + t * Complex.I + 1).re = c + 1 := by simp
  have hshift : (c : ℂ) + t * Complex.I + 1 = ((c + 1 : ℝ) : ℂ) + t * Complex.I := by
    push_cast
    ring
  rw [cesaroPerronIntegrand_def, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, hshift,
    Complex.norm_add_mul_I, Complex.norm_add_mul_I]

/-- Quadratic decay upper bound `‖cesaroPerronIntegrand x c t‖ ≤ x ^ (c + 1) / (c ^ 2 + t ^ 2)`. -/
theorem norm_cesaroPerronIntegrand_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (t : ℝ) :
    ‖cesaroPerronIntegrand x c t‖ ≤ x ^ (c + 1) / (c ^ 2 + t ^ 2) := by
  rw [norm_cesaroPerronIntegrand hx]
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hle : c ^ 2 + t ^ 2 ≤ (c + 1) ^ 2 + t ^ 2 := by nlinarith
  have hsq : c ^ 2 + t ^ 2 ≤
      Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
    calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
          (Real.mul_self_sqrt hpos.le).symm
      _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
          gcongr
  have hxpow : 0 ≤ x ^ (c + 1) := Real.rpow_nonneg hx.le _
  exact div_le_div_of_nonneg_left hxpow hpos hsq

/-- Inverse-square tail bound `‖cesaroPerronIntegrand x c t‖ ≤ x ^ (c + 1) / t ^ 2` for `t ≠ 0`. -/
theorem norm_cesaroPerronIntegrand_le_div_sq {x c t : ℝ} (hx : 0 < x) (hc : 0 < c) (ht : t ≠ 0) :
    ‖cesaroPerronIntegrand x c t‖ ≤ x ^ (c + 1) / t ^ 2 := by
  refine (norm_cesaroPerronIntegrand_le hx hc t).trans ?_
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) ht2 (by nlinarith)

/-- Continuity of `t ↦ cesaroPerronIntegrand x c t` along any vertical line `Re s = c > 0`. -/
theorem continuous_cesaroPerronIntegrand {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Continuous (cesaroPerronIntegrand x c) := by
  have hline : Continuous fun t : ℝ ↦ (c : ℂ) + t * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hline1 : Continuous fun t : ℝ ↦ (c : ℂ) + t * Complex.I + 1 :=
    hline.add continuous_const
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * Complex.I + 1) :=
    hline1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  refine hcpow.div (hline.mul hline1) fun t ↦ mul_ne_zero ?_ ?_
  · exact ofReal_add_mul_I_ne_zero_of_ne hc.ne' t
  · have h := ofReal_add_mul_I_ne_zero_of_ne (by linarith : c + 1 ≠ 0) t
    convert h using 1
    push_cast
    ring

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) := by
  have h0 : Integrable (fun t : ℝ ↦ (1 + (t / c) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hc.ne'
  refine (h0.const_mul (c ^ 2)⁻¹).congr (.of_forall fun t ↦ ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]

/-- Global `L¹` integrability of `cesaroPerronIntegrand x c` on `ℝ` for `0 < x`, `0 < c`. -/
theorem integrable_cesaroPerronIntegrand {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Integrable (cesaroPerronIntegrand x c) := by
  refine ((integrable_inv_sq_add_sq hc).const_mul (x ^ (c + 1))).mono'
    (continuous_cesaroPerronIntegrand hx hc).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  simpa [div_eq_mul_inv] using norm_cesaroPerronIntegrand_le hx hc t

/-- Interval integrability of `cesaroPerronIntegrand x c` on any bounded segment. -/
theorem intervalIntegrable_cesaroPerronIntegrand {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (a b : ℝ) :
    IntervalIntegrable (cesaroPerronIntegrand x c) volume a b :=
  (continuous_cesaroPerronIntegrand hx hc).intervalIntegrable a b

/-! ### Exact Evaluation of the Cesàro-1 Perron Kernel -/

/-- Exact evaluation of the Cesàro-1 Perron kernel: for `0 < y` and `0 < c`,
`(2 π)⁻¹ ∫_{-∞}^∞ y ^ (c + i t + 1) / ((c + i t) * (c + i t + 1)) dt` equals `y - 1` when
`1 ≤ y` and `0` otherwise. -/
theorem cesaroPerron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cesaroPerronIntegrand y c t =
      if 1 ≤ y then ((y - 1 : ℝ) : ℂ) else 0 := by
  have hint := integrable_cesaroPerronIntegrand hy hc
  have htend_int :
      Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, cesaroPerronIntegrand y c t)
        atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cesaroPerronIntegrand y c t)) :=
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hsplit : ∀ T : ℝ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, cesaroPerronIntegrand y c t =
        (y : ℂ) * TauCeti.truncatedPerronKernel y c T -
          TauCeti.truncatedPerronKernel y (c + 1) T := by
    intro T
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (y : ℂ) * TauCeti.perronIntegrand y c t)
        volume (-T) T :=
      (TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc.ne' (-T) T).const_mul (y : ℂ)
    have hi2 : IntervalIntegrable (TauCeti.perronIntegrand y (c + 1)) volume (-T) T :=
      TauCeti.intervalIntegrable_perronIntegrand hy.ne' (by linarith) (-T) T
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, cesaroPerronIntegrand y c t
        = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-T)..T,
              ((y : ℂ) * TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand y (c + 1) t) := by
          congr 1
          exact intervalIntegral.integral_congr fun t _ ↦
            cesaroPerronIntegrand_eq_sub_perronIntegrand hy hc t
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((y : ℂ) * (∫ t in (-T)..T, TauCeti.perronIntegrand y c t) -
              ∫ t in (-T)..T, TauCeti.perronIntegrand y (c + 1) t) := by
          rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      _ = (y : ℂ) * TauCeti.truncatedPerronKernel y c T -
            TauCeti.truncatedPerronKernel y (c + 1) T := by
          rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def]
          ring
  have htend_step :
      Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, cesaroPerronIntegrand y c t)
        atTop (𝓝 ((y : ℂ) * TauCeti.perronStep y - TauCeti.perronStep y)) := by
    simp_rw [hsplit]
    exact ((TauCeti.tendsto_truncatedPerronKernel hy hc).const_mul (y : ℂ)).sub
      (TauCeti.tendsto_truncatedPerronKernel hy (by linarith))
  rw [tendsto_nhds_unique htend_int htend_step]
  rcases lt_trichotomy y 1 with hlt | rfl | hgt
  · rw [TauCeti.perronStep_of_lt_one hlt]
    simp [not_le.mpr hlt]
  · rw [TauCeti.perronStep_one]
    simp
  · rw [TauCeti.perronStep_of_one_lt hgt]
    simp [hgt.le]

/-! ### Cesàro-1 Perron Formula for Absolutely Convergent Dirichlet Series -/

private lemma continuous_LSeries_term_line (a : ℕ → ℂ) (c : ℝ) (n : ℕ) :
    Continuous fun t : ℝ ↦ LSeries.term a ((c : ℂ) + t * Complex.I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  · have hline : Continuous fun t : ℝ ↦ (c : ℂ) + t * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [LSeries.term_of_ne_zero hn]
    refine continuous_const.div (hline.const_cpow (Or.inl hn0)) fun t h ↦ ?_
    exact hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1

private lemma term_mul_cesaroPerronIntegrand {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (a : ℕ → ℂ)
    {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t =
      a n * (n : ℂ) * cesaroPerronIntegrand (x / n) c t := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow_n : (n : ℂ) ^ ((c : ℂ) + t * Complex.I + 1) =
      (n : ℂ) ^ ((c : ℂ) + t * Complex.I) * (n : ℂ) := by
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
  rw [LSeries.term_of_ne_zero hn, cesaroPerronIntegrand_def, cesaroPerronIntegrand_def,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n),
    Complex.ofReal_natCast, hpow_n]
  have hs : (c : ℂ) + t * Complex.I ≠ 0 := ofReal_add_mul_I_ne_zero_of_ne hc.ne' t
  have hs1 : (c : ℂ) + t * Complex.I + 1 ≠ 0 := by
    have h := ofReal_add_mul_I_ne_zero_of_ne (by linarith : c + 1 ≠ 0) t
    convert h using 1
    push_cast
    ring
  have hpow_ne : (n : ℂ) ^ ((c : ℂ) + t * Complex.I) ≠ 0 := fun h ↦
    hnC ((Complex.cpow_eq_zero_iff _ _).mp h).1
  field_simp [hs, hs1, hnC, hpow_ne]

private lemma norm_LSeries_line_le {a : ℕ → ℂ} {c : ℝ} (hsum : LSeriesSummable a (c : ℂ)) (t : ℝ) :
    ‖LSeries a ((c : ℂ) + t * Complex.I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ := by
  have hle : ∀ n : ℕ, ‖LSeries.term a ((c : ℂ) + t * Complex.I) n‖ ≤ ‖LSeries.term a (c : ℂ) n‖ :=
    fun n ↦ LSeries.norm_term_le_of_re_le_re a (by simp) n
  have hsn : Summable fun n : ℕ ↦ ‖LSeries.term a ((c : ℂ) + t * Complex.I) n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum.norm
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hsum.norm)

/-- Global `L¹` integrability of `L(a, c + i t) * cesaroPerronIntegrand x c t` on `ℝ` whenever
`LSeriesSummable a c`, `0 < c`, and `0 < x`. -/
theorem integrable_LSeries_mul_cesaroPerronIntegrand {a : ℕ → ℂ} {c x : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hsum : LSeriesSummable a (c : ℂ)) :
    Integrable (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t) := by
  have hcont_L : Continuous fun t : ℝ ↦ LSeries a ((c : ℂ) + t * Complex.I) :=
    continuous_tsum (fun n ↦ continuous_LSeries_term_line a c n) hsum.norm
      (fun n t ↦ LSeries.norm_term_le_of_re_le_re a (by simp) n)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t) volume :=
    (hcont_L.mul (continuous_cesaroPerronIntegrand hx hc)).aestronglyMeasurable
  set S : ℝ := ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖
  refine ((integrable_inv_sq_add_sq hc).const_mul (S * x ^ (c + 1))).mono' hmeas (.of_forall ?_)
  intro t
  rw [norm_mul]
  calc ‖LSeries a ((c : ℂ) + t * Complex.I)‖ * ‖cesaroPerronIntegrand x c t‖
      ≤ S * (x ^ (c + 1) / (c ^ 2 + t ^ 2)) := by
        gcongr
        · exact norm_LSeries_line_le hsum t
        · exact norm_cesaroPerronIntegrand_le hx hc t
    _ = S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by ring

private lemma lintegral_norm_term_mul_cesaro_ne_top {a : ℕ → ℂ} {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hsum : LSeriesSummable a (c : ℂ)) :
    (∑' n : ℕ, ∫⁻ t : ℝ,
      ‖LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t‖ₑ) ≠ ∞ := by
  set I0 : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal (c ^ 2 + t ^ 2)⁻¹
  have hI0_lt : I0 < ∞ := by
    have hi := integrable_inv_sq_add_sq hc
    have hfin := hi.hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal (by positivity)]
  have hstep : ∀ n : ℕ,
      ∫⁻ t : ℝ, ‖LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t‖ₑ ≤
        ENNReal.ofReal (‖LSeries.term a (c : ℂ) n‖ * x ^ (c + 1)) * I0 := by
    intro n
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul]
    calc ‖LSeries.term a ((c : ℂ) + t * Complex.I) n‖ * ‖cesaroPerronIntegrand x c t‖
        ≤ ‖LSeries.term a (c : ℂ) n‖ * (x ^ (c + 1) / (c ^ 2 + t ^ 2)) := by
          gcongr
          · exact LSeries.norm_term_le_of_re_le_re a (by simp) n
          · exact norm_cesaroPerronIntegrand_le hx hc t
      _ = ‖LSeries.term a (c : ℂ) n‖ * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by ring
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hI0_lt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsum.norm.mul_right _)]
  exact ENNReal.ofReal_lt_top

/-- **Cesàro-1 (once-integrated) Perron formula** for an absolutely convergent Dirichlet series:
for `0 < c`, `0 < x`, and `LSeriesSummable a c`,
`∑_{1 ≤ n ≤ ⌊x⌋₊} a n * (x - n) = (2 π)⁻¹ ∫_{-∞}^∞ L(a, c + i t) * cesaroPerronIntegrand x c t`.
-/
theorem cesaroPerron_LSeries {a : ℕ → ℂ} {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hsum : LSeriesSummable a (c : ℂ)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t := by
  have hL : ∀ t : ℝ,
      LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t =
        ∑' n : ℕ, LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t :=
    fun t ↦ tsum_mul_right.symm
  have hinterchange :
      ∫ t : ℝ, LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t =
        ∑' n : ℕ, ∫ t : ℝ,
          LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t := by
    simp_rw [hL]
    exact MeasureTheory.integral_tsum
      (fun n ↦ ((continuous_LSeries_term_line a c n).mul
        (continuous_cesaroPerronIntegrand hx hc)).aestronglyMeasurable)
      (lintegral_norm_term_mul_cesaro_ne_top hc hx hsum)
  rw [hinterchange, ← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t =
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n * ((x - (n : ℝ) : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hratio : 0 < x / (n : ℝ) := div_pos hx hn_pos
      have hint_eq :
          ∫ t : ℝ, LSeries.term a ((c : ℂ) + t * Complex.I) n * cesaroPerronIntegrand x c t =
            (a n * (n : ℂ)) * ∫ t : ℝ, cesaroPerronIntegrand (x / n) c t := by
        rw [← MeasureTheory.integral_const_mul]
        exact integral_congr_ae (.of_forall fun t ↦ term_mul_cesaroPerronIntegrand hx hc a hn t)
      rw [hint_eq, mul_left_comm, cesaroPerron_kernel (x / n) c hratio hc]
      have hiff : 1 ≤ x / (n : ℝ) ↔ n ∈ Finset.Icc 1 ⌊x⌋₊ := by
        rw [one_le_div hn_pos, Finset.mem_Icc, Nat.le_floor_iff hx.le]
        exact ⟨fun h ↦ ⟨Nat.one_le_iff_ne_zero.mpr hn, h⟩, fun h ↦ h.2⟩
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · simp only [hiff.mpr hmem, hmem, ↓reduceIte, mul_assoc]
        congr 1
        have : ((n : ℝ) * (x / (n : ℝ) - 1) : ℝ) = x - (n : ℝ) := by
          field_simp [hn_pos.ne']
        exact_mod_cast this
      · simp only [mt hiff.mp hmem, hmem, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) fun n hn ↦ by simp [hn]]
  refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]

/-! ### Tail Truncation Bound -/

private lemma compl_Ioc_eq_Iic_union_Ioi (T : ℝ) :
    (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
  ext t
  simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
  constructor
  · intro h
    by_cases h1 : t ≤ -T
    · exact Or.inl h1
    · push Not at h1
      exact Or.inr (lt_of_not_ge fun h2 ↦ h ⟨h1, h2⟩)
  · rintro (h1 | h2) ⟨h3, h4⟩ <;> linarith

private lemma integrableOn_inv_sq_Ioi {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Ioi T) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg (hT.trans ht).le, Real.rpow_two]

private lemma integrableOn_inv_sq_Iic {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Iic (-T)) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Ici T) :=
    (integrableOn_inv_sq_Ioi hT).congr_set_ae Ioi_ae_eq_Ici.symm
  have hcomp : IntegrableOn (fun t : ℝ ↦ ((-t) ^ 2)⁻¹) (Set.Iic (-T)) := by
    simpa using h1.comp_neg
  exact hcomp.congr_fun (fun t _ ↦ by dsimp only; ring_nf) measurableSet_Iic

private lemma integral_inv_sq_compl_Ioc {T : ℝ} (hT : 0 < T) :
    ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, (t ^ 2)⁻¹ = 2 / T := by
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [Set.mem_Iic.mp ht1, Set.mem_Ioi.mp ht2]
  have hval_pos : ∫ t : ℝ in Set.Ioi T, (t ^ 2)⁻¹ = T⁻¹ := by
    have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT
    have hcongr : ∫ t : ℝ in Set.Ioi T, (t ^ 2)⁻¹ = ∫ t : ℝ in Set.Ioi T, t ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.rpow_neg (hT.trans ht).le, Real.rpow_two]
    rw [hcongr, h]
    norm_num
    rw [Real.rpow_neg_one]
  have hval_neg : ∫ t : ℝ in Set.Iic (-T), (t ^ 2)⁻¹ = T⁻¹ := by
    have h := integral_comp_neg_Iic (-T) (fun t : ℝ ↦ (t ^ 2)⁻¹)
    simp only [neg_neg, even_two.neg_pow] at h
    exact h.trans hval_pos
  rw [compl_Ioc_eq_Iic_union_Ioi T,
    setIntegral_union hdisj measurableSet_Ioi (integrableOn_inv_sq_Iic hT)
      (integrableOn_inv_sq_Ioi hT),
    hval_neg, hval_pos]
  ring

/-- **Tail truncation bound for the Cesàro-1 Perron integral**: truncating the full vertical line
integral at height `T > 0` incurs an error bounded by
`(x ^ (c + 1) / (π * T)) * ∑' n, ‖LSeries.term a c n‖`. -/
theorem norm_cesaroPerron_tail_le {a : ℕ → ℂ} {c x T : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hT : 0 < T) (hsum : LSeriesSummable a (c : ℂ)) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t)‖ ≤
      (x ^ (c + 1) / (Real.pi * T)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ := by
  set g : ℝ → ℂ := fun t ↦ LSeries a ((c : ℂ) + t * Complex.I) * cesaroPerronIntegrand x c t
  set S : ℝ := ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖
  have hg : Integrable g := integrable_LSeries_mul_cesaroPerronIntegrand hc hx hsum
  have hsub : (∫ t : ℝ, g t) - ∫ t in (-T)..T, g t = ∫ t in (Set.Ioc (-T) T)ᶜ, g t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hadd := MeasureTheory.integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hg
    linear_combination -hadd
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, g t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, g t)‖ ≤ _
  rw [← mul_sub, hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hint_sq : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ := by
    rw [compl_Ioc_eq_Iic_union_Ioi T]
    exact (integrableOn_inv_sq_Iic hT).union (integrableOn_inv_sq_Ioi hT)
  have htail_bound :
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖ ≤ (S * x ^ (c + 1)) * (2 / T) := by
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖
        ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, (S * x ^ (c + 1)) * (t ^ 2)⁻¹ := by
          refine setIntegral_mono_on hg.norm.integrableOn (hint_sq.const_mul _)
            measurableSet_Ioc.compl fun t ht ↦ ?_
          have ht_ne : t ≠ 0 := by
            intro h0
            subst h0
            exact ht ⟨by linarith, hT.le⟩
          rw [norm_mul]
          calc ‖LSeries a ((c : ℂ) + t * Complex.I)‖ * ‖cesaroPerronIntegrand x c t‖
              ≤ S * (x ^ (c + 1) / t ^ 2) := by
                gcongr
                · exact norm_LSeries_line_le hsum t
                · exact norm_cesaroPerronIntegrand_le_div_sq hx hc ht_ne
            _ = (S * x ^ (c + 1)) * (t ^ 2)⁻¹ := by ring
      _ = (S * x ^ (c + 1)) * (2 / T) := by
          rw [MeasureTheory.integral_const_mul, integral_inv_sq_compl_Ioc hT]
  calc (2 * Real.pi)⁻¹ * ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖
      ≤ (2 * Real.pi)⁻¹ * ((S * x ^ (c + 1)) * (2 / T)) := by gcongr
    _ = (x ^ (c + 1) / (Real.pi * T)) * S := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hT' : T ≠ 0 := hT.ne'
        field_simp [hpi, hT']

/-! ### Bounded-Coefficient Unsmoothing -/

/-- **Finite-difference unsmoothing for bounded coefficients**: if `‖a n‖ ≤ M` for all `n ≥ 1`,
then the forward difference `(I(x + h) - I(x)) / h` of the Cesàro-1 summatory function
`I(y) = ∑_{1 ≤ n ≤ y} a n * (y - n)` approximates `∑_{1 ≤ n ≤ x} a n` up to `M * (h + 1)`. -/
theorem norm_sum_sub_cesaroDiff_le_of_bound {a : ℕ → ℂ} {M x h : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M) (hx : 0 ≤ x) (hh : 0 < h) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
      ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ))) / (h : ℂ)‖ ≤
      M * (h + 1) := by
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub_set : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hsdiff : Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsplit :
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) +
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ) := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub_set]
    ring
  have hdiff_lo :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (h : ℂ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    ring
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hrew :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
        ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ))) / (h : ℂ) =
        -(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) / (h : ℂ) := by
    rw [hsplit]
    have : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) +
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (h : ℂ) +
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ) := by
      linear_combination hdiff_lo
    rw [this, add_div, mul_div_cancel_right₀ _ hhC]
    ring
  rw [hrew, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hsum_le :
      ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖ ≤
        ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * (M * h) := by
    calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (M * h) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ioc] at hn
          have hn1 : 1 ≤ n := by omega
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx).mp hn.1
          have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn.2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          exact mul_le_mul (ha n hn1) (by linarith) (by linarith) hM
      _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * (M * h) := by
          simp
  have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfl]
    have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
    have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖ / h
      ≤ (((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * (M * h)) / h := by gcongr
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * M := by
        field_simp [hh.ne']
    _ ≤ (h + 1) * M := by gcongr
    _ = M * (h + 1) := mul_comm _ _

/-- **Unit-bounded unsmoothing**: when `‖a n‖ ≤ 1` for all `n ≥ 1`, the Cesàro-1 forward difference
approximates the unweighted partial sum `∑_{1 ≤ n ≤ x} a n` within `h + 1`. -/
theorem norm_sum_sub_cesaroDiff_le {a : ℕ → ℂ} (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1)
    {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
      ((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ))) / (h : ℂ)‖ ≤
      h + 1 := by
  simpa using norm_sum_sub_cesaroDiff_le_of_bound zero_le_one ha hx hh

end AnalyticNumberTheory

end
