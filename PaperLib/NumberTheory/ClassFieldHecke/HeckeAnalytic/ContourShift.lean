/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Simple-Pole Vertical Contour Shifts and Gamma Vertical Bounds

This module provides a self-contained vertical contour shift theorem across a single simple pole
in a closed vertical strip `a ≤ Re s ≤ b`, together with quantitative vertical-line `L¹` bounds
for `‖Γ(σ + it)‖ * (|t| + 5) ^ m` and elementary factorial-to-`n ^ n` bounds.

## Main results

* `TauCeti.LFunctions.vertical_contour_shift_simple_pole`: Cauchy–Goursat vertical line shift
  across a single simple pole `s₀` with `a < Re s₀ < b`.
* `TauCeti.LFunctions.norm_Gamma_mul_pow_le_of_one_le_abs`: pointwise decay of
  `‖Γ(σ + it)‖ * (|t| + 5) ^ m` for `|t| ≥ 1` uniformly on `-1 / 2 ≤ σ ≤ 2`.
* `TauCeti.LFunctions.integrable_and_integral_norm_Gamma_mul_pow_le`: `L¹` integrability and
  explicit `32 * 6 ^ m * (m + 3)!` upper bound on vertical lines `Re s = σ` away from `0`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace TauCeti.LFunctions

/-! ### 1. Elementary Combinatorial Growth Bounds -/

theorem exp_linear_le_const_mul_pow_self (B : ℝ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → Real.exp (B * (n : ℝ)) ≤ C * ((n ^ n : ℕ) : ℝ) := by
  set M : ℝ := max (Real.exp B) 1
  have hM : 1 ≤ M := le_max_right _ _
  refine ⟨M ^ ⌈M⌉₊, by positivity, fun n hn ↦ ?_⟩
  rw [show Real.exp (B * (n : ℝ)) = (Real.exp B) ^ n by rw [← Real.exp_nat_mul]; ring_nf]
  have h1 : (Real.exp B) ^ n ≤ M ^ n := pow_le_pow_left₀ (Real.exp_pos B).le (le_max_left _ _) n
  refine h1.trans ?_
  rw [Nat.cast_pow]
  by_cases hle : n ≤ ⌈M⌉₊
  · have hMn : M ^ n ≤ M ^ ⌈M⌉₊ := pow_le_pow_right₀ hM hle
    have hnn : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (Nat.one_le_cast.mpr hn)
    nlinarith [pow_pos (lt_of_lt_of_le zero_lt_one hM) ⌈M⌉₊]
  · push Not at hle
    have hMn : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hle.le)
    have hpow : M ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hMn n
    have hM1 : (1 : ℝ) ≤ M ^ ⌈M⌉₊ := one_le_pow₀ hM
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) n]

theorem factorial_add_three_le (n : ℕ) (hn : 1 ≤ n) :
    ((n + 3).factorial : ℝ) ≤ 96 * ((n ^ n : ℕ) : ℝ) ^ 2 := by
  have hfac_n : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h3 : (n + 3) * (n + 2) * (n + 1) ≤ 24 * n ^ 3 := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (show n + 3 ≤ 4 * n by omega)
      (show n + 2 ≤ 3 * n by omega)) (show n + 1 ≤ 2 * n by omega)
    linarith [show 4 * n * (3 * n) * (2 * n) = 24 * n ^ 3 by ring]
  have hn3_pow : n ^ 3 ≤ 4 * n ^ n := by
    match n, hn with
    | 1, _ => norm_num
    | 2, _ => norm_num
    | k + 3, _ =>
      have hk : (k + 3) ^ 3 ≤ (k + 3) ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hnat : (n + 3).factorial ≤ 96 * (n ^ n) ^ 2 := by
    calc (n + 3).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
          simp [Nat.factorial_succ]; ring
      _ ≤ (24 * n ^ 3) * n ^ n := Nat.mul_le_mul h3 hfac_n
      _ ≤ (24 * (4 * n ^ n)) * n ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 hn3_pow)
      _ = 96 * (n ^ n) ^ 2 := by ring
  exact_mod_cast hnat

theorem factorial_two_mul_add_three_le (n : ℕ) (hn : 1 ≤ n) :
    ((2 * n + 3).factorial : ℝ) ≤ 480 * ((n ^ n : ℕ) : ℝ) ^ 4 := by
  have hfac2n : (2 * n).factorial ≤ (2 * n) ^ (2 * n) := Nat.factorial_le_pow (2 * n)
  have hstep :
      (2 * n + 3).factorial = (2 * n + 3) * (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
    simp [Nat.factorial_succ]; ring
  have hpoly : (2 * n + 3) * (2 * n + 2) * (2 * n + 1) ≤ 60 * n ^ 3 := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (show 2 * n + 3 ≤ 5 * n by omega)
      (show 2 * n + 2 ≤ 4 * n by omega)) (show 2 * n + 1 ≤ 3 * n by omega)
    linarith [show 5 * n * (4 * n) * (3 * n) = 60 * n ^ 3 by ring]
  have h2pow : (2 * n) ^ (2 * n) = 4 ^ n * (n ^ n) ^ 2 := by
    rw [mul_pow, pow_mul, show 2 ^ 2 = 4 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
  have h4n3 : 4 ^ n * n ^ 3 ≤ 8 * (n ^ n) ^ 2 := by
    match n, hn with
    | 1, _ => norm_num
    | 2, _ => norm_num
    | 3, _ => norm_num
    | 4, _ => norm_num
    | k + 5, _ =>
      have h4 : 4 ^ (k + 5) ≤ (k + 5) ^ (k + 5) := Nat.pow_le_pow_left (by omega) _
      have h3 : (k + 5) ^ 3 ≤ (k + 5) ^ (k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      have hm := Nat.mul_le_mul h4 h3
      have hsq : (k + 5) ^ (k + 5) * (k + 5) ^ (k + 5) = ((k + 5) ^ (k + 5)) ^ 2 := by ring
      omega
  have hnat : (2 * n + 3).factorial ≤ 480 * (n ^ n) ^ 4 := by
    calc (2 * n + 3).factorial
        = (2 * n + 3) * (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := hstep
      _ ≤ (60 * n ^ 3) * (4 ^ n * (n ^ n) ^ 2) := by
          rw [← h2pow]; exact Nat.mul_le_mul hpoly hfac2n
      _ = 60 * (4 ^ n * n ^ 3) * (n ^ n) ^ 2 := by ring
      _ ≤ 60 * (8 * (n ^ n) ^ 2) * (n ^ n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 60 h4n3)
      _ = 480 * (n ^ n) ^ 4 := by ring
  exact_mod_cast hnat

/-! ### 2. Simple-Pole Vertical Contour Shift -/

private lemma integral_sub_inv_vertical (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (y₀ : ℝ) :
    Integrable (fun t : ℝ ↦
        (((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ - ((c : ℂ) + (t : ℂ) * I)⁻¹)) ∧
    ∫ t : ℝ, (((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ - ((c : ℂ) + (t : ℂ) * I)⁻¹) =
      ((if 0 < a then (Real.pi : ℂ) else -(Real.pi : ℂ)) -
        (if 0 < c then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
  let f : ℝ → ℂ := fun t ↦ ((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ - ((c : ℂ) + (t : ℂ) * I)⁻¹
  have hne1 (t : ℝ) : (a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I ≠ 0 := fun h ↦
    ha (by simpa using congrArg Complex.re h)
  have hne2 (t : ℝ) : (c : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦
    hc (by simpa using congrArg Complex.re h)
  have hcont : Continuous f :=
    ((continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).mul continuous_const)).inv₀ hne1).sub
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne2)
  have hfac (t : ℝ) : f t =
      (((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I) /
        (((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I)) := by
    dsimp only [f]
    rw [inv_sub_inv (hne1 t) (hne2 t)]
    congr 1; push_cast; ring
  have hint : Integrable f := by
    set R : ℝ := max (|y₀| + 1) 1
    set K : ℝ := ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖ *
      max (4 / (|a| * |c|) * (1 + (2 * R) ^ 2)) 8
    refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [hfac t, norm_div, norm_mul]
    have hnorm1_a : |a| ≤ ‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)
    have hnorm2_c : |c| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
    have hnorm1_t : |t - y₀| ≤ ‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)
    have hnorm2_t : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
    have hden_pos : 0 < ‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖ :=
      mul_pos (lt_of_lt_of_le (abs_pos.mpr ha) hnorm1_a) (lt_of_lt_of_le (abs_pos.mpr hc) hnorm2_c)
    by_cases hbig : 2 * R ≤ |t|
    · have hty : |t| / 2 ≤ |t - y₀| := by
        have hy : |y₀| ≤ |t| / 2 := by linarith [le_max_left (|y₀| + 1) 1]
        have htri := abs_sub_abs_le_abs_sub t y₀
        linarith
      have ht1 : 1 ≤ |t| := by linarith [le_max_right (|y₀| + 1) 1]
      have hden_ge : (1 + t ^ 2) / 8 ≤
          ‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have h1 : |t| ^ 2 / 2 ≤
            ‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖ := by
          have := mul_le_mul (hty.trans hnorm1_t) hnorm2_t (abs_nonneg t) (by positivity)
          linarith [sq_abs t]
        have h2 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs t]
        linarith
      rw [div_le_iff₀ hden_pos]
      have h8 : 8 ≤ max (4 / (|a| * |c|) * (1 + (2 * R) ^ 2)) 8 := le_max_right _ _
      have hK_ge : 8 * ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖ ≤ K := by
        dsimp only [K]; nlinarith [norm_nonneg (((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I)]
      calc ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖
          = (8 * ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖) * (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) / 8) := by
            field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
        _ ≤ K * (1 + t ^ 2)⁻¹ *
              (‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖) := by gcongr
    · push Not at hbig
      have hden_ge : |a| * |c| ≤
          ‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖ :=
        mul_le_mul hnorm1_a hnorm2_c (abs_nonneg c) (norm_nonneg _)
      have htsq : 1 + t ^ 2 ≤ 1 + (2 * R) ^ 2 := by
        have : t ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
        linarith
      have hM : 4 / (|a| * |c|) * (1 + (2 * R) ^ 2) ≤
          max (4 / (|a| * |c|) * (1 + (2 * R) ^ 2)) 8 := le_max_left _ _
      have hac_pos : 0 < |a| * |c| := mul_pos (abs_pos.mpr ha) (abs_pos.mpr hc)
      have hK_ge : (1 + t ^ 2) / (|a| * |c|) * ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖ ≤ K := by
        dsimp only [K]
        have h1 : (1 + t ^ 2) / (|a| * |c|) ≤ 4 / (|a| * |c|) * (1 + (2 * R) ^ 2) := by
          rw [show 4 / (|a| * |c|) * (1 + (2 * R) ^ 2) =
            (4 * (1 + (2 * R) ^ 2)) / (|a| * |c|) by ring]
          exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (2 * R)]) hac_pos.le
        nlinarith [norm_nonneg (((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I)]
      rw [div_le_iff₀ hden_pos]
      calc ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖
          = ((1 + t ^ 2) / (|a| * |c|) * ‖((c - a : ℝ) : ℂ) + (y₀ : ℂ) * I‖) *
              (1 + t ^ 2)⁻¹ * (|a| * |c|) := by
            field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity, hac_pos.ne']
        _ ≤ K * (1 + t ^ 2)⁻¹ *
              (‖(a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I‖) := by gcongr
  refine ⟨hint, ?_⟩
  have hlim_int : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, f t) atTop (𝓝 (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hsingle (d y : ℝ) (hd : d ≠ 0) :
      Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, ((d : ℂ) + ((t - y : ℝ) : ℂ) * I)⁻¹) atTop
        (𝓝 (if 0 < d then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hrew (t : ℝ) : ((d : ℂ) + ((t - y : ℝ) : ℂ) * I)⁻¹ =
        ((d / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) -
          (((t - y) / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) * I := by
      rw [Complex.inv_def, Complex.normSq_apply]
      apply Complex.ext
      · simp [sq, div_eq_mul_inv]
      · simp [sq, div_eq_mul_inv]; ring
    have hre_int (T : ℝ) :
        ∫ t in (-T)..T, d / (d ^ 2 + (t - y) ^ 2) =
          Real.arctan ((T - y) / d) - Real.arctan ((-T - y) / d) := by
      have hcont : Continuous fun t : ℝ ↦ d / (d ^ 2 + (t - y) ^ 2) :=
        continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun x ↦ (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne'
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ Real.arctan ((x - y) / d)) (fun t _ ↦ ?_)
        (hcont.intervalIntegrable _ _)
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - y) / d) (1 / d) t := by
        simpa using ((hasDerivAt_id t).sub_const y).div_const d
      have h2 := (Real.hasDerivAt_arctan ((t - y) / d)).comp t h1
      refine h2.congr_deriv ?_
      have hden : d ^ 2 + (t - y) ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne'
      field_simp [hd, hden]
    have him_int (T : ℝ) :
        ∫ t in (-T)..T, (t - y) / (d ^ 2 + (t - y) ^ 2) =
          Real.log (d ^ 2 + (T - y) ^ 2) / 2 - Real.log (d ^ 2 + (-T - y) ^ 2) / 2 := by
      have hcont : Continuous fun t : ℝ ↦ (t - y) / (d ^ 2 + (t - y) ^ 2) :=
        (continuous_id.sub continuous_const).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun x ↦ (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne'
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ Real.log (d ^ 2 + (x - y) ^ 2) / 2) (fun t _ ↦ ?_)
        (hcont.intervalIntegrable _ _)
      have h1 : HasDerivAt (fun x : ℝ ↦ d ^ 2 + (x - y) ^ 2) (2 * (t - y)) t := by
        have := (((hasDerivAt_id t).sub_const y).pow 2).const_add (d ^ 2)
        simpa using this
      have hden : d ^ 2 + (t - y) ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne'
      have h2 := (h1.log hden).div_const 2
      refine h2.congr_deriv ?_
      field_simp [hden]
    have hsplit (T : ℝ) :
        ∫ t in (-T)..T, ((d : ℂ) + ((t - y : ℝ) : ℂ) * I)⁻¹ =
          ((Real.arctan ((T - y) / d) - Real.arctan ((-T - y) / d) : ℝ) : ℂ) -
          ((Real.log (d ^ 2 + (T - y) ^ 2) / 2 -
            Real.log (d ^ 2 + (-T - y) ^ 2) / 2 : ℝ) : ℂ) * I := by
      simp_rw [hrew]
      have hc1 : Continuous fun t : ℝ ↦ ((d / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun _ ↦ (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne')
      have hc2 : Continuous fun t : ℝ ↦ (((t - y) / (d ^ 2 + (t - y) ^ 2) : ℝ) : ℂ) * I :=
        (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun _ ↦ (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne')).mul continuous_const
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal, hre_int, him_int]
    simp_rw [hsplit]
    have hlog_lim : Tendsto (fun T : ℝ ↦
        Real.log (d ^ 2 + (T - y) ^ 2) / 2 - Real.log (d ^ 2 + (-T - y) ^ 2) / 2) atTop (𝓝 0) := by
      have hratio : Tendsto (fun T : ℝ ↦ (d ^ 2 + (T - y) ^ 2) / (d ^ 2 + (-T - y) ^ 2))
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun T : ℝ ↦
            (d ^ 2 / T ^ 2 + (1 - y / T) ^ 2) / (d ^ 2 / T ^ 2 + (-1 - y / T) ^ 2))
            atTop (𝓝 ((0 + (1 - 0) ^ 2) / (0 + (-1 - 0) ^ 2))) := by
          have hT0 : Tendsto (fun T : ℝ ↦ y / T) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hT2 : Tendsto (fun T : ℝ ↦ d ^ 2 / T ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          exact (hT2.add ((tendsto_const_nhds.sub hT0).pow 2)).div
            (hT2.add ((tendsto_const_nhds.sub hT0).pow 2)) (by norm_num)
        norm_num at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hTne : T ≠ 0 := hT.ne'
        field_simp [hTne]
      have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_const 2
      rw [Real.log_one, zero_div] at hlog
      refine hlog.congr' (Eventually.of_forall fun T ↦ ?_)
      rw [Function.comp_apply,
        Real.log_div (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne'
          (add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)).ne', sub_div]
    have harc_lim : Tendsto (fun T : ℝ ↦
        Real.arctan ((T - y) / d) - Real.arctan ((-T - y) / d)) atTop
        (𝓝 (if 0 < d then Real.pi else -Real.pi)) := by
      by_cases hdp : 0 < d
      · rw [ite_eq_left hdp]
        have h1 : Tendsto (fun T : ℝ ↦ (T - y) / d) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hdp
        have h2 : Tendsto (fun T : ℝ ↦ (-T - y) / d) atTop atBot :=
          (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds).atBot_div_const hdp
        have ht1 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
        have ht2 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2
        simpa [sub_neg_eq_add, add_halves] using ht1.sub ht2
      · rw [ite_eq_right hdp]
        have hdn : d < 0 := lt_of_le_of_ne (not_lt.mp hdp) hd
        have h1 : Tendsto (fun T : ℝ ↦ (T - y) / d) atTop atBot := by
          have := (tendsto_id.atTop_add (tendsto_const_nhds (x := -y))).atTop_div_const_of_neg hdn
          simpa [sub_eq_add_neg] using this
        have h2 : Tendsto (fun T : ℝ ↦ (-T - y) / d) atTop atTop := by
          have hpos : 0 < -d := neg_pos.mpr hdn
          have := (tendsto_id.atTop_add (tendsto_const_nhds (x := y))).atTop_div_const hpos
          refine this.congr fun T ↦ ?_
          dsimp only [id_eq]; field_simp [hd, hpos.ne']; ring
        have ht1 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
        have ht2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
        simpa [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] using ht1.sub ht2
    have hc_arc := Complex.continuous_ofReal.continuousAt.tendsto.comp harc_lim
    have hc_log := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_lim).mul_const I
    have hsub := hc_arc.sub hc_log
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Function.comp_def] at hsub
    refine hsub.trans ?_
    split_ifs <;> simp
  have hlim2 : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, f t) atTop
      (𝓝 ((if 0 < a then (Real.pi : ℂ) else -(Real.pi : ℂ)) -
        (if 0 < c then (Real.pi : ℂ) else -(Real.pi : ℂ)))) := by
    have hsub := (hsingle a y₀ ha).sub (hsingle c 0 hc)
    refine hsub.congr fun T ↦ ?_
    have hc1 : Continuous fun t : ℝ ↦ ((a : ℂ) + ((t - y₀ : ℝ) : ℂ) * I)⁻¹ :=
      (continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).mul continuous_const)).inv₀ hne1
    have hc2 : Continuous fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * I)⁻¹ :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne2
    simp only [sub_zero, f]
    exact (intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)).symm
  exact tendsto_nhds_unique hlim_int hlim2

/-- **Simple-pole vertical contour shift**: if `Φ - R * ((s - s₀)⁻¹ - (s + 2)⁻¹)` extends
holomorphically to `Ψ` on the closed vertical strip `a ≤ Re s ≤ b` (`-2 < a < Re s₀ < b`), and
`‖Φ(σ + it)‖ ≤ B / (1 + t²)` uniformly for `σ ∈ [a, b]` and `|t| ≥ T₀ ≥ |Im s₀| + 1`, then
`(1 / 2π) ∫ Φ(b + it) dt = R + (1 / 2π) ∫ Φ(a + it) dt`. -/
theorem vertical_contour_shift_simple_pole {Φ Ψ : ℂ → ℂ} {a b : ℝ} {s₀ R : ℂ}
    (hab : a < b) (hs₀_lo : a < s₀.re) (hs₀_hi : s₀.re < b) (ha2 : -2 < a)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a b))
    (hΨ_eq : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ s₀ →
      Ψ s = Φ s - R * ((s - s₀)⁻¹ - (s + 2)⁻¹))
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ |s₀.im| + 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| → ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * I)) ∧
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ ((b : ℂ) + (t : ℂ) * I) =
      R + ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) := by
  obtain ⟨B, T₀, hB, hT₀, hΦ_dec⟩ := hdecay
  let g : ℂ → ℂ := fun s ↦ (s - s₀)⁻¹ - (s + 2)⁻¹
  have hg_vert (σ : ℝ) (hσ : σ ≠ s₀.re) (hσ2 : σ ≠ -2) :
      Integrable (fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * I)) ∧
      ∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * I) =
        ((if 0 < σ - s₀.re then (Real.pi : ℂ) else -(Real.pi : ℂ)) -
          (if 0 < σ + 2 then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
    have h := integral_sub_inv_vertical (σ - s₀.re) (σ + 2) (sub_ne_zero.mpr hσ)
      (by intro heq; apply hσ2; linarith) s₀.im
    have hcongr (t : ℝ) : g ((σ : ℂ) + (t : ℂ) * I) =
        (((σ - s₀.re : ℝ) : ℂ) + ((t - s₀.im : ℝ) : ℂ) * I)⁻¹ -
          (((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := by
      dsimp only [g]; congr 2 <;> apply Complex.ext <;> simp
    simp_rw [hcongr]; exact h
  have hg_b := hg_vert b hs₀_hi.ne' (by linarith)
  have hg_a := hg_vert a hs₀_lo.ne (by linarith)
  have hg_b_val : ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * I) = 0 := by
    rw [hg_b.2, ite_eq_left (by linarith), ite_eq_left (by linarith), sub_self]
  have hg_a_val : ∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * I) = -(2 * (Real.pi : ℂ)) := by
    rw [hg_a.2, ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  have hg_dec (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : T₀ ≤ |t|) :
      ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ‖(2 : ℂ) + s₀‖ * (|t| - |s₀.im|)⁻¹ * |t|⁻¹ := by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs1 : s - s₀ ≠ 0 := fun h ↦ by
      have him : t - s₀.im = 0 := by
        simpa only [s, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add, zero_im] using congrArg Complex.im h
      have habs : |t| = |s₀.im| := by rw [sub_eq_zero.mp him]
      linarith
    have hs2 : s + 2 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [s] at this; linarith [hσ.1]
    have hgeq : g s = (2 + s₀) / ((s - s₀) * (s + 2)) := by
      dsimp only [g]; rw [inv_sub_inv hs1 hs2]; congr 1; ring
    have h1 : |t| - |s₀.im| ≤ ‖s - s₀‖ := by
      have htri := abs_sub_abs_le_abs_sub t s₀.im
      have him : |t - s₀.im| = |(s - s₀).im| := by simp [s]
      exact htri.trans (him ▸ Complex.abs_im_le_norm _)
    have h2 : |t| ≤ ‖s + 2‖ := by
      have him : |t| = |(s + 2).im| := by simp [s]
      exact him ▸ Complex.abs_im_le_norm _
    have hpos1 : 0 < |t| - |s₀.im| := by linarith
    have hpos2 : 0 < |t| := by linarith [abs_nonneg s₀.im]
    rw [hgeq, norm_div, norm_mul, div_eq_mul_inv, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (inv_anti₀ hpos1 h1) (inv_anti₀ hpos2 h2) (by positivity) (by positivity))
      (norm_nonneg _)
  have hΨ_int (σ : ℝ) (hσ : σ ∈ Icc a b) (hσs : σ ≠ s₀.re) :
      Integrable (fun t : ℝ ↦ Ψ ((σ : ℂ) + (t : ℂ) * I)) := by
    have hcont : Continuous (fun t : ℝ ↦ Ψ ((σ : ℂ) + (t : ℂ) * I)) :=
      hΨ_diff.continuousOn.comp_continuous (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
          change ((σ : ℂ) + (t : ℂ) * I).re ∈ Icc a b; simpa using hσ
    have hint_tail : IntegrableOn (fun t : ℝ ↦ Ψ ((σ : ℂ) + (t : ℂ) * I)) {t : ℝ | T₀ ≤ |t|} := by
      have hΦ_tail : IntegrableOn (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * I)) {t : ℝ | T₀ ≤ |t|} := by
        have hcontΦ : ContinuousOn (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * I)) {t : ℝ | T₀ ≤ |t|} := by
          have heq : EqOn (fun t : ℝ ↦ Φ ((σ : ℂ) + (t : ℂ) * I))
              (fun t : ℝ ↦ Ψ ((σ : ℂ) + (t : ℂ) * I) + R * g ((σ : ℂ) + (t : ℂ) * I))
              {t : ℝ | T₀ ≤ |t|} := fun t _ ↦ by
            have hne : (σ : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦
              hσs (by simpa using congrArg Complex.re h)
            have h := hΨ_eq _ (by simpa using hσ.1) (by simpa using hσ.2) hne
            dsimp only [g]; linear_combination -h
          refine (hcont.continuousOn.add ((continuous_const.mul ?_).continuousOn)).congr heq
          refine ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const).inv₀
            (fun t h ↦ hσs (by simpa using congrArg Complex.re (sub_eq_zero.mp h))) |>.sub ?_
          exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add
            continuous_const).inv₀ (fun t h ↦ by
              have := congrArg Complex.re h; simp at this; linarith [hσ.1])
        refine (integrable_inv_one_add_sq.const_mul B).integrableOn.mono'
          (hcontΦ.aestronglyMeasurable
            (isClosed_le continuous_const continuous_abs).measurableSet) ?_
        filter_upwards [ae_restrict_mem
          (isClosed_le continuous_const continuous_abs).measurableSet] with t ht
        simpa [div_eq_mul_inv] using hΦ_dec σ t hσ ht
      have hg_tail :
          IntegrableOn (fun t : ℝ ↦ R * g ((σ : ℂ) + (t : ℂ) * I)) {t : ℝ | T₀ ≤ |t|} :=
        ((hg_vert σ hσs (by linarith [hσ.1])).1.const_mul R).integrableOn
      refine (hΦ_tail.sub hg_tail).congr_fun (fun t _ ↦ ?_)
        (isClosed_le continuous_const continuous_abs).measurableSet
      have hne : (σ : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦
        hσs (by simpa using congrArg Complex.re h)
      exact (hΨ_eq _ (by simpa using hσ.1) (by simpa using hσ.2) hne).symm
    have hcomp : IntegrableOn (fun t : ℝ ↦ Ψ ((σ : ℂ) + (t : ℂ) * I)) (Icc (-T₀) T₀) :=
      hcont.integrableOn_Icc
    have hunion : (univ : Set ℝ) ⊆ Icc (-T₀) T₀ ∪ {t : ℝ | T₀ ≤ |t|} := fun t _ ↦ by
      rcases le_or_gt T₀ |t| with h | h
      · exact Or.inr h
      · exact Or.inl (abs_le.mp h.le)
    rw [← integrableOn_univ]
    exact (hcomp.union hint_tail).mono_set hunion
  have hΨ_b := hΨ_int b ⟨hab.le, le_rfl⟩ hs₀_hi.ne'
  have hΨ_a := hΨ_int a ⟨le_rfl, hab.le⟩ hs₀_lo.ne
  have hΦ_b : Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * I)) := by
    refine (hΨ_b.add (hg_b.1.const_mul R)).congr (Eventually.of_forall fun t ↦ ?_)
    have hne : (b : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦
      hs₀_hi.ne' (by simpa using congrArg Complex.re h)
    have h := hΨ_eq _ (by simpa using hab.le) (by simp) hne
    change Ψ ((b : ℂ) + (t : ℂ) * I) + R * g ((b : ℂ) + (t : ℂ) * I) = Φ ((b : ℂ) + (t : ℂ) * I)
    dsimp only [g]; linear_combination h
  have hΦ_a : Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) := by
    refine (hΨ_a.add (hg_a.1.const_mul R)).congr (Eventually.of_forall fun t ↦ ?_)
    have hne : (a : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦
      hs₀_lo.ne (by simpa using congrArg Complex.re h)
    have h := hΨ_eq _ (by simp) (by simpa using hab.le) hne
    change Ψ ((a : ℂ) + (t : ℂ) * I) + R * g ((a : ℂ) + (t : ℂ) * I) = Φ ((a : ℂ) + (t : ℂ) * I)
    dsimp only [g]; linear_combination h
  have hΨ_eq_int : ∫ t : ℝ, Ψ ((b : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I) := by
    have hdiff_lim : Tendsto (fun T : ℝ ↦
        (∫ t in (-T)..T, Ψ ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, Ψ ((a : ℂ) + (t : ℂ) * I))
        atTop (𝓝 ((∫ t : ℝ, Ψ ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral hΨ_b tendsto_neg_atTop_atBot tendsto_id).sub
        (intervalIntegral_tendsto_integral hΨ_a tendsto_neg_atTop_atBot tendsto_id)
    have hhoriz_zero (sgn : ℝ) (hsgn : |sgn| = 1) :
        Tendsto (fun T : ℝ ↦ ∫ σ in a..b, Ψ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (show Tendsto (fun T : ℝ ↦ (b - a) * (B / (1 + T ^ 2) +
            ‖R‖ * ‖(2 : ℂ) + s₀‖ * (T - |s₀.im|)⁻¹ * T⁻¹)) atTop (𝓝 0) by
          have h1 : Tendsto (fun T : ℝ ↦ B / (1 + T ^ 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
          have h2 : Tendsto (fun T : ℝ ↦ (T - |s₀.im|)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
          have h3 : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          simpa using
            (h1.add ((h2.const_mul (‖R‖ * ‖(2 : ℂ) + s₀‖)).mul h3)).const_mul (b - a))
      filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
      have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
      have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := B / (1 + T ^ 2) + ‖R‖ * ‖(2 : ℂ) + s₀‖ * (T - |s₀.im|)⁻¹ * T⁻¹)
        fun σ hσ ↦ ?_).trans ?_
      · rw [uIoc_of_le hab.le] at hσ
        have hσ_mem : σ ∈ Icc a b := ⟨hσ.1.le, hσ.2⟩
        have hne : (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ s₀ := fun h ↦ by
          have him : sgn * T = s₀.im := by
            simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add] using congrArg Complex.im h
          have heq : T = |s₀.im| := by rw [← habs, him]
          linarith
        rw [hΨ_eq _ (by simpa using hσ_mem.1) (by simpa using hσ_mem.2) hne]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · have hsq : (sgn * T) ^ 2 = T ^ 2 := by rw [← sq_abs (sgn * T), habs]
          simpa only [hsq] using hΦ_dec σ (sgn * T) hσ_mem (by linarith)
        · rw [norm_mul]
          have hgd := hg_dec σ (sgn * T) hσ_mem (by linarith)
          rw [habs] at hgd
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hgd (norm_nonneg R)
      · rw [abs_of_pos (sub_pos.mpr hab), mul_comm]
    have hzero_lim : Tendsto (fun T : ℝ ↦
        (∫ t in (-T)..T, Ψ ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, Ψ ((a : ℂ) + (t : ℂ) * I))
        atTop (𝓝 0) := by
      have hcomb :=
        ((hhoriz_zero 1 (by norm_num)).sub (hhoriz_zero (-1) (by norm_num))).const_mul (-I)
      simp only [sub_self, mul_zero] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun T ↦ ?_)
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Ψ ⟨a, -T⟩ ⟨b, T⟩
        (hΨ_diff.mono fun z hz ↦ by
          change z.re ∈ Icc a b
          have h1 := hz.1; rw [uIcc_of_le hab.le] at h1; exact h1)
      simp only [smul_eq_mul] at hrect
      have hsub : I * ((∫ t in (-T)..T, Ψ ((b : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, Ψ ((a : ℂ) + (t : ℂ) * I)) =
          (∫ σ in a..b, Ψ ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in a..b, Ψ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
        linear_combination hrect
      simp only [one_mul, neg_one_mul]
      calc (-I) * ((∫ σ in a..b, Ψ ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in a..b, Ψ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))
          = (-I) * (I * ((∫ t in (-T)..T, Ψ ((b : ℂ) + (t : ℂ) * I)) -
              ∫ t in (-T)..T, Ψ ((a : ℂ) + (t : ℂ) * I))) := by rw [hsub]
        _ = (∫ t in (-T)..T, Ψ ((b : ℂ) + (t : ℂ) * I)) -
            ∫ t in (-T)..T, Ψ ((a : ℂ) + (t : ℂ) * I) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hzero_lim)
  refine ⟨hΦ_b, hΦ_a, ?_⟩
  have hΦb_eq : ∫ t : ℝ, Φ ((b : ℂ) + (t : ℂ) * I) =
      (∫ t : ℝ, Ψ ((b : ℂ) + (t : ℂ) * I)) + R * ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * I) := by
    rw [← integral_const_mul, ← integral_add hΨ_b (hg_b.1.const_mul R)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hne : (b : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦
      hs₀_hi.ne' (by simpa using congrArg Complex.re h)
    have h := hΨ_eq _ (by simpa using hab.le) (by simp) hne; dsimp only [g]; linear_combination -h
  have hΦa_eq : ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) =
      (∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I)) + R * ∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * I) := by
    rw [← integral_const_mul, ← integral_add hΨ_a (hg_a.1.const_mul R)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hne : (a : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦
      hs₀_lo.ne (by simpa using congrArg Complex.re h)
    have h := hΨ_eq _ (by simp) (by simpa using hab.le) hne; dsimp only [g]; linear_combination -h
  rw [hΦb_eq, hΦa_eq, hΨ_eq_int, hg_b_val, hg_a_val]
  set J : ℂ := ∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi_ne]
  ring

/-! ### 3. Gamma Vertical Decay and `L¹` Bounds -/

private lemma real_Gamma_le_factorial_of_Icc {x : ℝ} {k : ℕ} (h1 : 1 ≤ x)
    (hk : x ≤ (k : ℝ) + 1) : Real.Gamma x ≤ (k.factorial : ℝ) := by
  have hGk : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have h1fac : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  by_cases h0 : k = 0
  · subst h0
    simp only [Nat.cast_zero, zero_add] at hk
    have hx1 : x = 1 := le_antisymm hk h1
    rw [hx1]; simp
  · have hpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hcv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      (show ((k : ℝ) + 1) ∈ Ioi 0 by simp only [mem_Ioi]; linarith)
    set θ : ℝ := (x - 1) / (k : ℝ)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hcomb : (1 - θ) * 1 + θ * ((k : ℝ) + 1) = x := by dsimp only [θ]; field_simp; ring
    have hle := hcv (a := 1 - θ) (b := θ) (sub_nonneg.mpr hθ1) hθ0 (by ring)
    simp only [smul_eq_mul, Real.Gamma_one, hGk] at hle
    rw [hcomb, mul_one] at hle
    nlinarith

/-- Pointwise vertical decay of `‖Γ(σ + it)‖ * (|t| + 5) ^ m` for `|t| ≥ 1`, uniformly on
`-1 / 2 ≤ σ ≤ 2`. -/
theorem norm_Gamma_mul_pow_le_of_one_le_abs {σ t : ℝ} (hlo : -1 / 2 ≤ σ) (hhi : σ ≤ 2)
    (ht : 1 ≤ |t|) (m : ℕ) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m ≤
      2 * 6 ^ m * ((m + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹ := by
  have h1t : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs t]
  have h5t : |t| + 5 ≤ 6 * |t| := by linarith
  have hprod_ge :
      |t| ^ (m + 2) ≤ ∏ k ∈ Finset.range (m + 2), ‖((σ : ℂ) + (t : ℂ) * I) + (k : ℂ)‖ := by
    calc |t| ^ (m + 2)
        = ∏ _k ∈ Finset.range (m + 2), |t| := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range (m + 2), ‖((σ : ℂ) + (t : ℂ) * I) + (k : ℂ)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg t) fun k _ ↦ by
          simpa using Complex.abs_im_le_norm (((σ : ℂ) + (t : ℂ) * I) + (k : ℂ))
  have hGmul := Complex.norm_Gamma_mul_prod_norm_le (s := (σ : ℂ) + (t : ℂ) * I) (n := m + 2)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) m])
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at hGmul
  have hGfac : Real.Gamma (σ + ((m + 2 : ℕ) : ℝ)) ≤ ((m + 3).factorial : ℝ) :=
    real_Gamma_le_factorial_of_Icc (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
      (by push_cast; linarith)
  have hGt : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * |t| ^ (m + 2) ≤ ((m + 3).factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)).trans (hGmul.trans hGfac)
  have hpow : (|t| + 5) ^ m * (1 + t ^ 2) ≤ 2 * 6 ^ m * |t| ^ (m + 2) := by
    calc (|t| + 5) ^ m * (1 + t ^ 2)
        ≤ (6 * |t|) ^ m * (2 * |t| ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h5t m) h1t (by positivity) (by positivity)
      _ = 2 * 6 ^ m * |t| ^ (m + 2) := by rw [mul_pow, pow_add]; ring
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m * (1 + t ^ 2)
      = ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * ((|t| + 5) ^ m * (1 + t ^ 2)) := by ring
    _ ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (2 * 6 ^ m * |t| ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 * 6 ^ m * (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * |t| ^ (m + 2)) := by ring
    _ ≤ 2 * 6 ^ m * ((m + 3).factorial : ℝ) := by gcongr

private lemma norm_Gamma_mul_pow_le_all {σ t : ℝ} (hlo : -1 / 2 ≤ σ) (hhi : σ ≤ 1 / 2)
    (hdist : 1 / 4 ≤ |σ|) (m : ℕ) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m ≤
      (8 * 6 ^ m * ((m + 3).factorial : ℝ)) * (1 + t ^ 2)⁻¹ := by
  by_cases ht : |t| ≤ 1
  · have hne0 : (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have h0 : σ = 0 := by
        simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, zero_re] using congrArg Complex.re h
      rw [h0, abs_zero] at hdist; norm_num at hdist
    have hshift := Complex.Gamma_add_one _ hne0
    have hre1 : 1 / 2 ≤ (((σ : ℂ) + (t : ℂ) * I) + 1).re := by simp; linarith
    have hre2 : (((σ : ℂ) + (t : ℂ) * I) + 1).re ≤ 3 / 2 := by simp; linarith
    have hG1 : ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) + 1)‖ ≤ 2 := by
      refine (Complex.norm_Gamma_le_Gamma_re (by linarith)).trans ?_
      have hcv := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      set θ : ℝ := ((((σ : ℂ) + (t : ℂ) * I) + 1).re - 1 / 2) / (3 / 2)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by norm_num)
      have hθ1 : θ ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
      have hcomb : (1 - θ) * (1 / 2) + θ * 2 = (((σ : ℂ) + (t : ℂ) * I) + 1).re := by
        dsimp only [θ]; field_simp; ring
      have hle := hcv (a := 1 - θ) (b := θ) (sub_nonneg.mpr hθ1) hθ0 (by ring)
      simp only [smul_eq_mul, hcomb, Real.Gamma_two, Real.Gamma_one_half_eq] at hle
      have hpi2 : Real.sqrt Real.pi ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      nlinarith
    have hnorm_s : 1 / 4 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ :=
      hdist.trans (by simpa using Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * I))
    have hGs : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 8 := by
      have h := congrArg norm hshift
      rw [norm_mul] at h
      nlinarith [norm_nonneg (Complex.Gamma ((σ : ℂ) + (t : ℂ) * I))]
    have hpow : (|t| + 5) ^ m ≤ 6 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    have h1t : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have htsq : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    have hfac2 : (2 : ℝ) ≤ ((m + 3).factorial : ℝ) := by
      exact_mod_cast (show 2 ≤ (m + 3).factorial from
        (show 2 = Nat.factorial 2 by decide) ▸ Nat.factorial_le (by omega))
    calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m
        ≤ 8 * 6 ^ m := mul_le_mul hGs hpow (by positivity) (by norm_num)
      _ = 4 * 6 ^ m * 2 * 1 := by ring
      _ ≤ 4 * 6 ^ m * ((m + 3).factorial : ℝ) * (2 * (1 + t ^ 2)⁻¹) := by gcongr
      _ = 8 * 6 ^ m * ((m + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹ := by ring
  · push Not at ht
    have h1 := norm_Gamma_mul_pow_le_of_one_le_abs hlo (by linarith) ht.le m
    have hnn : 0 ≤ 6 ^ m * ((m + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹ := by positivity
    linarith

/-- `L¹` integrability and explicit upper bound for `‖Γ(σ + it)‖ * (|t| + 5) ^ m` on vertical
lines `σ ∈ [-1 / 2, 1 / 2]` with `|σ| ≥ 1 / 4`. -/
theorem integrable_and_integral_norm_Gamma_mul_pow_le {σ : ℝ} (hlo : -1 / 2 ≤ σ)
    (hhi : σ ≤ 1 / 2) (hdist : 1 / 4 ≤ |σ|) (m : ℕ) :
    Integrable (fun t : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) ∧
    ∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m ≤
      32 * 6 ^ m * ((m + 3).factorial : ℝ) := by
  have hcont :
      Continuous (fun t : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) := by
    refine (Continuous.norm (continuous_iff_continuousAt.mpr fun t ↦ ?_)).mul (by fun_prop)
    refine (Complex.differentiableAt_Gamma _ fun k hk ↦ ?_).continuousAt.comp (by fun_prop)
    have hre : σ = -(k : ℝ) := by
      have h := congrArg Complex.re hk
      simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] using h
    match k with
    | 0 => rw [Nat.cast_zero, neg_zero] at hre; rw [hre, abs_zero] at hdist; norm_num at hdist
    | k + 1 => push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint_lhs :
      Integrable (fun t : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) :=
    (integrable_inv_one_add_sq.const_mul (8 * 6 ^ m * ((m + 3).factorial : ℝ))).mono'
      hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_Gamma_mul_pow_le_all hlo hhi hdist m)
  refine ⟨hint_lhs, ?_⟩
  have hint_rhs :
      Integrable (fun t : ℝ ↦ (8 * 6 ^ m * ((m + 3).factorial : ℝ)) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  calc ∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m
      ≤ ∫ t : ℝ, (8 * 6 ^ m * ((m + 3).factorial : ℝ)) * (1 + t ^ 2)⁻¹ :=
        integral_mono hint_lhs hint_rhs fun t ↦ norm_Gamma_mul_pow_le_all hlo hhi hdist m
    _ = (8 * 6 ^ m * ((m + 3).factorial : ℝ)) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
    _ = (8 * 6 ^ m * ((m + 3).factorial : ℝ)) * Real.pi := by rw [integral_univ_inv_one_add_sq]
    _ ≤ 32 * 6 ^ m * ((m + 3).factorial : ℝ) := by
        nlinarith [Real.pi_lt_four, show (0 : ℝ) ≤ 6 ^ m * ((m + 3).factorial : ℝ) by positivity]

end TauCeti.LFunctions
