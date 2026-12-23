module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Vertical-Line Stirling Bounds and Gamma Quotient Asymptotics

This module establishes exact imaginary-axis modulus identities, quantitative vertical-line
Stirling asymptotics, uniform two-sided bounds on compact vertical strips, vertical Gamma-quotient
bounds and limits, and sharpness witnesses for the complex Euler Gamma function `Γ(a + b * I)`.

Building directly on `TauCeti.abs_log_norm_Gamma_sub_stirling_le` with sector margin `δ = π / 4`,
we obtain explicit logarithmic Stirling error bounds for all `a, b ∈ ℝ` with `b ≠ 0` and
`|a| ≤ |b|`, requiring no sign restriction on `a`. Combining this tail bound with compactness on
the pole-free rectangle `[a₀, a₁] × [1, R]` gives uniform two-sided bounds on every compact
vertical strip.

## Main declarations

* `Complex.Gamma_add_mul_I_ne_zero`: `Γ(a + b * I) ≠ 0` whenever `b ≠ 0`.
* `Complex.norm_Gamma_add_neg_mul_I`, `Complex.norm_Gamma_sub_mul_I`,
  `Complex.norm_Gamma_add_abs_mul_I`: conjugation symmetry of `‖Γ‖` on vertical lines.
* `Complex.abs_mul_norm_Gamma_mul_I_sq`, `Complex.norm_Gamma_mul_I_mul_Gamma_one_sub`,
  `Complex.abs_mul_norm_Gamma_mul_I_sq_eq`, `Complex.norm_Gamma_mul_I_sq`:
  reflection identities along the imaginary axis, relating `|b| * ‖Γ(b * I)‖ ^ 2` to
  `‖Γ(b * I) * Γ(1 - b * I)‖ = π / sinh (π * |b|)`.
* `Complex.sqrt_two_pi_mul_lt_norm_Gamma_mul_I`, `Complex.norm_Gamma_mul_I_le_sharp`,
  `Complex.norm_Gamma_mul_I_le`, `Complex.exists_norm_Gamma_mul_I_bounds`:
  explicit sharp two-sided bounds for `‖Γ(b * I)‖` on `b ≠ 0` and `1 ≤ |b|`.
* `Complex.arg_add_mul_I_of_pos`: `(a + b * I).arg = π / 2 - arctan (a / b)` for `0 < b`.
* `Complex.abs_log_norm_Gamma_add_mul_I_sub_le`: explicit logarithmic Stirling bound on vertical
  lines for `b ≠ 0` and `|a| ≤ |b|`.
* `Complex.tendsto_norm_Gamma_add_mul_I_div`: exact vertical-line Stirling limit
  `‖Γ(a + b * I)‖ / (√(2 * π) * |b| ^ (a - 1 / 2) * exp (-π * |b| / 2)) → 1` as `|b| → ∞`.
* `Complex.exists_vertical_strip_Gamma_bounds`, `Complex.exists_vertical_Gamma_bounds`:
  uniform two-sided Stirling bounds on compact vertical strips `a ∈ [a₀, a₁]` and single vertical
  lines `a ∈ ℝ` for all `1 ≤ |b|`.
* `Complex.tendsto_norm_Gamma_div_Gamma_add_mul_I`,
  `Complex.tendsto_norm_Gamma_div_Gamma_sub_mul_I`,
  `Complex.exists_vertical_Gamma_div_bounds`, `Complex.exists_vertical_Gamma_div_sub_bounds`:
  exact limits and two-sided polynomial comparability
  `‖Γ(a₁ + b * I) / Γ(a₂ ± b * I)‖ ≍ |b| ^ (a₁ - a₂)` on `1 ≤ |b|` for arbitrary real `a₁, a₂`.
* `Complex.not_exists_lower_bound_exp_neg_pi_mul_div_two`,
  `Complex.one_lt_norm_one_sub_mul_I_div_abs`,
  `Complex.norm_one_sub_mul_I_mul_norm_Gamma_sq_ne`:
  sharpness counterexamples refuting the unsigned exponential factor `exp (-π * b / 2)` on
  `1 ≤ |b|` and the perturbed reflection prefactor `‖1 - b * I‖`.
-/

public section

open Filter Set Topology
open scoped Real ComplexConjugate

namespace Complex

section SymmetryAndReflection

/-- For every `a, b ∈ ℝ` with `b ≠ 0`, `a + b * I` is not a nonpositive integer, so
`Gamma (a + b * I) ≠ 0`. -/
theorem Gamma_add_mul_I_ne_zero {a b : ℝ} (hb : b ≠ 0) : Gamma (a + b * I) ≠ 0 :=
  Complex.Gamma_ne_zero fun _ hm ↦ hb (by simpa using congrArg Complex.im hm)

/-- Conjugation symmetry of `‖Gamma‖` on vertical lines: negating the imaginary part leaves
`‖Gamma (a + b * I)‖` unchanged. -/
theorem norm_Gamma_add_neg_mul_I (a b : ℝ) :
    ‖Gamma ((a : ℂ) + (-b : ℝ) * I)‖ = ‖Gamma (a + b * I)‖ := by
  have hconj : (a : ℂ) + ((-b : ℝ) : ℂ) * I = conj ((a : ℂ) + (b : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hconj, Gamma_conj, norm_conj]

/-- Subtraction form of conjugation symmetry: `‖Gamma (a - b * I)‖ = ‖Gamma (a + b * I)‖`. -/
theorem norm_Gamma_sub_mul_I (a b : ℝ) :
    ‖Gamma ((a : ℂ) - (b : ℂ) * I)‖ = ‖Gamma (a + b * I)‖ := by
  rw [show (a : ℂ) - (b : ℂ) * I = (a : ℂ) + ((-b : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_Gamma_add_neg_mul_I a b

/-- Vertical-line symmetry in `|b|`: `‖Gamma (a + |b| * I)‖ = ‖Gamma (a + b * I)‖`. -/
theorem norm_Gamma_add_abs_mul_I (a b : ℝ) :
    ‖Gamma ((a : ℂ) + ((|b| : ℝ) : ℂ) * I)‖ = ‖Gamma (a + b * I)‖ := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb, norm_Gamma_add_neg_mul_I]

/-- Imaginary-axis modulus identity: for every nonzero `b ∈ ℝ`,
`|b| * ‖Gamma (b * I)‖ ^ 2 = ‖Gamma (b * I) * Gamma (1 - b * I)‖`. -/
theorem abs_mul_norm_Gamma_mul_I_sq {b : ℝ} (hb : b ≠ 0) :
    |b| * ‖Gamma (b * I)‖ ^ 2 = ‖Gamma (b * I) * Gamma (1 - b * I)‖ := by
  have hnb : (-(b : ℂ) * I) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hb)) I_ne_zero
  have hconj : -(b : ℂ) * I = conj ((b : ℂ) * I) := by apply Complex.ext <;> simp
  rw [show (1 : ℂ) - (b : ℂ) * I = -(b : ℂ) * I + 1 by ring, Complex.Gamma_add_one _ hnb,
    norm_mul, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, norm_I, mul_one,
    hconj, Gamma_conj, norm_conj]
  ring

/-- Euler reflection modulus identity on the imaginary axis: for every nonzero `b ∈ ℝ`,
`‖Gamma (b * I) * Gamma (1 - b * I)‖ = π / Real.sinh (π * |b|)`. -/
theorem norm_Gamma_mul_I_mul_Gamma_one_sub {b : ℝ} (hb : b ≠ 0) :
    ‖Gamma (b * I) * Gamma (1 - b * I)‖ = π / Real.sinh (π * |b|) := by
  rw [Complex.Gamma_mul_Gamma_one_sub, norm_div,
    show (π : ℂ) * ((b : ℂ) * I) = ((π * b : ℝ) : ℂ) * I by push_cast; ring,
    Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul, norm_real, norm_real, norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hneg : π * b < 0 := mul_neg_of_pos_of_neg Real.pi_pos hlt
    rw [abs_of_neg hlt, mul_neg, Real.sinh_neg, abs_of_neg (Real.sinh_neg_iff.mpr hneg),
      ← Real.sinh_neg, neg_mul_eq_mul_neg]
  · rw [abs_of_pos hgt, abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hgt))]

/-- Exact imaginary-axis hyperbolic sine identity: for every nonzero `b ∈ ℝ`,
`|b| * ‖Gamma (b * I)‖ ^ 2 = π / Real.sinh (π * |b|)`. -/
theorem abs_mul_norm_Gamma_mul_I_sq_eq {b : ℝ} (hb : b ≠ 0) :
    |b| * ‖Gamma (b * I)‖ ^ 2 = π / Real.sinh (π * |b|) := by
  rw [abs_mul_norm_Gamma_mul_I_sq hb, norm_Gamma_mul_I_mul_Gamma_one_sub hb]

/-- Exact squared modulus of `Gamma (b * I)`: for every nonzero `b ∈ ℝ`,
`‖Gamma (b * I)‖ ^ 2 = π / (|b| * Real.sinh (π * |b|))`. -/
theorem norm_Gamma_mul_I_sq {b : ℝ} (hb : b ≠ 0) :
    ‖Gamma (b * I)‖ ^ 2 = π / (|b| * Real.sinh (π * |b|)) := by
  have hba : 0 < |b| := abs_pos.mpr hb
  have hsinh : Real.sinh (π * |b|) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hba)).ne'
  rw [eq_div_iff (mul_ne_zero hba.ne' hsinh)]
  have h := abs_mul_norm_Gamma_mul_I_sq_eq hb
  rw [eq_div_iff hsinh] at h
  linarith

private lemma imag_axis_scale_sq_eq {c b : ℝ} (hc : 0 ≤ c) (hb : b ≠ 0) :
    (Real.sqrt c * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2)) ^ 2 =
      c / (|b| * Real.exp (π * |b|)) := by
  have hba : 0 < |b| := abs_pos.mpr hb
  rw [mul_assoc, mul_pow, Real.sq_sqrt hc, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hba.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, ← Real.exp_nat_mul,
    show (2 : ℕ) * (-π * |b| / 2) = -(π * |b|) by push_cast; ring, Real.exp_neg]
  field_simp

/-- Strict sharp lower bound on the imaginary axis: for every nonzero `b ∈ ℝ`,
`√(2 * π) * |b| ^ (-1 / 2) * exp (-π * |b| / 2) < ‖Gamma (b * I)‖`. -/
theorem sqrt_two_pi_mul_lt_norm_Gamma_mul_I {b : ℝ} (hb : b ≠ 0) :
    Real.sqrt (2 * π) * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2) < ‖Gamma (b * I)‖ := by
  have hba : 0 < |b| := abs_pos.mpr hb
  have hsinh_pos : 0 < Real.sinh (π * |b|) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hba)
  have hsinh_lt : Real.sinh (π * |b|) < Real.exp (π * |b|) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(π * |b|))]
  have hsq : (Real.sqrt (2 * π) * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2)) ^ 2 <
      ‖Gamma (b * I)‖ ^ 2 := by
    rw [imag_axis_scale_sq_eq (by positivity) hb, norm_Gamma_mul_I_sq hb,
      show 2 * π / (|b| * Real.exp (π * |b|)) = π / (|b| * (Real.exp (π * |b|) / 2)) by ring]
    exact div_lt_div_of_pos_left Real.pi_pos (mul_pos hba hsinh_pos)
      (mul_lt_mul_of_pos_left hsinh_lt hba)
  nlinarith [norm_nonneg (Gamma ((b : ℂ) * I)),
    show 0 ≤ Real.sqrt (2 * π) * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2) by positivity]

/-- Sharp explicit upper bound on the imaginary axis for `1 ≤ |b|`, attaining equality at `|b| = 1`:
`‖Gamma (b * I)‖ ≤ √(2 * π / (1 - exp (-2 * π))) * |b| ^ (-1 / 2) * exp (-π * |b| / 2)`. -/
theorem norm_Gamma_mul_I_le_sharp {b : ℝ} (hb : 1 ≤ |b|) :
    ‖Gamma (b * I)‖ ≤
      Real.sqrt (2 * π / (1 - Real.exp (-2 * π))) * |b| ^ (-(1 / 2 : ℝ)) *
        Real.exp (-π * |b| / 2) := by
  have hba : 0 < |b| := by linarith
  have hb0 : b ≠ 0 := abs_pos.mp hba
  have hden_pos : 0 < 1 - Real.exp (-2 * π) :=
    sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (by linarith [Real.pi_pos] : -2 * π < 0))
  have hsinh_ge : (1 - Real.exp (-2 * π)) / 2 * Real.exp (π * |b|) ≤ Real.sinh (π * |b|) := by
    rw [Real.sinh_eq, show Real.exp (-(π * |b|)) = Real.exp (-2 * π * |b|) * Real.exp (π * |b|) by
      rw [← Real.exp_add]; congr 1; ring]
    have hmul : Real.exp (-2 * π * |b|) ≤ Real.exp (-2 * π) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    nlinarith [Real.exp_pos (π * |b|)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [imag_axis_scale_sq_eq (by positivity) hb0, norm_Gamma_mul_I_sq hb0,
    show 2 * π / (1 - Real.exp (-2 * π)) / (|b| * Real.exp (π * |b|)) =
      π / (|b| * ((1 - Real.exp (-2 * π)) / 2 * Real.exp (π * |b|))) by field_simp]
  exact div_le_div_of_nonneg_left Real.pi_pos.le
    (mul_pos hba (mul_pos (div_pos hden_pos two_pos) (Real.exp_pos _)))
    (mul_le_mul_of_nonneg_left hsinh_ge hba.le)

/-- Explicit elementary upper bound on the imaginary axis: for every `b ∈ ℝ` with `1 ≤ |b|`,
`‖Gamma (b * I)‖ ≤ 2 * √π * |b| ^ (-1 / 2) * exp (-π * |b| / 2)`. -/
theorem norm_Gamma_mul_I_le {b : ℝ} (hb : 1 ≤ |b|) :
    ‖Gamma (b * I)‖ ≤ 2 * Real.sqrt π * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2) := by
  refine (norm_Gamma_mul_I_le_sharp hb).trans ?_
  have hexp : Real.exp (-2 * π) ≤ 1 / 2 := by
    rw [show (-2 * π : ℝ) = -(2 * π) by ring, Real.exp_neg]
    have hge : 2 ≤ Real.exp (2 * π) := by linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
    simpa [one_div] using inv_anti₀ two_pos hge
  have hcoef : Real.sqrt (2 * π / (1 - Real.exp (-2 * π))) ≤ 2 * Real.sqrt π := by
    calc Real.sqrt (2 * π / (1 - Real.exp (-2 * π)))
        ≤ Real.sqrt (4 * π) := Real.sqrt_le_sqrt <|
          (div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
      _ = 2 * Real.sqrt π := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]
          norm_num
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Two-sided comparability of `‖Gamma (b * I)‖` with `|b| ^ (-1 / 2) * exp (-π * |b| / 2)` on
`1 ≤ |b|`. -/
theorem exists_norm_Gamma_mul_I_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ b : ℝ, 1 ≤ |b| →
      c₁ * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2) ≤ ‖Gamma (b * I)‖ ∧
      ‖Gamma (b * I)‖ ≤ c₂ * |b| ^ (-(1 / 2 : ℝ)) * Real.exp (-π * |b| / 2) :=
  ⟨Real.sqrt (2 * π), 2 * Real.sqrt π, by positivity, by positivity, fun _ hb ↦
    ⟨(sqrt_two_pi_mul_lt_norm_Gamma_mul_I (abs_pos.mp (by linarith))).le,
      norm_Gamma_mul_I_le hb⟩⟩

end SymmetryAndReflection

section VerticalStirling

private lemma one_sub_cos_pi_div_four_pos : 0 < 1 - Real.cos (π / 4) := by
  rw [Real.cos_pi_div_four]
  have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  linarith

/-- Exact formula for the principal argument in the upper half-plane: for every `a ∈ ℝ` and
`b > 0`, `(a + b * I).arg = π / 2 - arctan (a / b)`. -/
theorem arg_add_mul_I_of_pos {a b : ℝ} (hb : 0 < b) :
    ((a : ℂ) + (b : ℂ) * I).arg = π / 2 - Real.arctan (a / b) := by
  rw [Complex.arg_of_im_pos (by simpa using hb)]
  have hmem : π / 2 - Real.arctan (a / b) ∈ Icc 0 π := by
    have h := Real.arctan_mem_Ioo (a / b)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hcos : Real.cos (π / 2 - Real.arctan (a / b)) =
      ((a : ℂ) + (b : ℂ) * I).re / ‖(a : ℂ) + (b : ℂ) * I‖ := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, Complex.norm_add_mul_I,
      show ((a : ℂ) + (b : ℂ) * I).re = a by simp]
    have hsq : b * Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq hb.le]
      rw [← Real.sqrt_mul (sq_nonneg b)]
      congr 1; field_simp; ring
    rw [div_eq_div_iff (by positivity) (by positivity), ← hsq]
    field_simp
  rw [← hcos, Real.arccos_cos hmem.1 hmem.2]

private lemma abs_arctan_sub_le (u : ℝ) : |Real.arctan u - u| ≤ |u| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t ↦ 1 - (1 + t ^ 2)⁻¹) (C := u ^ 2)
    (fun t _ ↦ ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan' t)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, show 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) by field_simp; ring,
        abs_of_nonneg (by positivity)]
      have htsq : t ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs t, ← sq_abs u]
        have htu : |t| ≤ |u| := abs_le.mpr ⟨ht.1, ht.2⟩
        nlinarith [abs_nonneg t]
      exact (div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])).trans htsq)
    (convex_Icc (-|u|) |u|) ⟨by linarith [abs_nonneg u], abs_nonneg u⟩
    ⟨neg_abs_le u, le_abs_self u⟩
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  rw [abs_sub_comm]
  calc |u - Real.arctan u| ≤ u ^ 2 * |u| := hmv
    _ = |u| ^ 3 := by rw [← sq_abs u]; ring

private lemma exp_vertical_stirling_main (a b : ℝ) (hb : b ≠ 0) :
    Real.exp ((a - 1 / 2) * Real.log |b| - π * |b| / 2 + Real.log (2 * π) / 2) =
      Real.sqrt (2 * π) * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) := by
  have hba : 0 < |b| := abs_pos.mpr hb
  rw [Real.exp_add, Real.exp_sub, Real.rpow_def_of_pos hba, mul_comm (a - 1 / 2),
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * π),
    show Real.log (2 * π) / 2 = Real.log (2 * π) * (1 / 2) by ring,
    show -π * |b| / 2 = -(π * |b| / 2) by ring, Real.exp_neg, div_eq_mul_inv]
  ring

/-- Explicit quantitative vertical-line Stirling bound: for every `a, b ∈ ℝ` with `b ≠ 0` and
`|a| ≤ |b|`,
`|log ‖Gamma (a + b * I)‖ - ((a - 1 / 2) * log |b| - π * |b| / 2 + log (2 * π) / 2)|` is bounded by
`2 / ((1 - cos (π / 4)) ^ 3 * |b|) + |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) + |a| ^ 3 / b ^ 2`. -/
theorem abs_log_norm_Gamma_add_mul_I_sub_le {a b : ℝ} (hb : b ≠ 0) (hab : |a| ≤ |b|) :
    |Real.log ‖Gamma (a + b * I)‖ -
      ((a - 1 / 2) * Real.log |b| - π * |b| / 2 + Real.log (2 * π) / 2)| ≤
      2 / ((1 - Real.cos (π / 4)) ^ 3 * |b|) +
        |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) + |a| ^ 3 / b ^ 2 := by
  set t : ℝ := |b|
  have ht : 0 < t := abs_pos.mpr hb
  set s : ℂ := (a : ℂ) + (t : ℂ) * I
  rw [(norm_Gamma_add_abs_mul_I a b).symm]
  have hs0 : s ≠ 0 := fun h ↦ ht.ne' (by simpa [s] using congrArg Complex.im h)
  have hnorm_ge : t ≤ ‖s‖ := by simpa [s, abs_of_pos ht] using Complex.abs_im_le_norm s
  have harg : s.arg = π / 2 - Real.arctan (a / t) := arg_add_mul_I_of_pos ht
  have harctan : |Real.arctan (a / t)| ≤ π / 4 := by
    have h1 := abs_le.mp (show |a / t| ≤ 1 by rwa [abs_div, abs_of_pos ht, div_le_one ht])
    exact abs_le.mpr ⟨by rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_mono h1.1,
      by rw [← Real.arctan_one]; exact Real.arctan_mono h1.2⟩
  have harg_bound : |s.arg| ≤ π - π / 4 := by
    rw [harg, abs_le]; have h := abs_le.mp harctan; constructor <;> linarith [Real.pi_pos]
  have hcos_pos : 0 < 1 - Real.cos (π / 4) := one_sub_cos_pi_div_four_pos
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (by positivity)
    (by linarith [Real.pi_pos]) harg_bound hs0
  rw [show s.re = a by simp [s], show s.im = t by simp [s]] at hst
  have hst' := hst.trans (div_le_div_of_nonneg_left zero_le_two (by positivity)
    (mul_le_mul_of_nonneg_left hnorm_ge (by positivity)))
  have hlog_bound : |Real.log ‖s‖ - Real.log t| ≤ a ^ 2 / t ^ 2 / 2 := by
    have hdiff : Real.log ‖s‖ - Real.log t = Real.log (1 + a ^ 2 / t ^ 2) / 2 := by
      rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity),
        show Real.log t = Real.log (t ^ 2) / 2 by rw [Real.log_pow]; ring,
        ← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp; ring
    have hnn : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
      Real.log_nonneg (by linarith [div_nonneg (sq_nonneg a) (sq_nonneg t)])
    rw [hdiff, abs_of_nonneg (div_nonneg hnn zero_le_two)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)]
  have hatan_bound : |t * Real.arctan (a / t) - a| ≤ |a| ^ 3 / t ^ 2 := by
    rw [show t * Real.arctan (a / t) - a = t * (Real.arctan (a / t) - a / t) by field_simp,
      abs_mul, abs_of_pos ht]
    calc t * |Real.arctan (a / t) - a / t|
        ≤ t * |a / t| ^ 3 := mul_le_mul_of_nonneg_left (abs_arctan_sub_le (a / t)) ht.le
      _ = |a| ^ 3 / t ^ 2 := by rw [abs_div, abs_of_pos ht, div_pow]; field_simp
  have hmid : |(a - 1 / 2) * (Real.log ‖s‖ - Real.log t)| ≤ |a - 1 / 2| / 2 * (a ^ 2 / t ^ 2) := by
    rw [abs_mul]; nlinarith [abs_nonneg (a - 1 / 2)]
  rw [show Real.log ‖Gamma s‖ - ((a - 1 / 2) * Real.log t - π * t / 2 + Real.log (2 * π) / 2) =
      (Real.log ‖Gamma s‖ - ((a - 1 / 2) * Real.log ‖s‖ - t * s.arg - a + Real.log (2 * π) / 2)) +
      (a - 1 / 2) * (Real.log ‖s‖ - Real.log t) + (t * Real.arctan (a / t) - a) by rw [harg]; ring,
    ← sq_abs b]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_le
    (Real.log ‖Gamma s‖ - ((a - 1 / 2) * Real.log ‖s‖ - t * s.arg - a + Real.log (2 * π) / 2))
    ((a - 1 / 2) * (Real.log ‖s‖ - Real.log t))
  linarith

/-- Exact vertical-line Stirling limit: for every real `a`,
`‖Gamma (a + b * I)‖ / (√(2 * π) * |b| ^ (a - 1 / 2) * exp (-π * |b| / 2)) → 1` as `|b| → ∞`. -/
theorem tendsto_norm_Gamma_add_mul_I_div (a : ℝ) :
    Tendsto (fun b : ℝ ↦
      ‖Gamma (a + b * I)‖ /
        (Real.sqrt (2 * π) * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2)))
      (Filter.comap abs Filter.atTop) (𝓝 1) := by
  have hcos_pos : 0 < 1 - Real.cos (π / 4) := one_sub_cos_pi_div_four_pos
  have hlog : Tendsto (fun b : ℝ ↦
      Real.log ‖Gamma (a + b * I)‖ -
        ((a - 1 / 2) * Real.log |b| - π * |b| / 2 + Real.log (2 * π) / 2))
      (Filter.comap abs Filter.atTop) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun b : ℝ ↦
        2 / ((1 - Real.cos (π / 4)) ^ 3 * |b|) +
          |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) + |a| ^ 3 / b ^ 2) ?_ ?_
    · filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (max 1 |a|))] with b hb
      have hb' : max 1 |a| ≤ |b| := hb
      exact abs_log_norm_Gamma_add_mul_I_sub_le
        (abs_pos.mp (lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hb')))
        (le_trans (le_max_right _ _) hb')
    · have habs : Tendsto (fun b : ℝ ↦ |b|) (Filter.comap abs Filter.atTop) atTop := tendsto_comap
      have hsq : Tendsto (fun b : ℝ ↦ b ^ 2) (Filter.comap abs Filter.atTop) atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp habs).congr fun b ↦ sq_abs b
      have h1 := tendsto_const_nhds (x := (2 : ℝ)).div_atTop
        (Filter.Tendsto.const_mul_atTop (pow_pos hcos_pos 3) habs)
      have h2 := (tendsto_const_nhds (x := a ^ 2).div_atTop hsq).const_mul (|a - 1 / 2| / 2)
      have h3 := tendsto_const_nhds (x := |a| ^ 3).div_atTop hsq
      simpa using (h1.add h2).add h3
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (1 : ℝ))] with b hb
  have hb0 : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le one_pos hb)
  have hgn : 0 < ‖Gamma (a + b * I)‖ := norm_pos_iff.mpr (Gamma_add_mul_I_ne_zero hb0)
  simp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log hgn, exp_vertical_stirling_main a b hb0]

private lemma vertical_strip_tail_bounds {a₀ a₁ : ℝ} :
    let A := max |a₀| |a₁|
    let E := 2 / (1 - Real.cos (π / 4)) ^ 3 + (A + 1 / 2) / 2 * A ^ 2 + A ^ 3
    ∀ a ∈ Icc a₀ a₁, ∀ b : ℝ, max 1 A ≤ |b| →
      Real.sqrt (2 * π) * Real.exp (-E) * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) ≤
        ‖Gamma (a + b * I)‖ ∧
      ‖Gamma (a + b * I)‖ ≤
        Real.sqrt (2 * π) * Real.exp E * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) := by
  intro A E a ha b hbR
  have hb1 : 1 ≤ |b| := (le_max_left 1 A).trans hbR
  have hb0 : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le one_pos hb1)
  have haA : |a| ≤ A := abs_le.mpr
    ⟨by linarith [neg_abs_le a₀, le_max_left |a₀| |a₁|, ha.1],
     by linarith [le_abs_self a₁, le_max_right |a₀| |a₁|, ha.2]⟩
  have hcos_pos : 0 < 1 - Real.cos (π / 4) := one_sub_cos_pi_div_four_pos
  have hbsq : 1 ≤ b ^ 2 := by rw [← sq_abs]; nlinarith
  have h1 : 2 / ((1 - Real.cos (π / 4)) ^ 3 * |b|) ≤ 2 / (1 - Real.cos (π / 4)) ^ 3 := by
    rw [← div_div]; exact div_le_self (by positivity) hb1
  have h2 : |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) ≤ (A + 1 / 2) / 2 * A ^ 2 := by
    have ha12 : |a - 1 / 2| ≤ A + 1 / 2 := by
      have h := abs_le.mp haA
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hasq : a ^ 2 / b ^ 2 ≤ A ^ 2 :=
      (div_le_self (sq_nonneg a) hbsq).trans
        (by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) haA 2)
    have hA_nn : 0 ≤ A := (abs_nonneg a₀).trans (le_max_left _ _)
    exact mul_le_mul (by linarith) hasq (by positivity) (by positivity)
  have h3 : |a| ^ 3 / b ^ 2 ≤ A ^ 3 :=
    (div_le_self (by positivity) hbsq).trans (pow_le_pow_left₀ (abs_nonneg a) haA 3)
  have hE : |Real.log ‖Gamma (a + b * I)‖ -
      ((a - 1 / 2) * Real.log |b| - π * |b| / 2 + Real.log (2 * π) / 2)| ≤ E :=
    (abs_log_norm_Gamma_add_mul_I_sub_le hb0 (haA.trans ((le_max_right 1 A).trans hbR))).trans
      (by dsimp only [E]; linarith)
  have hgn : 0 < ‖Gamma (a + b * I)‖ := norm_pos_iff.mpr (Gamma_add_mul_I_ne_zero hb0)
  have ⟨hlo, hhi⟩ := abs_le.mp hE
  have hmain := exp_vertical_stirling_main a b hb0
  refine ⟨?_, ?_⟩
  · have h := Real.exp_le_exp.mpr (show
      ((a - 1 / 2) * Real.log |b| - π * |b| / 2 + Real.log (2 * π) / 2) + (-E) ≤
        Real.log ‖Gamma (a + b * I)‖ by linarith)
    rw [Real.exp_add, Real.exp_log hgn, hmain] at h; linarith
  · have h := Real.exp_le_exp.mpr (show
      Real.log ‖Gamma (a + b * I)‖ ≤
        ((a - 1 / 2) * Real.log |b| - π * |b| / 2 + Real.log (2 * π) / 2) + E by linarith)
    rw [Real.exp_add, Real.exp_log hgn, hmain] at h; linarith

/-- Uniform two-sided Stirling comparability on any compact vertical strip `a ∈ [a₀, a₁]` and
`1 ≤ |b|`: there exist positive constants `c₁, c₂` independent of `a` and `b` such that
`c₁ * |b| ^ (a - 1 / 2) * exp (-π * |b| / 2) ≤ ‖Gamma (a + b * I)‖ ≤
c₂ * |b| ^ (a - 1 / 2) * exp (-π * |b| / 2)`. -/
theorem exists_vertical_strip_Gamma_bounds (a₀ a₁ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ a ∈ Icc a₀ a₁, ∀ b : ℝ, 1 ≤ |b| →
        c₁ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) ≤ ‖Gamma (a + b * I)‖ ∧
        ‖Gamma (a + b * I)‖ ≤ c₂ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) := by
  rcases lt_or_ge a₁ a₀ with hlt | hle
  · exact ⟨1, 1, one_pos, one_pos, fun _ ha _ _ ↦ absurd (ha.1.trans ha.2) (not_le.mpr hlt)⟩
  set A : ℝ := max |a₀| |a₁|
  set R : ℝ := max 1 A
  set E : ℝ := 2 / (1 - Real.cos (π / 4)) ^ 3 + (A + 1 / 2) / 2 * A ^ 2 + A ^ 3
  let K : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ Icc 1 R
  let q : ℝ × ℝ → ℝ := fun p ↦
    ‖Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ / (p.2 ^ (p.1 - 1 / 2) * Real.exp (-π * p.2 / 2))
  have hK_nonempty : K.Nonempty :=
    ⟨(a₀, 1), left_mem_Icc.mpr hle, left_mem_Icc.mpr (le_max_left 1 A)⟩
  have hq_cont : ContinuousOn q K := by
    refine ContinuousOn.div ?_ ?_ (fun p hp ↦
      mul_ne_zero (Real.rpow_pos_of_pos (by linarith [hp.2.1]) _).ne' (Real.exp_pos _).ne')
    · refine ContinuousOn.norm (fun p hp ↦ ?_)
      have hp2 : p.2 ≠ 0 := by linarith [hp.2.1]
      have hd : DifferentiableAt ℂ Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I) :=
        Complex.differentiableAt_Gamma _ fun _ hm ↦ hp2 (by simpa using congrArg Complex.im hm)
      have harg_c : Continuous fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * I := by fun_prop
      exact (hd.continuousAt.comp (f := fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * I)
        harg_c.continuousAt).continuousWithinAt
    · exact ContinuousOn.mul
        (ContinuousOn.rpow continuousOn_snd (continuousOn_fst.sub continuousOn_const)
          (fun p hp ↦ Or.inl (by linarith [hp.2.1])))
        (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).div_const 2)).continuousOn
  have hq_pos : ∀ p ∈ K, 0 < q p := fun p hp ↦
    div_pos (norm_pos_iff.mpr (Gamma_add_mul_I_ne_zero (by linarith [hp.2.1])))
      (mul_pos (Real.rpow_pos_of_pos (by linarith [hp.2.1]) _) (Real.exp_pos _))
  obtain ⟨p_min, hp_minK, hp_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_nonempty hq_cont
  obtain ⟨p_max, hp_maxK, hp_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_nonempty hq_cont
  refine ⟨min (q p_min) (Real.sqrt (2 * π) * Real.exp (-E)),
    max (q p_max) (Real.sqrt (2 * π) * Real.exp E),
    lt_min (hq_pos p_min hp_minK) (by positivity),
    lt_max_of_lt_left (hq_pos p_max hp_maxK), fun a ha b hb ↦ ?_⟩
  have hden_pos : 0 < |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  rcases le_total |b| R with hleR | hgeR
  · have hlo : q p_min ≤ q (a, |b|) := hp_min ⟨ha, hb, hleR⟩
    have hhi : q (a, |b|) ≤ q p_max := hp_max ⟨ha, hb, hleR⟩
    dsimp only [q] at hlo hhi
    rw [norm_Gamma_add_abs_mul_I a b] at hlo hhi
    rw [mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hden_pos.le).trans
        ((le_div_iff₀ hden_pos).mp hlo),
      ((div_le_iff₀ hden_pos).mp hhi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le)⟩
  · have ⟨ht_lo, ht_hi⟩ := vertical_strip_tail_bounds a ha b hgeR
    rw [mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans (by linarith),
      (show ‖Gamma (a + b * I)‖ ≤ Real.sqrt (2 * π) * Real.exp E *
          (|b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2)) by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le)⟩

/-- Two-sided Stirling comparability on any single vertical line `Re s = a` (`a ∈ ℝ` arbitrary,
no sign restriction) for `1 ≤ |b|`. -/
theorem exists_vertical_Gamma_bounds (a : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ b : ℝ, 1 ≤ |b| →
        c₁ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) ≤ ‖Gamma (a + b * I)‖ ∧
        ‖Gamma (a + b * I)‖ ≤ c₂ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_vertical_strip_Gamma_bounds a a
  exact ⟨c₁, c₂, hc₁, hc₂, fun b hb ↦ h a (left_mem_Icc.mpr le_rfl) b hb⟩

end VerticalStirling

section VerticalGammaQuotients

/-- Exact asymptotic limit for vertical Gamma quotients: for all `a₁, a₂ ∈ ℝ`,
`‖Gamma (a₁ + b * I) / Gamma (a₂ + b * I)‖ / |b| ^ (a₁ - a₂) → 1` as `|b| → ∞`. -/
theorem tendsto_norm_Gamma_div_Gamma_add_mul_I (a₁ a₂ : ℝ) :
    Tendsto (fun b : ℝ ↦
      ‖Gamma (a₁ + b * I) / Gamma (a₂ + b * I)‖ / |b| ^ (a₁ - a₂))
      (Filter.comap abs Filter.atTop) (𝓝 1) := by
  have hq := (tendsto_norm_Gamma_add_mul_I_div a₁).div
    (tendsto_norm_Gamma_add_mul_I_div a₂) one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (1 : ℝ))] with b hb
  have hba : 0 < |b| := lt_of_lt_of_le one_pos hb
  have hrpow : |b| ^ (a₁ - 1 / 2) / |b| ^ (a₂ - 1 / 2) = |b| ^ (a₁ - a₂) := by
    rw [← Real.rpow_sub hba]; congr 1; ring
  have hsqrt : Real.sqrt (2 * π) ≠ 0 := by positivity
  have hexp : Real.exp (-π * |b| / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hr1 : |b| ^ (a₁ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  have hr2 : |b| ^ (a₂ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  dsimp only [Pi.div_apply]
  rw [norm_div, ← hrpow]
  field_simp

/-- Conjugate version of the vertical Gamma quotient limit: for all `a₁, a₂ ∈ ℝ`,
`‖Gamma (a₁ + b * I) / Gamma (a₂ - b * I)‖ / |b| ^ (a₁ - a₂) → 1` as `|b| → ∞`. -/
theorem tendsto_norm_Gamma_div_Gamma_sub_mul_I (a₁ a₂ : ℝ) :
    Tendsto (fun b : ℝ ↦
      ‖Gamma (a₁ + b * I) / Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ / |b| ^ (a₁ - a₂))
      (Filter.comap abs Filter.atTop) (𝓝 1) := by
  refine (tendsto_norm_Gamma_div_Gamma_add_mul_I a₁ a₂).congr fun b ↦ ?_
  rw [norm_div, norm_div, norm_Gamma_sub_mul_I]

/-- Two-sided polynomial comparability for vertical Gamma quotients: for all `a₁, a₂ ∈ ℝ`,
there exist `c₁, c₂ > 0` such that for all `b ∈ ℝ` with `1 ≤ |b|`,
`c₁ * |b| ^ (a₁ - a₂) ≤ ‖Gamma (a₁ + b * I) / Gamma (a₂ + b * I)‖ ≤ c₂ * |b| ^ (a₁ - a₂)`. -/
theorem exists_vertical_Gamma_div_bounds (a₁ a₂ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ b : ℝ, 1 ≤ |b| →
        c₁ * |b| ^ (a₁ - a₂) ≤ ‖Gamma (a₁ + b * I) / Gamma (a₂ + b * I)‖ ∧
        ‖Gamma (a₁ + b * I) / Gamma (a₂ + b * I)‖ ≤ c₂ * |b| ^ (a₁ - a₂) := by
  obtain ⟨l₁, u₁, hl₁, hu₁, h₁⟩ := exists_vertical_Gamma_bounds a₁
  obtain ⟨l₂, u₂, hl₂, hu₂, h₂⟩ := exists_vertical_Gamma_bounds a₂
  refine ⟨l₁ / u₂, u₁ / l₂, div_pos hl₁ hu₂, div_pos hu₁ hl₂, fun b hb ↦ ?_⟩
  have hba : 0 < |b| := by linarith
  have hb0 : b ≠ 0 := abs_pos.mp hba
  have ⟨h1_lo, h1_hi⟩ := h₁ b hb
  have ⟨h2_lo, h2_hi⟩ := h₂ b hb
  have hg2_pos : 0 < ‖Gamma (a₂ + b * I)‖ := norm_pos_iff.mpr (Gamma_add_mul_I_ne_zero hb0)
  have hrpow : |b| ^ (a₁ - 1 / 2) / |b| ^ (a₂ - 1 / 2) = |b| ^ (a₁ - a₂) := by
    rw [← Real.rpow_sub hba]; congr 1; ring
  rw [norm_div]
  constructor
  · calc l₁ / u₂ * |b| ^ (a₁ - a₂)
        = (l₁ * |b| ^ (a₁ - 1 / 2) * Real.exp (-π * |b| / 2)) /
            (u₂ * |b| ^ (a₂ - 1 / 2) * Real.exp (-π * |b| / 2)) := by
          rw [← hrpow]; field_simp
      _ ≤ ‖Gamma (a₁ + b * I)‖ / ‖Gamma (a₂ + b * I)‖ :=
          div_le_div₀ (by positivity) h1_lo hg2_pos h2_hi
  · calc ‖Gamma (a₁ + b * I)‖ / ‖Gamma (a₂ + b * I)‖
        ≤ (u₁ * |b| ^ (a₁ - 1 / 2) * Real.exp (-π * |b| / 2)) /
            (l₂ * |b| ^ (a₂ - 1 / 2) * Real.exp (-π * |b| / 2)) :=
          div_le_div₀ (by positivity) h1_hi (by positivity) h2_lo
      _ = u₁ / l₂ * |b| ^ (a₁ - a₂) := by rw [← hrpow]; field_simp

/-- Conjugate version of the vertical Gamma quotient bounds: for all `a₁, a₂ ∈ ℝ`,
there exist `c₁, c₂ > 0` such that for all `b ∈ ℝ` with `1 ≤ |b|`,
`c₁ * |b| ^ (a₁ - a₂) ≤ ‖Gamma (a₁ + b * I) / Gamma (a₂ - b * I)‖ ≤ c₂ * |b| ^ (a₁ - a₂)`. -/
theorem exists_vertical_Gamma_div_sub_bounds (a₁ a₂ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ b : ℝ, 1 ≤ |b| →
        c₁ * |b| ^ (a₁ - a₂) ≤ ‖Gamma (a₁ + b * I) / Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ ∧
        ‖Gamma (a₁ + b * I) / Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ ≤ c₂ * |b| ^ (a₁ - a₂) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_vertical_Gamma_div_bounds a₁ a₂
  refine ⟨c₁, c₂, hc₁, hc₂, fun b hb ↦ ?_⟩
  rw [norm_div, norm_Gamma_sub_mul_I, ← norm_div]
  exact h b hb

end VerticalGammaQuotients

section SharpnessWitnesses

/-- Negative sharpness witness: replacing `exp (-π * |b| / 2)` by the unsigned factor
`exp (-π * b / 2)` invalidates the lower Stirling bound on `1 ≤ |b|` for every `a ∈ ℝ`. -/
theorem not_exists_lower_bound_exp_neg_pi_mul_div_two (a : ℝ) :
    ¬ ∃ c > 0, ∀ b : ℝ, 1 ≤ |b| →
      c * |b| ^ (a - 1 / 2) * Real.exp (-π * b / 2) ≤ ‖Gamma (a + b * I)‖ := by
  rintro ⟨c, hc, hlow⟩
  obtain ⟨_, c₂, _, _, hup⟩ := exists_vertical_Gamma_bounds a
  set t : ℝ := max 1 (c₂ / c / π + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have habs_nt : 1 ≤ |-t| := by rw [abs_neg, abs_of_pos ht_pos]; exact le_max_left _ _
  have hcomb : c * t ^ (a - 1 / 2) * Real.exp (π * t / 2) ≤
      c₂ * t ^ (a - 1 / 2) * Real.exp (-π * t / 2) := by
    have hle := (hlow (-t) habs_nt).trans (hup (-t) habs_nt).2
    rwa [abs_neg, abs_of_pos ht_pos, show -π * -t / 2 = π * t / 2 by ring] at hle
  have hmul : c * Real.exp (π * t / 2) ≤ c₂ * Real.exp (-π * t / 2) :=
    le_of_mul_le_mul_left (by nlinarith) (Real.rpow_pos_of_pos ht_pos (a - 1 / 2))
  have hexp_le : c * Real.exp (π * t) ≤ c₂ := by
    have h := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (π * t / 2)).le
    rw [mul_left_comm, ← Real.exp_add, show π * t / 2 + π * t / 2 = π * t by ring,
      mul_left_comm, ← Real.exp_add, show π * t / 2 + -π * t / 2 = 0 by ring,
      Real.exp_zero, mul_one] at h
    exact h
  have hpt : c₂ / c + π ≤ π * t := by
    calc c₂ / c + π = π * (c₂ / c / π + 1) := by field_simp
      _ ≤ π * t := mul_le_mul_of_nonneg_left (le_max_right _ _) Real.pi_pos.le
  have hgt : c₂ / c < Real.exp (π * t) := by linarith [Real.add_one_le_exp (π * t), Real.pi_pos]
  exact not_le_of_gt ((div_lt_iff₀ hc).mp hgt) (by linarith)

/-- For every nonzero `b ∈ ℝ`, the perturbed modulus ratio `‖1 - b * I‖ / |b|` is strictly
greater than `1`. -/
theorem one_lt_norm_one_sub_mul_I_div_abs {b : ℝ} (hb : b ≠ 0) :
    1 < ‖(1 : ℂ) - b * I‖ / |b| := by
  have hba : 0 < |b| := abs_pos.mpr hb
  rw [one_lt_div hba, show (1 : ℂ) - (b : ℂ) * I = ((1 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_add_mul_I, ← Real.sqrt_sq hba.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; linarith)

/-- Sharpness witness for the reflection prefactor: for every nonzero `b ∈ ℝ`, replacing `|b|`
by `‖1 - b * I‖` strictly overshoots `‖Gamma (b * I) * Gamma (1 - b * I)‖`. -/
theorem norm_one_sub_mul_I_mul_norm_Gamma_sq_ne {b : ℝ} (hb : b ≠ 0) :
    ‖(1 : ℂ) - b * I‖ * ‖Gamma (b * I)‖ ^ 2 ≠ ‖Gamma (b * I) * Gamma (1 - b * I)‖ := by
  rw [← abs_mul_norm_Gamma_mul_I_sq hb]
  have hnorm_gt : |b| < ‖(1 : ℂ) - b * I‖ :=
    (one_lt_div (abs_pos.mpr hb)).mp (one_lt_norm_one_sub_mul_I_div_abs hb)
  have hgam_pos : 0 < ‖Gamma ((b : ℂ) * I)‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by simpa using Gamma_add_mul_I_ne_zero (a := 0) hb))
  exact (mul_lt_mul_of_pos_right hnorm_gt hgam_pos).ne'

end SharpnessWitnesses

end Complex
