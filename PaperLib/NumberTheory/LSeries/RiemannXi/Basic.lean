module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import Mathlib.NumberTheory.LSeries.HardyZ
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# The Riemann $\xi$-Function, Vertical-Strip Decay, and Vertical-Line Contour Shifting

This module defines the classical Riemann $\xi$-function and Hardy–Riemann $\Xi$-function
directly on top of `TauCeti.LFunctions.zetaEntireCompletion` and develops their analytic
properties, uniform exponential vertical-strip decay, vertical integrability, and general
vertical-line contour-shifting and single-pole residue theorems for `verticalLineIntegral`:

1. **Canonical definitions and basic symmetries**:
   $\xi(s) = \frac{1}{2}\,\text{zetaEntireCompletion}(s)$ (`riemannXi`) and
   $\Xi(\tau) = \xi(\frac{1}{2} + i\tau)$ (`riemannBigXi`), entireness, functional equations
   $\xi(1 - s) = \xi(s)$ and $\Xi(-\tau) = \Xi(\tau)$, Schwarz reflection
   $\xi(\overline{s}) = \overline{\xi(s)}$, reality on $\mathbb{R}$ and on the critical line,
   special values $\xi(0) = \xi(1) = \frac{1}{2}$ and $\mathrm{Re}\,\xi(\frac{1}{2}) > 0$,
   explicit Gamma–zeta factorizations, and zero equivalences with $\zeta(s)$ and Hardy's $Z(t)$.
2. **Uniform exponential decay and vertical integrability**:
   for every vertical strip $a \le \mathrm{Re}(s) \le b$ and every $\delta < \pi / 4$,
   $\|\xi(s)\| \le C e^{-\delta |\mathrm{Im}(s)|}$ uniformly on the strip
   (`exists_norm_riemannXi_le_exp_neg_mul`), yielding `Complex.VerticalIntegrable` for $\xi$,
   subexponentially and polynomially weighted products with $\xi$, $x^{-s}\xi(s)$ ($x > 0$), and
   $\xi(s) / (s - w)$ ($\mathrm{Re}(s) \ne \mathrm{Re}(w)$).
3. **Vertical-line contour shifting and simple-pole residues**:
   general Cauchy–Goursat contour shift `verticalLineIntegral_eq_of_differentiableOn_strip` and
   single simple-pole residue shift `verticalLineIntegral_sub_eq_of_simple_pole` for
   `verticalLineIntegral`, together with uniform-decay corollaries and direct applications to
   $\xi(s)$ and $\xi(s) / (s - w)$.

## Main declarations

- `riemannXi`, `riemannXi_def`, `two_mul_riemannXi`, `riemannBigXi`, `riemannBigXi_def`
- `differentiable_riemannXi`, `analyticOnNhd_riemannXi`, `continuous_riemannXi`,
  `differentiable_riemannBigXi`, `analyticOnNhd_riemannBigXi`, `continuous_riemannBigXi`
- `riemannXi_one_sub`, `riemannBigXi_neg`, `riemannXi_conj`, `riemannXi_ofReal_im_eq_zero`,
  `riemannBigXi_ofReal_im_eq_zero`
- `riemannXi_zero`, `riemannXi_one`, `riemannXi_half_ne_zero`, `riemannXi_half_re_pos`
- `riemannXi_eq_mul_completedRiemannZeta`, `riemannXi_eq_mul_Gamma_mul_riemannZeta`,
  `riemannXi_eq_zero_iff_riemannZeta_eq_zero`, `re_mem_Ioo_of_riemannXi_eq_zero`,
  `riemannBigXi_ofReal_eq_zero_iff_hardyZ`
- `exists_norm_riemannXi_le_exp_neg_mul`, `verticalIntegrable_riemannXi`,
  `verticalIntegrable_riemannXi_mul_of_norm_le`, `verticalIntegrable_mul_riemannXi_of_norm_le`,
  `verticalIntegrable_riemannXi_mul_of_poly_bound`, `verticalIntegrable_cpow_neg_mul_riemannXi`,
  `verticalIntegrable_riemannXi_div_sub`
- `verticalLineIntegral_eq_of_differentiableOn_strip`,
  `verticalLineIntegral_eq_of_differentiableOn_strip_of_uniform_decay`,
  `verticalLineIntegral_sub_eq_of_simple_pole`,
  `verticalLineIntegral_sub_eq_of_simple_pole_of_uniform_decay`,
  `verticalLineIntegral_riemannXi_eq`, `verticalLineIntegral_riemannXi_div_sub_eq`
-/

@[expose] public section

open Complex Real Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder Interval

/-! ### 1. Canonical definitions, analyticity, symmetries, special values, and zeros -/

section BasicProperties

/-- The Riemann $\xi$-function $\xi(s) = \frac{1}{2} s(s - 1) \pi^{-s/2} \Gamma(s/2) \zeta(s)$,
defined globally as $\frac{1}{2}$ times `TauCeti.LFunctions.zetaEntireCompletion`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * TauCeti.LFunctions.zetaEntireCompletion s

/-- Definitional unfolding of `riemannXi`. -/
theorem riemannXi_def (s : ℂ) :
    riemannXi s = (1 / 2 : ℂ) * TauCeti.LFunctions.zetaEntireCompletion s :=
  rfl

/-- Twice `riemannXi` equals `TauCeti.LFunctions.zetaEntireCompletion`. -/
@[simp, grind =]
theorem two_mul_riemannXi (s : ℂ) :
    2 * riemannXi s = TauCeti.LFunctions.zetaEntireCompletion s := by
  rw [riemannXi_def]
  ring

/-- The centered Riemann $\Xi$-function $\Xi(\tau) = \xi(\frac{1}{2} + i\tau)$. -/
noncomputable def riemannBigXi (τ : ℂ) : ℂ :=
  riemannXi (1 / 2 + τ * I)

/-- Definitional unfolding of `riemannBigXi`. -/
theorem riemannBigXi_def (τ : ℂ) :
    riemannBigXi τ = riemannXi (1 / 2 + τ * I) :=
  rfl

/-- `riemannXi` is an entire function. -/
@[fun_prop]
theorem differentiable_riemannXi : Differentiable ℂ riemannXi :=
  (differentiable_const (1 / 2 : ℂ)).mul TauCeti.LFunctions.differentiable_zetaEntireCompletion

/-- `riemannXi` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_riemannXi : AnalyticOnNhd ℂ riemannXi univ :=
  differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ

/-- `riemannXi` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_riemannXi : Continuous riemannXi :=
  differentiable_riemannXi.continuous

/-- `riemannBigXi` is an entire function. -/
@[fun_prop]
theorem differentiable_riemannBigXi : Differentiable ℂ riemannBigXi :=
  differentiable_riemannXi.comp
    ((differentiable_const (1 / 2 : ℂ)).add (differentiable_id.mul_const I))

/-- `riemannBigXi` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_riemannBigXi : AnalyticOnNhd ℂ riemannBigXi univ :=
  differentiable_riemannBigXi.differentiableOn.analyticOnNhd isOpen_univ

/-- `riemannBigXi` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_riemannBigXi : Continuous riemannBigXi :=
  differentiable_riemannBigXi.continuous

/-- Functional equation $\xi(1 - s) = \xi(s)$. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi_def, riemannXi_def, TauCeti.LFunctions.zetaEntireCompletion_one_sub]

/-- Evenness $\Xi(-\tau) = \Xi(\tau)$ of the centered Riemann $\Xi$-function. -/
theorem riemannBigXi_neg (τ : ℂ) : riemannBigXi (-τ) = riemannBigXi τ := by
  rw [riemannBigXi_def, riemannBigXi_def,
    show (1 / 2 : ℂ) + -τ * I = 1 - (1 / 2 + τ * I) by ring, riemannXi_one_sub]

/-- Schwarz reflection symmetry $\xi(\overline{s}) = \overline{\xi(s)}$. -/
theorem riemannXi_conj (s : ℂ) :
    riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s) := by
  rw [riemannXi_def, riemannXi_def, map_mul, ExplicitPrimeAbundancy.zetaEntireCompletion_conj]
  congr 1
  simp [map_ofNat]

/-- `riemannXi` takes real values on the real axis. -/
theorem riemannXi_ofReal_im_eq_zero (x : ℝ) : (riemannXi (x : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← riemannXi_conj, Complex.conj_ofReal]

/-- `riemannBigXi` takes real values on the real axis (equivalently, $\xi$ is real on the
critical line $\mathrm{Re}(s) = \frac{1}{2}$). -/
theorem riemannBigXi_ofReal_im_eq_zero (t : ℝ) : (riemannBigXi (t : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [riemannBigXi_def, ← riemannXi_conj]
  have hconj : starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * I) = 1 - ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    simp [map_ofNat]
    ring
  rw [hconj, riemannXi_one_sub]

/-- Special value $\xi(0) = \frac{1}{2}$. -/
@[simp]
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi_def]

/-- Special value $\xi(1) = \frac{1}{2}$. -/
@[simp]
theorem riemannXi_one : riemannXi 1 = 1 / 2 := by
  simp [riemannXi_def]

/-- Nonvanishing at the center of symmetry: $\xi(\frac{1}{2}) \ne 0$. -/
theorem riemannXi_half_ne_zero : riemannXi (1 / 2) ≠ 0 := by
  rw [riemannXi_def]
  exact mul_ne_zero (by norm_num) ExplicitPrimeAbundancy.zetaEntireCompletion_half_ne_zero

/-- Away from $s = 0$ and $s = 1$, $\xi(s) = \frac{1}{2} s(s - 1)\Lambda(s)$. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  rw [riemannXi_def, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1]
  ring

/-- Away from $s = 0$, $s = 1$, and the nonpositive even integers $s = -2n$ ($n \in \mathbb{N}$),
$\xi(s) = (s - 1)\pi^{-s/2}\Gamma(1 + s/2)\zeta(s)$. -/
theorem riemannXi_eq_mul_Gamma_mul_riemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsneg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    riemannXi s =
      (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (1 + s / 2) * riemannZeta s := by
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
  have hG_ne : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hsneg)
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  have hcomp : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hG_ne]
  have hGam : Complex.Gamma (1 + s / 2) = (s / 2) * Complex.Gamma (s / 2) := by
    rw [add_comm, Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)]
  rw [hcomp, Gammaℝ_def, hGam]
  ring

/-- Strict positivity of the real value $\xi(\frac{1}{2}) > 0$. -/
theorem riemannXi_half_re_pos : 0 < (riemannXi (1 / 2)).re := by
  have h0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have hneg : ∀ n : ℕ, (1 / 2 : ℂ) / 2 ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [div_ofNat_re, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannXi_eq_mul_Gamma_mul_riemannZeta h0 h1 hneg]
  have hpi : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ) / 2) = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) / 2 = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow Real.pi_pos.le]
  have hGam : Complex.Gamma (1 + (1 / 2 : ℂ) / 2) = ((Real.Gamma (5 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (1 / 2 : ℂ) / 2 = ((5 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
  have hcoef : ((1 / 2 : ℂ) - 1) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ) / 2) *
      Complex.Gamma (1 + (1 / 2 : ℂ) / 2) =
      ((-(1 / 2 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (5 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [hpi, hGam]
    push_cast
    ring
  rw [hcoef, Complex.re_ofReal_mul]
  have hζ_lt : riemannZeta ((1 / 2 : ℝ) : ℂ) < 0 :=
    TauCeti.riemannZeta_lt_zero (by norm_num) (by norm_num)
  have hζ_re : (riemannZeta (1 / 2 : ℂ)).re < 0 := by
    have hlt := (Complex.lt_def.mp hζ_lt).1
    simpa using hlt
  have hfac_neg : -(1 / 2 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (5 / 4 : ℝ) < 0 := by
    have h1' : 0 < Real.pi ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
    have h2' : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    nlinarith
  exact mul_pos_of_neg_of_neg hfac_neg hζ_re

/-- Inside the open critical strip $0 < \mathrm{Re}(s) < 1$, $\xi(s) = 0$ if and only if
$\zeta(s) = 0$. -/
theorem riemannXi_eq_zero_iff_riemannZeta_eq_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannXi s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at h0
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at h1
  have hsneg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [div_ofNat_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannXi_eq_mul_Gamma_mul_riemannZeta hs0 hs1 hsneg]
  have hpre : (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (1 + s / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs1) ?_) ?_
    · rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [hpre]

/-- Every zero of `riemannXi` lies in the open critical strip $0 < \mathrm{Re}(s) < 1$. -/
theorem re_mem_Ioo_of_riemannXi_eq_zero {s : ℂ} (hs : riemannXi s = 0) :
    0 < s.re ∧ s.re < 1 := by
  have hcomp : TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
    rw [← two_mul_riemannXi, hs, mul_zero]
  have hstrip := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hcomp
  exact ⟨hstrip.1, hstrip.2.1⟩

/-- Real zeros of $\Xi(t)$ coincide with the zeros of Hardy's $Z$-function $Z(t)$. -/
theorem riemannBigXi_ofReal_eq_zero_iff_hardyZ (t : ℝ) :
    riemannBigXi (t : ℂ) = 0 ↔ hardyZ t = 0 := by
  rw [riemannBigXi_def,
    riemannXi_eq_zero_iff_riemannZeta_eq_zero (by simp) (by simp; norm_num),
    hardyZ_eq_zero_iff]

end BasicProperties

/-! ### 2. Uniform exponential vertical-strip decay and vertical integrability -/

section VerticalDecay

/-- Elementary polynomial-vs-exponential domination: for `η > 0`, `k : ℕ`, and `u ≥ 0`,
`u ^ k ≤ k! * η⁻¹ ^ k * exp (η * u)`. -/
private lemma pow_le_factorial_mul_inv_pow_mul_exp {η u : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k ≤ (k.factorial : ℝ) * η⁻¹ ^ k * Real.exp (η * u) := by
  have hpow := Real.pow_div_factorial_le_exp (η * u) (mul_nonneg hη.le hu) k
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul := mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ (k.factorial : ℝ) * η⁻¹ ^ k)
  have hcancel : (k.factorial : ℝ) * η⁻¹ ^ k * ((η * u) ^ k / (k.factorial : ℝ)) = u ^ k := by
    rw [mul_pow]
    have hη_cancel : η⁻¹ ^ k * η ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hη.ne', one_pow]
    field_simp [hfac]
    linear_combination u ^ k * hη_cancel
  linarith

/-- Uniform Stirling bound for `Γ(s / 2)` on `1/2 ≤ Re s ≤ B` (`1 ≤ B`) and `|Im s| ≥ 2`. -/
private lemma norm_Gamma_half_le_of_half_le_re {B : ℝ} (hB : 1 ≤ B) {s : ℂ}
    (hs_lo : (1 / 2 : ℝ) ≤ s.re) (hs_hi : s.re ≤ B) (him2 : 2 ≤ |s.im|) :
    ‖Complex.Gamma (s / 2)‖ ≤
      Real.exp (Real.pi * B / 4 + 3) * (|s.im| + B + 2) ^ ⌈B⌉₊ *
        Real.exp (-(Real.pi / 4) * |s.im|) := by
  set w : ℂ := s / 2
  set m : ℕ := ⌈B⌉₊
  have hw_re_lo : (1 / 4 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_re_hi : w.re ≤ B / 2 := by simp [w]; linarith
  have hw_im : |w.im| = |s.im| / 2 := by simp [w, abs_div]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re_lo; norm_num at hw_re_lo
  have hnw_lo : 1 ≤ ‖w‖ := by linarith [Complex.abs_im_le_norm w]
  have hnw_hi : ‖w‖ ≤ |s.im| + B + 2 := by
    have hre_abs : |w.re| ≤ B / 2 := abs_le.mpr ⟨by linarith, hw_re_hi⟩
    linarith [Complex.norm_le_abs_re_add_abs_im w, abs_nonneg s.im]
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ w.re)]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg hw0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hG_pos : 0 < ‖Complex.Gamma w‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have him_arg : w.im * w.arg = |w.im| * |w.arg| := by
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
    · rw [abs_of_nonpos h, abs_of_nonpos (by
        rcases eq_or_lt_of_le h with h0' | hlt
        · exact (Complex.arg_eq_zero_iff.mpr ⟨by linarith, h0'⟩).le
        · exact (Complex.arg_neg_iff.mpr hlt).le)]
      ring
  have harg_decay : -w.im * w.arg ≤ -(Real.pi / 4) * |s.im| + Real.pi * B / 4 := by
    have hstep := ExplicitPrimeAbundancy.abs_im_mul_pi_div_two_sub_abs_arg_le
      (by linarith : 0 < w.re)
    have h1 : (Real.pi / 2) * w.re ≤ Real.pi * B / 4 := by nlinarith [Real.pi_pos]
    have h2 : |w.im| * (Real.pi / 2) = (Real.pi / 4) * |s.im| := by rw [hw_im]; ring
    nlinarith
  have hlogG_le : Real.log ‖Complex.Gamma w‖ ≤
      (m : ℝ) * Real.log (|s.im| + B + 2) +
        (-(Real.pi / 4) * |s.im| + (Real.pi * B / 4 + 3)) := by
    have hupper := (abs_le.mp hst).2
    have hterm1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ (m : ℝ) * Real.log (|s.im| + B + 2) :=
      calc (w.re - 1 / 2) * Real.log ‖w‖
          ≤ (m : ℝ) * Real.log ‖w‖ :=
            mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil B]) (Real.log_nonneg hnw_lo)
        _ ≤ (m : ℝ) * Real.log (|s.im| + B + 2) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hnw_hi) (Nat.cast_nonneg m)
    have h2div : 2 / ‖w‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 1 := by
      have h2pi_le : 2 * Real.pi ≤ Real.exp 2 := by
        have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.pi_lt_d2]
      have := Real.log_le_log (by positivity) h2pi_le
      rw [Real.log_exp] at this
      linarith
    linarith
  rw [← Real.exp_log hG_pos]
  have hpow_eq : Real.exp ((m : ℝ) * Real.log (|s.im| + B + 2)) = (|s.im| + B + 2) ^ m := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
  calc Real.exp (Real.log ‖Complex.Gamma w‖)
      ≤ Real.exp ((m : ℝ) * Real.log (|s.im| + B + 2) +
          (-(Real.pi / 4) * |s.im| + (Real.pi * B / 4 + 3))) := Real.exp_le_exp.mpr hlogG_le
    _ = (|s.im| + B + 2) ^ m *
          (Real.exp (-(Real.pi / 4) * |s.im|) * Real.exp (Real.pi * B / 4 + 3)) := by
        rw [Real.exp_add, Real.exp_add, hpow_eq]
    _ = Real.exp (Real.pi * B / 4 + 3) * (|s.im| + B + 2) ^ m *
          Real.exp (-(Real.pi / 4) * |s.im|) := by ring

/-- Uniform exponential decay of `riemannXi` on the right-half strip `1/2 ≤ Re s ≤ B`
(with `1 ≤ B`) for any decay rate `δ < π / 4`. -/
private lemma exists_norm_riemannXi_le_exp_of_half_le_re {B δ : ℝ} (hB : 1 ≤ B)
    (hδ : δ < Real.pi / 4) :
    ∃ C > 0, ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖riemannXi s‖ ≤ C * Real.exp (-δ * |s.im|) := by
  have hcont_f : Continuous (fun s : ℂ ↦ ‖riemannXi s‖ * Real.exp (δ * |s.im|)) :=
    (continuous_norm.comp continuous_riemannXi).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp Complex.continuous_im)))
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (f := fun s : ℂ ↦ ‖riemannXi s‖ * Real.exp (δ * |s.im|)) hcont_f.continuousOn
  set η : ℝ := Real.pi / 4 - δ
  have hη : 0 < η := sub_pos.mpr hδ
  set m : ℕ := ⌈B⌉₊
  set k : ℕ := m + 4
  set C₂ : ℝ := 200 * Real.exp (Real.pi * B / 4 + 3) *
    ((k.factorial : ℝ) * η⁻¹ ^ k * Real.exp (η * (B + 2)))
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨max (max C₁ 1) C₂, lt_of_lt_of_le hC₂_pos (le_max_right _ _), fun s hs_lo hs_hi ↦ ?_⟩
  by_cases him : |s.im| ≤ 2
  · have hbd : ‖riemannXi s‖ * Real.exp (δ * |s.im|) ≤ C₁ := by
      have h := hC₁ s ⟨⟨hs_lo, hs_hi⟩, abs_le.mp him⟩
      rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at h
    have hC₁_le : C₁ ≤ max (max C₁ 1) C₂ := (le_max_left C₁ 1).trans (le_max_left _ _)
    calc ‖riemannXi s‖
        = (‖riemannXi s‖ * Real.exp (δ * |s.im|)) * Real.exp (-δ * |s.im|) := by
          rw [mul_assoc, ← Real.exp_add, show δ * |s.im| + -δ * |s.im| = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ max (max C₁ 1) C₂ * Real.exp (-δ * |s.im|) :=
          mul_le_mul_of_nonneg_right (hbd.trans hC₁_le) (Real.exp_pos _).le
  · push Not at him
    have him2 : 2 ≤ |s.im| := him.le
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_lo; norm_num at hs_lo
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at him2; norm_num at him2
    have hcomp : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
      rw [riemannZeta_def_of_ne_zero hs0,
        mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, hcomp, Gammaℝ_def]
    have hre_abs : |s.re| ≤ B := abs_le.mpr ⟨by linarith, hs_hi⟩
    have hns : ‖s‖ ≤ |s.im| + B + 2 := by linarith [Complex.norm_le_abs_re_add_abs_im s]
    have hns1 : ‖s - 1‖ ≤ |s.im| + B + 2 := by
      have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
      linarith [norm_sub_le s (1 : ℂ), h1, Complex.norm_le_abs_re_add_abs_im s]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
      simp only [div_ofNat_re, neg_re]; linarith
    have hζ_le : ‖riemannZeta s‖ ≤ 200 * (|s.im| + B + 2) ^ 2 := by
      have hζ := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_neg_half_le_re
        (by linarith : -(1 / 2 : ℝ) ≤ s.re) him2
      nlinarith [abs_nonneg s.im]
    have hGam_le := norm_Gamma_half_le_of_half_le_re hB hs_lo hs_hi him2
    have hpoly_exp : (|s.im| + B + 2) ^ k * Real.exp (-(Real.pi / 4) * |s.im|) ≤
        ((k.factorial : ℝ) * η⁻¹ ^ k * Real.exp (η * (B + 2))) * Real.exp (-δ * |s.im|) := by
      have hdom := pow_le_factorial_mul_inv_pow_mul_exp hη (by positivity : 0 ≤ |s.im| + B + 2) k
      have hexp_split : Real.exp (η * (|s.im| + B + 2)) * Real.exp (-(Real.pi / 4) * |s.im|) =
          Real.exp (η * (B + 2)) * Real.exp (-δ * |s.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [η]; ring
      calc (|s.im| + B + 2) ^ k * Real.exp (-(Real.pi / 4) * |s.im|)
          ≤ ((k.factorial : ℝ) * η⁻¹ ^ k * Real.exp (η * (|s.im| + B + 2))) *
              Real.exp (-(Real.pi / 4) * |s.im|) :=
            mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le
        _ = ((k.factorial : ℝ) * η⁻¹ ^ k * Real.exp (η * (B + 2))) * Real.exp (-δ * |s.im|) := by
            rw [mul_assoc, hexp_split]; ring
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hprod_le :
        ‖(1 / 2 : ℂ) * s * (s - 1) * ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
          riemannZeta s)‖ ≤
          200 * Real.exp (Real.pi * B / 4 + 3) *
            ((|s.im| + B + 2) ^ k * Real.exp (-(Real.pi / 4) * |s.im|)) := by
      simp only [norm_mul]
      calc ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ *
              (‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ * ‖riemannZeta s‖)
          ≤ 1 * (|s.im| + B + 2) * (|s.im| + B + 2) *
              (1 * (Real.exp (Real.pi * B / 4 + 3) * (|s.im| + B + 2) ^ m *
                Real.exp (-(Real.pi / 4) * |s.im|)) * (200 * (|s.im| + B + 2) ^ 2)) := by
            gcongr
        _ = 200 * Real.exp (Real.pi * B / 4 + 3) *
              ((|s.im| + B + 2) ^ k * Real.exp (-(Real.pi / 4) * |s.im|)) := by
            simp only [k, pow_add]; ring
    calc ‖(1 / 2 : ℂ) * s * (s - 1) *
            ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s)‖
        ≤ 200 * Real.exp (Real.pi * B / 4 + 3) *
            ((|s.im| + B + 2) ^ k * Real.exp (-(Real.pi / 4) * |s.im|)) := hprod_le
      _ ≤ 200 * Real.exp (Real.pi * B / 4 + 3) *
            (((k.factorial : ℝ) * η⁻¹ ^ k * Real.exp (η * (B + 2))) *
              Real.exp (-δ * |s.im|)) :=
          mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
      _ = C₂ * Real.exp (-δ * |s.im|) := by simp only [C₂]; ring
      _ ≤ max (max C₁ 1) C₂ * Real.exp (-δ * |s.im|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Uniform exponential vertical-strip decay of `riemannXi`.** For any vertical strip
$a \le \mathrm{Re}(s) \le b$ and any decay exponent $\delta < \pi / 4$, there exists $C > 0$ such
that $\|\xi(s)\| \le C e^{-\delta |\mathrm{Im}(s)|}$ for all $s$ in the strip. -/
theorem exists_norm_riemannXi_le_exp_neg_mul {a b δ : ℝ} (hδ : δ < Real.pi / 4) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖riemannXi s‖ ≤ C * Real.exp (-δ * |s.im|) := by
  set B : ℝ := max (max b (1 - a)) 1
  obtain ⟨C, hC, hbd⟩ := exists_norm_riemannXi_le_exp_of_half_le_re (B := B) (le_max_right _ _) hδ
  refine ⟨C, hC, fun s ha hb ↦ ?_⟩
  rcases le_total (1 / 2 : ℝ) s.re with hs | hs
  · exact hbd s hs (hb.trans ((le_max_left b (1 - a)).trans (le_max_left _ _)))
  · rw [← riemannXi_one_sub]
    have him : |(1 - s).im| = |s.im| := by simp
    have h1s_lo : (1 / 2 : ℝ) ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
    have h1s_hi : (1 - s).re ≤ B := by
      simp only [sub_re, one_re]
      have h1a : 1 - a ≤ B := (le_max_right b (1 - a)).trans (le_max_left _ _)
      linarith
    rw [← him]
    exact hbd (1 - s) h1s_lo h1s_hi

/-- Vertical integrability of `riemannXi s * g s` along $\mathrm{Re}(s) = \sigma$ whenever `g` is
a.e. strongly measurable on the line and grows at most subexponentially with rate
$\delta < \pi / 4$: $\|g(\sigma + i t)\| \le C e^{\delta |t|}$. -/
theorem verticalIntegrable_riemannXi_mul_of_norm_le {g : ℂ → ℂ} {σ δ C : ℝ}
    (hδ : δ < Real.pi / 4)
    (hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) volume)
    (hg_bound : ∀ y : ℝ, ‖g ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (δ * |y|)) :
    Complex.VerticalIntegrable (fun s ↦ riemannXi s * g s) σ := by
  set δ' : ℝ := (δ + Real.pi / 4) / 2
  have hδ'_lt : δ' < Real.pi / 4 := by dsimp only [δ']; linarith
  have hrate : 0 < δ' - δ := by dsimp only [δ']; linarith
  obtain ⟨C₁, hC₁, hξ⟩ := exists_norm_riemannXi_le_exp_neg_mul (a := σ) (b := σ) hδ'_lt
  have hC_nn : 0 ≤ C := by
    have h0 := hg_bound 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hrate).const_mul (C₁ * C)).mono' ?_ ?_
  · exact (continuous_riemannXi.comp (by fun_prop)).aestronglyMeasurable.mul hg_meas
  · refine Eventually.of_forall fun y ↦ ?_
    have hξy := hξ ((σ : ℂ) + (y : ℂ) * I) (by simp) (by simp)
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero, zero_add] at hξy
    rw [norm_mul]
    calc ‖riemannXi ((σ : ℂ) + (y : ℂ) * I)‖ * ‖g ((σ : ℂ) + (y : ℂ) * I)‖
        ≤ (C₁ * Real.exp (-δ' * |y|)) * (C * Real.exp (δ * |y|)) :=
          mul_le_mul hξy (hg_bound y) (norm_nonneg _) (mul_nonneg hC₁.le (Real.exp_pos _).le)
      _ = C₁ * C * Real.exp (-(δ' - δ) * |y|) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring

/-- Vertical integrability of `g s * riemannXi s` along $\mathrm{Re}(s) = \sigma$ under
subexponential growth $\|g(\sigma + i t)\| \le C e^{\delta |t|}$ with $\delta < \pi / 4$. -/
theorem verticalIntegrable_mul_riemannXi_of_norm_le {g : ℂ → ℂ} {σ δ C : ℝ}
    (hδ : δ < Real.pi / 4)
    (hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) volume)
    (hg_bound : ∀ y : ℝ, ‖g ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (δ * |y|)) :
    Complex.VerticalIntegrable (fun s ↦ g s * riemannXi s) σ := by
  refine (verticalIntegrable_riemannXi_mul_of_norm_le hδ hg_meas hg_bound).congr
    (Eventually.of_forall fun y ↦ mul_comm _ _)

/-- Vertical integrability of `riemannXi s * g s` along $\mathrm{Re}(s) = \sigma$ whenever `g` has
at most polynomial growth $\|g(\sigma + i t)\| \le C (1 + |t|)^k$ ($k \in \mathbb{N}$). -/
theorem verticalIntegrable_riemannXi_mul_of_poly_bound {g : ℂ → ℂ} {σ C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) volume)
    (hg_bound : ∀ y : ℝ, ‖g ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ k) :
    Complex.VerticalIntegrable (fun s ↦ riemannXi s * g s) σ := by
  have hC_nn : 0 ≤ C := by
    have h0 := hg_bound 0
    simp only [abs_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hδ : (1 / 2 : ℝ) < Real.pi / 4 := by linarith [Real.pi_gt_three]
  refine verticalIntegrable_riemannXi_mul_of_norm_le
    (C := C * (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (1 / 2)) hδ hg_meas fun y ↦ ?_
  have hpow := pow_le_factorial_mul_inv_pow_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 ≤ 1 + |y|) k
  have h2 : ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
  rw [h2] at hpow
  calc ‖g ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ C * (1 + |y|) ^ k := hg_bound y
    _ ≤ C * ((k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp ((1 / 2 : ℝ) * (1 + |y|))) :=
        mul_le_mul_of_nonneg_left hpow hC_nn
    _ = C * (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (1 / 2) * Real.exp ((1 / 2 : ℝ) * |y|) := by
        rw [mul_add, mul_one, Real.exp_add]
        ring

/-- `riemannXi` is vertically integrable on every vertical line $\mathrm{Re}(s) = \sigma$. -/
theorem verticalIntegrable_riemannXi (σ : ℝ) : Complex.VerticalIntegrable riemannXi σ := by
  have h := verticalIntegrable_riemannXi_mul_of_norm_le (g := fun _ ↦ (1 : ℂ)) (σ := σ) (δ := 0)
    (C := 1) (by linarith [Real.pi_pos]) aestronglyMeasurable_const (fun _ ↦ by simp)
  exact h.congr (Eventually.of_forall fun _ ↦ mul_one _)

/-- For $x > 0$ and any $\sigma \in \mathbb{R}$, $s \mapsto x^{-s}\xi(s)$ is vertically integrable
along $\mathrm{Re}(s) = \sigma$. -/
theorem verticalIntegrable_cpow_neg_mul_riemannXi {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    Complex.VerticalIntegrable (fun s ↦ (x : ℂ) ^ (-s) * riemannXi s) σ := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hcont : Continuous (fun y : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I))) := by
    have heq : (fun y : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I))) =
        fun y : ℝ ↦ Complex.exp (Complex.log (x : ℂ) * (-((σ : ℂ) + (y : ℂ) * I))) := by
      ext y
      exact Complex.cpow_def_of_ne_zero hx_ne _
    rw [heq]
    fun_prop
  refine verticalIntegrable_mul_riemannXi_of_norm_le (δ := 0) (C := x ^ (-σ))
    (by linarith [Real.pi_pos]) hcont.aestronglyMeasurable fun y ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- For $\sigma \ne \mathrm{Re}(w)$, $s \mapsto \xi(s) / (s - w)$ is vertically integrable along
$\mathrm{Re}(s) = \sigma$. -/
theorem verticalIntegrable_riemannXi_div_sub {σ : ℝ} {w : ℂ} (hσ : σ ≠ w.re) :
    Complex.VerticalIntegrable (fun s ↦ riemannXi s / (s - w)) σ := by
  have hdist : 0 < |σ - w.re| := abs_pos.mpr (sub_ne_zero.mpr hσ)
  have hne : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * I - w ≠ 0 := fun y h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re] at hre
    exact hσ (sub_eq_zero.mp hre)
  have hcont : Continuous (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - w)⁻¹) :=
    Continuous.inv₀ (by fun_prop) hne
  have h := verticalIntegrable_riemannXi_mul_of_norm_le (g := fun s ↦ (s - w)⁻¹) (σ := σ)
    (δ := 0) (C := |σ - w.re|⁻¹) (by linarith [Real.pi_pos]) hcont.aestronglyMeasurable fun y ↦ ?_
  · exact h.congr (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
  · simp only [zero_mul, Real.exp_zero, mul_one, norm_inv]
    refine inv_anti₀ hdist ?_
    have hre_le := Complex.abs_re_le_norm ((σ : ℂ) + (y : ℂ) * I - w)
    simpa using hre_le

end VerticalDecay

/-! ### 3. General vertical-line contour shifting and simple-pole residues -/

section ContourShifting

/-- Helper: pass from a constant rectangle boundary integral `2 * π * I * R` for all sufficiently
large heights `T` to `verticalLineIntegral b f - verticalLineIntegral a f = R`. -/
private lemma verticalLineIntegral_sub_of_rect_boundary_eq {a b : ℝ} {f : ℂ → ℂ} {R : ℂ}
    (hint_a : Complex.VerticalIntegrable f a)
    (hint_b : Complex.VerticalIntegrable f b)
    (htop : Tendsto (fun T : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0))
    (hrect : ∀ᶠ T : ℝ in atTop,
      (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)) = 2 * (Real.pi : ℂ) * I * R) :
    verticalLineIntegral b f - verticalLineIntegral a f = R := by
  have hlim_a : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have hlim_b : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have hlim_total := ((hbot.sub htop).add (hlim_b.const_mul I)).sub (hlim_a.const_mul I)
  have hlim_const : Tendsto
      (fun T : ℝ ↦ (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I * R)) :=
    tendsto_const_nhds.congr' (hrect.mono fun _ h ↦ h.symm)
  have hlimit_eq := tendsto_nhds_unique hlim_total hlim_const
  simp only [sub_self, zero_add] at hlimit_eq
  rw [verticalLineIntegral_def, verticalLineIntegral_def]
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ h2piI
  calc 2 * (Real.pi : ℂ) * I *
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)))
      = I * (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
          I * (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) := by
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
        field_simp [h2pi]
    _ = 2 * (Real.pi : ℂ) * I * R := hlimit_eq

/-- **Vertical-line Cauchy–Goursat contour shift.** If $a \le b$, $f$ is continuous on the closed
vertical strip $\{z : a \le \mathrm{Re}(z) \le b\}$, complex differentiable on the open strip
$\{z : a < \mathrm{Re}(z) < b\}$, vertically integrable along $\mathrm{Re}(z) = a$ and
$\mathrm{Re}(z) = b$, and the horizontal segments $\int_a^b f(x \pm i T)\,dx$ tend to $0$ as
$T \to +\infty$, then `verticalLineIntegral a f = verticalLineIntegral b f`. -/
theorem verticalLineIntegral_eq_of_differentiableOn_strip {a b : ℝ} {f : ℂ → ℂ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hint_a : Complex.VerticalIntegrable f a)
    (hint_b : Complex.VerticalIntegrable f b)
    (htop : Tendsto (fun T : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ ↦ ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0)) :
    verticalLineIntegral a f = verticalLineIntegral b f := by
  have hsub : verticalLineIntegral b f - verticalLineIntegral a f = 0 := by
    refine verticalLineIntegral_sub_of_rect_boundary_eq hint_a hint_b htop hbot ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
    set w : ℂ := (b : ℂ) + (T : ℂ) * I
    have hz_re : z.re = a := by simp [z]
    have hw_re : w.re = b := by simp [w]
    have hz_im : z.im = -T := by simp [z]
    have hw_im : w.im = T := by simp [w]
    have hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
      hcont.mono fun u hu ↦ by
        have hre : u.re ∈ Icc a b := by simpa [hz_re, hw_re, uIcc_of_le hab] using hu.1
        exact ⟨hre.1, hre.2⟩
    have hd : DifferentiableOn ℂ f
        (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) :=
      hdiff.mono fun u hu ↦ by
        have hre : u.re ∈ Ioo a b := by
          simpa [hz_re, hw_re, min_eq_left hab, max_eq_right hab] using hu.1
        exact ⟨hre.1, hre.2⟩
    have hcg := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f z w hc hd
    simpa only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul, mul_zero] using hcg
  exact (sub_eq_zero.mp hsub).symm

/-- Helper: uniform vanishing of a horizontal segment integrand on `x ∈ [a, b]` implies the
horizontal interval integral tends to `0`. -/
private lemma tendsto_intervalIntegral_zero_of_uniform_bound {a b : ℝ} {F : ℝ → ℝ → ℂ} {B : ℝ → ℝ}
    (hab : a ≤ b) (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ T in atTop, ∀ x ∈ Icc a b, ‖F T x‖ ≤ B T) :
    Tendsto (fun T : ℝ ↦ ∫ x in a..b, F T x) atTop (𝓝 0) := by
  have hlim_B : Tendsto (fun T : ℝ ↦ B T * |b - a|) atTop (𝓝 0) := by
    simpa using hB.mul_const |b - a|
  refine squeeze_zero_norm' ?_ hlim_B
  filter_upwards [hbound] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
    hT x (by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩)

/-- **Vertical-line contour shift under uniform horizontal decay.** Specialization of
`verticalLineIntegral_eq_of_differentiableOn_strip` when `‖f (x ± i T)‖ ≤ B T` uniformly for
`x ∈ [a, b]` with `B T → 0` as `T → +∞`. -/
theorem verticalLineIntegral_eq_of_differentiableOn_strip_of_uniform_decay
    {a b : ℝ} {f : ℂ → ℂ} {B : ℝ → ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hint_a : Complex.VerticalIntegrable f a)
    (hint_b : Complex.VerticalIntegrable f b)
    (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc a b,
      ‖f ((x : ℂ) + (T : ℂ) * I)‖ ≤ B T ∧ ‖f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B T) :
    verticalLineIntegral a f = verticalLineIntegral b f :=
  verticalLineIntegral_eq_of_differentiableOn_strip hab hcont hdiff hint_a hint_b
    (tendsto_intervalIntegral_zero_of_uniform_bound hab hB (hbound.mono fun _ h x hx ↦ (h x hx).1))
    (tendsto_intervalIntegral_zero_of_uniform_bound hab hB (hbound.mono fun _ h x hx ↦ (h x hx).2))

/-- **Vertical-line single simple-pole residue theorem.** If $a < \mathrm{Re}(w) < b$, $g$ is
continuous on the closed strip $\{z : a \le \mathrm{Re}(z) \le b\}$ and complex differentiable on
the open strip $\{z : a < \mathrm{Re}(z) < b\}$, $z \mapsto g(z) / (z - w)$ is vertically
integrable along $\mathrm{Re}(z) = a$ and $\mathrm{Re}(z) = b$, and its horizontal segments
$\int_a^b \frac{g(x \pm i T)}{x \pm i T - w}\,dx$ tend to $0$ as $T \to +\infty$, then
$$\mathcal{I}_{(b)}\!\left(\frac{g(z)}{z - w}\right) -
  \mathcal{I}_{(a)}\!\left(\frac{g(z)}{z - w}\right) = g(w).$$ -/
theorem verticalLineIntegral_sub_eq_of_simple_pole {a b : ℝ} {w : ℂ} {g : ℂ → ℂ}
    (haw : a < w.re) (hwb : w.re < b)
    (hcont : ContinuousOn g {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hdiff : DifferentiableOn ℂ g {z : ℂ | a < z.re ∧ z.re < b})
    (hint_a : Complex.VerticalIntegrable (fun z ↦ g z / (z - w)) a)
    (hint_b : Complex.VerticalIntegrable (fun z ↦ g z / (z - w)) b)
    (htop : Tendsto (fun T : ℝ ↦
      ∫ x in a..b, g ((x : ℂ) + (T : ℂ) * I) / ((x : ℂ) + (T : ℂ) * I - w)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ ↦
      ∫ x in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - w))
      atTop (𝓝 0)) :
    verticalLineIntegral b (fun z ↦ g z / (z - w)) -
      verticalLineIntegral a (fun z ↦ g z / (z - w)) = g w := by
  have hab : a ≤ b := (haw.trans hwb).le
  set f : ℂ → ℂ := fun z ↦ g z / (z - w)
  set h : ℂ → ℂ := fun z ↦ if z = w then deriv g w else (g z - g w) / (z - w)
  have hopen_strip : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hg_diff_w : DifferentiableAt ℂ g w :=
    hdiff.differentiableAt (hopen_strip.mem_nhds ⟨haw, hwb⟩)
  have hh_cont : ContinuousOn h {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
    intro u hu
    by_cases huw : u = w
    · subst huw
      have htend : Tendsto (fun z : ℂ ↦ (g z - g u) / (z - u)) (𝓝[≠] u) (𝓝 (deriv g u)) :=
        hg_diff_w.hasDerivAt.tendsto_slope.congr fun z ↦ slope_def_field g u z
      have hhu : h u = deriv g u := by simp [h]
      have hcont_at : ContinuousAt h u := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hhu]
        exact htend.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ by
          have hne : z ≠ u := mem_compl_singleton_iff.mp hz
          simp [h, hne])
      exact hcont_at.continuousWithinAt
    · have hne_ev : ∀ᶠ z in 𝓝[{z : ℂ | a ≤ z.re ∧ z.re ≤ b}] u, z ≠ w :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds huw)
      have hq_cont : ContinuousWithinAt (fun z : ℂ ↦ (g z - g w) / (z - w))
          {z : ℂ | a ≤ z.re ∧ z.re ≤ b} u :=
        ((hcont u hu).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr huw)
      exact hq_cont.congr_of_eventuallyEq (hne_ev.mono fun z hz ↦ by simp [h, hz])
        (by simp [h, huw])
  refine verticalLineIntegral_sub_of_rect_boundary_eq hint_a hint_b htop hbot ?_
  filter_upwards [eventually_gt_atTop |w.im|] with T hT
  set z₀ : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
  set z₁ : ℂ := (b : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = a := by simp [z₀]
  have hz₁_re : z₁.re = b := by simp [z₁]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hz₁_im : z₁.im = T := by simp [z₁]
  have hw_in : w ∈ Ioo z₀.re z₁.re ×ℂ Ioo z₀.im z₁.im := by
    refine ⟨⟨by rw [hz₀_re]; exact haw, by rw [hz₁_re]; exact hwb⟩, ?_⟩
    rw [hz₀_im, hz₁_im]; exact abs_lt.mp hT
  have hinv := ExplicitPrimeAbundancy.integral_boundary_rect_inv_sub hw_in
  simp only [hz₀_re, hz₁_re, hz₀_im, hz₁_im] at hinv
  have hh_zero :
      (∫ x in a..b, h ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in a..b, h ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ y in (-T)..T, h ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (-T)..T, h ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    have hc : ContinuousOn h ([[z₀.re, z₁.re]] ×ℂ [[z₀.im, z₁.im]]) :=
      hh_cont.mono fun u hu ↦ by
        have hre : u.re ∈ Icc a b := by simpa [hz₀_re, hz₁_re, uIcc_of_le hab] using hu.1
        exact ⟨hre.1, hre.2⟩
    have hd : ∀ u ∈ Ioo (min z₀.re z₁.re) (max z₀.re z₁.re) ×ℂ
        Ioo (min z₀.im z₁.im) (max z₀.im z₁.im) \ {w}, DifferentiableAt ℂ h u := by
      intro u ⟨hu_in, huw⟩
      have hne : u ≠ w := huw
      have hu_re : u.re ∈ Ioo a b := by
        simpa [hz₀_re, hz₁_re, min_eq_left hab, max_eq_right hab] using hu_in.1
      have hgu : DifferentiableAt ℂ g u :=
        hdiff.differentiableAt (hopen_strip.mem_nhds ⟨hu_re.1, hu_re.2⟩)
      have hq : DifferentiableAt ℂ (fun v : ℂ ↦ (g v - g w) / (v - w)) u :=
        (hgu.sub (differentiableAt_const (g w))).div
          (differentiableAt_id.sub (differentiableAt_const w)) (sub_ne_zero.mpr hne)
      have hne_ev : ∀ᶠ v in 𝓝 u, v ≠ w := isOpen_ne.mem_nhds hne
      exact hq.congr_of_eventuallyEq (hne_ev.mono fun v hv ↦ by simp [h, hv])
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      h z₀ z₁ {w} (countable_singleton w) hc hd
    simpa only [hz₀_re, hz₁_re, hz₀_im, hz₁_im, smul_eq_mul] using hcg
  have hedge_eq : ∀ (γ : ℝ → ℂ) (c d : ℝ), Continuous γ →
      (∀ t ∈ uIcc c d, a ≤ (γ t).re ∧ (γ t).re ≤ b) → (∀ t, γ t ≠ w) →
      ∫ t in c..d, f (γ t) = (∫ t in c..d, h (γ t)) + g w * ∫ t in c..d, (γ t - w)⁻¹ := by
    intro γ c d hγ hmem hne
    have hint_h : IntervalIntegrable (fun t ↦ h (γ t)) volume c d :=
      (hh_cont.comp hγ.continuousOn fun t ht ↦ hmem t ht).intervalIntegrable
    have hint_inv : IntervalIntegrable (fun t ↦ g w * (γ t - w)⁻¹) volume c d :=
      (continuous_const.mul (Continuous.inv₀ (hγ.sub continuous_const)
        (fun t ↦ sub_ne_zero.mpr (hne t)))).intervalIntegrable c d
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_h hint_inv]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnt : γ t ≠ w := hne t
    simp only [f, h, hnt, ↓reduceIte]
    have hsub : γ t - w ≠ 0 := sub_ne_zero.mpr hnt
    field_simp [hsub]; ring
  have hbot_eq := hedge_eq (fun x : ℝ ↦ (x : ℂ) + ((-T : ℝ) : ℂ) * I) a b (by fun_prop)
    (fun x hx ↦ by rw [uIcc_of_le hab] at hx; simpa using hx)
    (fun x heq ↦ by
      have := congrArg Complex.im heq
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
        zero_add] at this
      linarith [(abs_lt.mp hT).1])
  have htop_eq := hedge_eq (fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * I) a b (by fun_prop)
    (fun x hx ↦ by rw [uIcc_of_le hab] at hx; simpa using hx)
    (fun x heq ↦ by
      have := congrArg Complex.im heq
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
        zero_add] at this
      linarith [(abs_lt.mp hT).2])
  have hright_eq := hedge_eq (fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * I) (-T) T (by fun_prop)
    (fun _ _ ↦ by simp [hab])
    (fun y heq ↦ by
      have := congrArg Complex.re heq
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at this
      linarith)
  have hleft_eq := hedge_eq (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) (-T) T (by fun_prop)
    (fun _ _ ↦ by simp [hab])
    (fun y heq ↦ by
      have := congrArg Complex.re heq
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at this
      linarith)
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
  linear_combination hh_zero + g w * hinv

/-- **Vertical-line simple-pole residue theorem under uniform horizontal decay.** Specialization
of `verticalLineIntegral_sub_eq_of_simple_pole` when `‖g (x ± i T)‖ ≤ B T` uniformly for
`x ∈ [a, b]` with `B T → 0` as `T → +∞`. -/
theorem verticalLineIntegral_sub_eq_of_simple_pole_of_uniform_decay
    {a b : ℝ} {w : ℂ} {g : ℂ → ℂ} {B : ℝ → ℝ}
    (haw : a < w.re) (hwb : w.re < b)
    (hcont : ContinuousOn g {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hdiff : DifferentiableOn ℂ g {z : ℂ | a < z.re ∧ z.re < b})
    (hint_a : Complex.VerticalIntegrable (fun z ↦ g z / (z - w)) a)
    (hint_b : Complex.VerticalIntegrable (fun z ↦ g z / (z - w)) b)
    (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc a b,
      ‖g ((x : ℂ) + (T : ℂ) * I)‖ ≤ B T ∧ ‖g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B T) :
    verticalLineIntegral b (fun z ↦ g z / (z - w)) -
      verticalLineIntegral a (fun z ↦ g z / (z - w)) = g w := by
  have hab : a ≤ b := (haw.trans hwb).le
  refine verticalLineIntegral_sub_eq_of_simple_pole haw hwb hcont hdiff hint_a hint_b ?_ ?_
  · refine tendsto_intervalIntegral_zero_of_uniform_bound hab hB ?_
    filter_upwards [hbound, eventually_ge_atTop (|w.im| + 1)] with T hT hT1 x hx
    have hden : 1 ≤ ‖(x : ℂ) + (T : ℂ) * I - w‖ := by
      have him_le := Complex.abs_im_le_norm ((x : ℂ) + (T : ℂ) * I - w)
      have him_eq : ((x : ℂ) + (T : ℂ) * I - w).im = T - w.im := by simp
      rw [him_eq] at him_le
      have : 1 ≤ T - w.im := by linarith [le_abs_self w.im]
      exact this.trans ((le_abs_self _).trans him_le)
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hT x hx).1
  · refine tendsto_intervalIntegral_zero_of_uniform_bound hab hB ?_
    filter_upwards [hbound, eventually_ge_atTop (|w.im| + 1)] with T hT hT1 x hx
    have hden : 1 ≤ ‖(x : ℂ) + ((-T : ℝ) : ℂ) * I - w‖ := by
      have him_le := Complex.abs_im_le_norm ((x : ℂ) + ((-T : ℝ) : ℂ) * I - w)
      have him_eq : ((x : ℂ) + ((-T : ℝ) : ℂ) * I - w).im = -T - w.im := by simp
      rw [him_eq] at him_le
      have : 1 ≤ T + w.im := by linarith [neg_le_abs w.im]
      have : 1 ≤ |-T - w.im| := by
        rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
        exact this.trans (le_abs_self _)
      exact this.trans him_le
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hT x hx).2

/-- Helper producing a vanishing uniform horizontal bound for `riemannXi` on `x ∈ [a, b]`. -/
private lemma exists_uniform_horizontal_decay_riemannXi (a b : ℝ) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc a b,
        ‖riemannXi ((x : ℂ) + (T : ℂ) * I)‖ ≤ B T ∧
        ‖riemannXi ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B T := by
  obtain ⟨C, _, hbd⟩ := exists_norm_riemannXi_le_exp_neg_mul (a := a) (b := b) (δ := 1 / 2)
    (by linarith [Real.pi_gt_three])
  refine ⟨fun T : ℝ ↦ C * Real.exp (-(1 / 2 : ℝ) * T), ?_, ?_⟩
  · have h1 : Tendsto (fun T : ℝ ↦ -(1 / 2 : ℝ) * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT x hx
    refine ⟨?_, ?_⟩
    · simpa [abs_of_nonneg hT] using hbd ((x : ℂ) + (T : ℂ) * I) (by simpa using hx.1)
        (by simpa using hx.2)
    · simpa [abs_of_nonneg hT] using hbd ((x : ℂ) + ((-T : ℝ) : ℂ) * I) (by simpa using hx.1)
        (by simpa using hx.2)

/-- The vertical-line integral of `riemannXi` is independent of the vertical line
$\mathrm{Re}(s) = a$. -/
theorem verticalLineIntegral_riemannXi_eq (a b : ℝ) :
    verticalLineIntegral a riemannXi = verticalLineIntegral b riemannXi := by
  suffices hle : ∀ u v : ℝ, u ≤ v →
      verticalLineIntegral u riemannXi = verticalLineIntegral v riemannXi by
    rcases le_total a b with h | h
    · exact hle a b h
    · exact (hle b a h).symm
  intro u v huv
  obtain ⟨B, hB, hbound⟩ := exists_uniform_horizontal_decay_riemannXi u v
  exact verticalLineIntegral_eq_of_differentiableOn_strip_of_uniform_decay huv
    continuous_riemannXi.continuousOn differentiable_riemannXi.differentiableOn
    (verticalIntegrable_riemannXi u) (verticalIntegrable_riemannXi v) hB hbound

/-- **Cauchy strip representation of `riemannXi`.** For any $a < \mathrm{Re}(w) < b$,
$$\mathcal{I}_{(b)}\!\left(\frac{\xi(z)}{z - w}\right) -
  \mathcal{I}_{(a)}\!\left(\frac{\xi(z)}{z - w}\right) = \xi(w).$$ -/
theorem verticalLineIntegral_riemannXi_div_sub_eq {a b : ℝ} {w : ℂ}
    (haw : a < w.re) (hwb : w.re < b) :
    verticalLineIntegral b (fun z ↦ riemannXi z / (z - w)) -
      verticalLineIntegral a (fun z ↦ riemannXi z / (z - w)) = riemannXi w := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_horizontal_decay_riemannXi a b
  exact verticalLineIntegral_sub_eq_of_simple_pole_of_uniform_decay haw hwb
    continuous_riemannXi.continuousOn differentiable_riemannXi.differentiableOn
    (verticalIntegrable_riemannXi_div_sub haw.ne)
    (verticalIntegrable_riemannXi_div_sub hwb.ne') hB hbound

end ContourShifting
