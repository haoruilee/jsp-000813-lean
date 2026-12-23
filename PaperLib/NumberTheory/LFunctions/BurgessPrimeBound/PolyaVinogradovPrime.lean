module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Gauss-Sum Finite-Fourier Theory and the Pólya–Vinogradov Inequality for Prime Moduli

This module develops from first principles the complete Gauss-sum finite-Fourier expansion and the
classical Pólya–Vinogradov character-sum inequality for nonprincipal multiplicative and Dirichlet
characters modulo a prime `p`, unconditionally under standard Lean axioms:

1. **Modulus parity and lower bound for nonprincipal prime characters**: every multiplicative
   character modulo `2` is principal (`mulChar_mod_two_eq_one`), so any nonprincipal character
   `χ ≠ 1` modulo a prime `p` forces `3 ≤ p` and `Odd p` (`three_le_of_mulChar_ne_one`,
   `odd_of_mulChar_ne_one`).
2. **Additive phases and orthogonality modulo `p`**: the standard additive exponential
   `primeAddExp p a = exp(2π i a / p)` descends to `ZMod p` via `ZMod.val`, agrees with
   `ZMod.stdAddChar`, and satisfies exact finite-Fourier orthogonality modulo `p`
   (`sum_primeAddExp_zmod_mul`, `sum_primeAddExp_int_mul`).
3. **Prime Gauss sums, exact `√p` modulus, and finite-Fourier expansion**: for `p` prime and
   `χ ≠ 1`, expanding `‖primeGaussSum χ‖ ^ 2 = primeGaussSum χ * star (primeGaussSum χ)` via the
   multiplicative change of variables `x = u * y` for `y ≠ 0` gives `‖primeGaussSum χ‖ = √p`
   (`norm_primeGaussSum_eq_sqrt`) and the exact finite-Fourier expansion
   `mulChar_eq_gaussSum_fourier`.
4. **Dirichlet geometric exponential kernel and harmonic sum bounds**: telescoping multiplication
   by `1 - exp(-2π i a / p)` combined with Jordan's inequality `2 / π * x ≤ sin x` on `[0, π / 2]`
   bounds each interval phase sum over `Finset.Ioc M (M + N)` by `p / (2 * min a (p - a))`
   (`norm_sum_Ioc_exp_neg_two_pi_I_le`), while integral comparison `1 / m ≤ ∫_{m-1}^m (1 / x) dx`
   for `m ≥ 2` yields `∑_{m=1}^{(p-1)/2} (1 / m) ≤ 1 + log p`
   (`sum_Icc_half_prime_one_div_le_one_add_log`).
5. **Pólya–Vinogradov inequality, concrete Legendre witnesses, and principal counterexample**:
   combining the Fourier expansion with the `a ↔ p - a` symmetry yields the sharp bound
   `√p * (1 + log p)` (`norm_sum_Ioc_mulChar_le_sqrt_mul_one_add_log`) as well as the canonical
   bounds `norm_sum_Ioc_mulChar_le_polyaVinogradov` and
   `norm_sum_Ioc_dirichletCharacter_le_polyaVinogradov`. Unconditional concrete instantiations are
   established for the Legendre characters modulo `5` (even) and modulo `7` (odd), and sharpness of
   the nonprincipality hypothesis `χ ≠ 1` is proved via the principal character `χ = 1`, whose sum
   over `k` periods equals `(p - 1) * k` (`norm_sum_Ioc_principal_mulChar_mul_period`,
   `not_forall_norm_sum_Ioc_principal_le_polyaVinogradov`).

## Main declarations

* `BurgessPrimeBound.primeAddExp`: standard additive exponential `exp(2π i a / p)`.
* `BurgessPrimeBound.primeGaussSum`: prime Gauss sum `∑ x : ZMod p, χ x * primeAddExp p x.val`.
* `BurgessPrimeBound.norm_primeGaussSum_eq_sqrt`: `‖primeGaussSum χ‖ = √p` for `p` prime and
  `χ ≠ 1`.
* `BurgessPrimeBound.mulChar_eq_gaussSum_fourier`: finite-Fourier expansion of `χ (n : ZMod p)`.
* `BurgessPrimeBound.norm_sum_Ioc_exp_neg_two_pi_I_le`: geometric phase sum bound
  `p / (2 * min a (p - a))`.
* `BurgessPrimeBound.sum_Icc_half_prime_one_div_le_one_add_log`: harmonic bound up to `(p - 1) / 2`.
* `BurgessPrimeBound.norm_sum_Ioc_mulChar_le_polyaVinogradov` and
  `BurgessPrimeBound.norm_sum_Ioc_dirichletCharacter_le_polyaVinogradov`: Pólya–Vinogradov bounds.
* `BurgessPrimeBound.primeLegendreChar`: complex-valued Legendre character modulo `p`, instantiated
  unconditionally at `p = 5` and `p = 7`.
* `BurgessPrimeBound.norm_sum_Ioc_principal_mulChar_mul_period` and
  `BurgessPrimeBound.not_forall_norm_sum_Ioc_principal_le_polyaVinogradov`: sharpness counterexample
  for the principal character `χ = 1`.

*:
  1-to-1 companion exposition covering G. Pólya (1918), I. M. Vinogradov (1918), H. Davenport,
  *Multiplicative Number Theory*, 2nd ed., Chapter 23, and H. Iwaniec and E. Kowalski,
  *Analytic Number Theory*, AMS Colloquium Publications 53, Theorem 12.4 and §12.4.
-/

@[expose] public section

open Finset
open scoped Real Interval

namespace BurgessPrimeBound

/-! ### Section 1: Nonprincipal Characters Modulo a Prime Force Odd Modulus `p ≥ 3` -/

/-- Every multiplicative character modulo `2` is equal to the principal character `1`, because
`(ZMod 2)ˣ` consists solely of `1`. -/
theorem mulChar_mod_two_eq_one {R : Type*} [CommMonoidWithZero R]
    (χ : MulChar (ZMod 2) R) : χ = 1 := by
  ext u
  have hu_ne : (u : ZMod 2) ≠ 0 := Units.ne_zero u
  have hu_lt : (u : ZMod 2).val < 2 := ZMod.val_lt (u : ZMod 2)
  have hu_val_ne : (u : ZMod 2).val ≠ 0 := by
    intro h0
    exact hu_ne ((ZMod.val_eq_zero (u : ZMod 2)).mp h0)
  have hu_val_one : (u : ZMod 2).val = 1 := by omega
  have hu_eq_one : (u : ZMod 2) = 1 := by
    rw [← ZMod.natCast_zmod_val (u : ZMod 2), hu_val_one, Nat.cast_one]
  rw [MulChar.one_apply_coe, hu_eq_one, map_one]

/-- Any nonprincipal multiplicative character modulo `p` forces `p ≠ 2`. -/
theorem ne_two_of_mulChar_ne_one {p : ℕ} {R : Type*} [CommMonoidWithZero R]
    {χ : MulChar (ZMod p) R} (hχ : χ ≠ 1) : p ≠ 2 := by
  rintro rfl
  exact hχ (mulChar_mod_two_eq_one χ)

/-- Any nonprincipal multiplicative character `χ ≠ 1` modulo a prime `p` forces `3 ≤ p`. -/
theorem three_le_of_mulChar_ne_one {p : ℕ} [Fact p.Prime] {R : Type*} [CommMonoidWithZero R]
    {χ : MulChar (ZMod p) R} (hχ : χ ≠ 1) : 3 ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_ne : p ≠ 2 := ne_two_of_mulChar_ne_one hχ
  omega

/-- Any nonprincipal multiplicative character `χ ≠ 1` modulo a prime `p` forces `p` to be odd. -/
theorem odd_of_mulChar_ne_one {p : ℕ} [Fact p.Prime] {R : Type*} [CommMonoidWithZero R]
    {χ : MulChar (ZMod p) R} (hχ : χ ≠ 1) : Odd p :=
  (Fact.out : p.Prime).odd_of_ne_two (ne_two_of_mulChar_ne_one hχ)

/-! ### Section 2: Additive Exponential `primeAddExp` and Orthogonality Modulo `p` -/

/-- Standard additive exponential `e_p(a) = exp(2π i a / p)` at modulus `p : ℕ` and integer
argument `a : ℤ`. -/
noncomputable def primeAddExp (p : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))

/-- Definitional unfolding of `primeAddExp`. -/
theorem primeAddExp_def (p : ℕ) (a : ℤ) :
    primeAddExp p a = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) :=
  rfl

/-- `primeAddExp` at argument `0` equals `1`. -/
@[simp]
theorem primeAddExp_zero (p : ℕ) : primeAddExp p 0 = 1 := by
  simp [primeAddExp]

/-- `primeAddExp` at argument `p` equals `1` for every `p : ℕ`. -/
@[simp]
theorem primeAddExp_natCast_self (p : ℕ) : primeAddExp p (p : ℤ) = 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [primeAddExp]
  · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [primeAddExp, Int.cast_natCast, mul_div_cancel_right₀ _ hpC]
    exact Complex.exp_two_pi_mul_I

/-- `primeAddExp` converts integer addition into complex multiplication. -/
theorem primeAddExp_add (p : ℕ) (a b : ℤ) :
    primeAddExp p (a + b) = primeAddExp p a * primeAddExp p b := by
  rw [primeAddExp, primeAddExp, primeAddExp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `primeAddExp` converts integer negation into complex inversion. -/
theorem primeAddExp_neg (p : ℕ) (a : ℤ) :
    primeAddExp p (-a) = (primeAddExp p a)⁻¹ := by
  rw [primeAddExp, primeAddExp, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- `primeAddExp` converts integer subtraction into multiplication by `primeAddExp p (-b)`. -/
theorem primeAddExp_sub (p : ℕ) (a b : ℤ) :
    primeAddExp p (a - b) = primeAddExp p a * primeAddExp p (-b) := by
  rw [sub_eq_add_neg, primeAddExp_add]

/-- Rewriting `primeAddExp p (-(a * n))` in the standard negative-phase Fourier form. -/
theorem primeAddExp_neg_mul_eq_exp (p : ℕ) (a n : ℤ) :
    primeAddExp p (-(a * n)) =
      Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ)) := by
  rw [primeAddExp]
  congr 1
  push_cast
  ring

/-- `primeAddExp p` is periodic under integer multiples of `p`. -/
theorem primeAddExp_add_mul_natCast (p : ℕ) (a k : ℤ) :
    primeAddExp p (a + k * (p : ℤ)) = primeAddExp p a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [primeAddExp_add]
    have hper : primeAddExp p (k * (p : ℤ)) = 1 := by
      rw [primeAddExp]
      have hexp :
          2 * Real.pi * Complex.I * ((k * (p : ℤ) : ℤ) : ℂ) / (p : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hpC]
      rw [hexp]
      exact Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩
    rw [hper, mul_one]

/-- Expressing `primeAddExp p a` as `Complex.exp` of a purely imaginary argument `θ * I`. -/
private lemma primeAddExp_eq_exp_ofReal_mul_I (p : ℕ) (a : ℤ) :
    primeAddExp p a =
      Complex.exp (((2 * Real.pi * (a : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [primeAddExp]
  congr 1
  push_cast
  ring

/-- Every additive phase `primeAddExp p a` lies on the complex unit circle. -/
theorem norm_primeAddExp (p : ℕ) (a : ℤ) : ‖primeAddExp p a‖ = 1 := by
  rw [primeAddExp_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (a : ℝ) / (p : ℝ))

/-- Complex conjugation of `primeAddExp p a` negates the integer phase argument. -/
theorem star_primeAddExp (p : ℕ) (a : ℤ) :
    star (primeAddExp p a) = primeAddExp p (-a) := by
  rw [primeAddExp_eq_exp_ofReal_mul_I, primeAddExp_eq_exp_ofReal_mul_I]
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Multiplying `primeAddExp p a` by its complex conjugate yields `1`. -/
theorem primeAddExp_mul_star_self (p : ℕ) (a : ℤ) :
    primeAddExp p a * star (primeAddExp p a) = 1 := by
  rw [star_primeAddExp, ← primeAddExp_add, add_neg_cancel, primeAddExp_zero]

/-- For `p ≠ 0`, `primeAddExp p a = 1` if and only if `(p : ℤ)` divides `a`. -/
theorem primeAddExp_eq_one_iff_dvd {p : ℕ} [NeZero p] (a : ℤ) :
    primeAddExp p a = 1 ↔ (p : ℤ) ∣ a := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [primeAddExp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) * (k : ℂ)) := by
      calc
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (p : ℂ)) * (p : ℂ) := by
          rw [div_mul_cancel₀ _ hpC]
        _ = ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (p : ℂ) := by rw [hk]
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) * (k : ℂ)) := by ring
    have haC : (a : ℂ) = (((p : ℤ) * k : ℤ) : ℂ) := by
      have hcancel := mul_left_cancel₀ h2pi hmul
      simpa only [Int.cast_mul, Int.cast_natCast] using hcancel
    exact ⟨k, Int.cast_injective haC⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp [hpC]

/-- Well-definedness of `primeAddExp p` on residue classes in `ZMod p` via `ZMod.val`. -/
theorem primeAddExp_zmod_val_intCast {p : ℕ} [NeZero p] (a : ℤ) :
    primeAddExp p ((a : ZMod p).val : ℤ) = primeAddExp p a := by
  have hcast : (((a : ZMod p).val : ℤ) : ZMod p) = (a : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (p : ℤ) ∣ a - ((a : ZMod p).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ZMod p).val : ℤ) a p).mp hcast
  rcases hdvd with ⟨k, hk⟩
  have ha : a = ((a : ZMod p).val : ℤ) + k * (p : ℤ) := by linarith
  conv_rhs => rw [ha]
  exact (primeAddExp_add_mul_natCast p ((a : ZMod p).val : ℤ) k).symm

/-- Natural-cast specialization of `primeAddExp_zmod_val_intCast`. -/
theorem primeAddExp_zmod_val_natCast {p : ℕ} [NeZero p] (a : ℕ) :
    primeAddExp p ((a : ZMod p).val : ℤ) = primeAddExp p (a : ℤ) := by
  simpa only [Int.cast_natCast] using primeAddExp_zmod_val_intCast (p := p) (a : ℤ)

/-- `primeAddExp p` agrees with Mathlib's `ZMod.stdAddChar` on integer casts. -/
theorem primeAddExp_eq_stdAddChar {p : ℕ} [NeZero p] (a : ℤ) :
    primeAddExp p a = ZMod.stdAddChar (a : ZMod p) := by
  rw [ZMod.stdAddChar_coe, primeAddExp]

/-- Additive homomorphism law for `primeAddExp p` along `ZMod p` addition. -/
theorem primeAddExp_zmod_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    primeAddExp p ((x + y).val : ℤ) =
      primeAddExp p (x.val : ℤ) * primeAddExp p (y.val : ℤ) := by
  have hxy : x + y = (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod p) := by
    simp
  rw [hxy, primeAddExp_zmod_val_intCast, primeAddExp_add]

/-- Negation law for `primeAddExp p` along `ZMod p` negation. -/
theorem primeAddExp_zmod_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    primeAddExp p ((-x).val : ℤ) = star (primeAddExp p (x.val : ℤ)) := by
  have hx : -x = ((-(x.val : ℤ) : ℤ) : ZMod p) := by
    simp
  rw [hx, primeAddExp_zmod_val_intCast, star_primeAddExp]

/-- Subtraction law for `primeAddExp p` along `ZMod p` subtraction. -/
theorem primeAddExp_zmod_sub {p : ℕ} [NeZero p] (x y : ZMod p) :
    primeAddExp p ((x - y).val : ℤ) =
      primeAddExp p (x.val : ℤ) * star (primeAddExp p (y.val : ℤ)) := by
  rw [sub_eq_add_neg, primeAddExp_zmod_add, primeAddExp_zmod_neg]

/-- Compatibility of `primeAddExp p` with multiplication in `ZMod p`. -/
theorem primeAddExp_zmod_mul {p : ℕ} [NeZero p] (x y : ZMod p) :
    primeAddExp p ((x * y).val : ℤ) = primeAddExp p ((x.val : ℤ) * (y.val : ℤ)) := by
  have hxy : x * y = (((x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod p) := by
    simp
  rw [hxy, primeAddExp_zmod_val_intCast]

/-- On `ZMod p`, `primeAddExp p (a.val : ℤ) = 1` holds if and only if `a = 0`. -/
theorem primeAddExp_zmod_eq_one_iff {p : ℕ} [NeZero p] (a : ZMod p) :
    primeAddExp p (a.val : ℤ) = 1 ↔ a = 0 := by
  rw [primeAddExp_eq_one_iff_dvd, Int.natCast_dvd_natCast]
  constructor
  · intro hdvd
    have hlt : a.val < p := ZMod.val_lt a
    have hval0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero a).mp hval0
  · rintro rfl
    simp

/-- **Orthogonality of additive phases modulo `p`**: summing `primeAddExp p ((a * x).val : ℤ)` over
all `x : ZMod p` yields `p` when `a = 0` and `0` otherwise. -/
theorem sum_primeAddExp_zmod_mul {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, primeAddExp p ((a * x).val : ℤ) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · have hshift :
        ∑ x : ZMod p, primeAddExp p ((a * (x + 1)).val : ℤ) =
          ∑ x : ZMod p, primeAddExp p ((a * x).val : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod p))
        (fun x ↦ primeAddExp p ((a * (x + 1)).val : ℤ))
        (fun y ↦ primeAddExp p ((a * y).val : ℤ)) (fun _ ↦ rfl)
    have hfactor :
        ∑ x : ZMod p, primeAddExp p ((a * (x + 1)).val : ℤ) =
          primeAddExp p (a.val : ℤ) * ∑ x : ZMod p, primeAddExp p ((a * x).val : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_add, mul_one, primeAddExp_zmod_add, mul_comm]
    have hzero :
        (primeAddExp p (a.val : ℤ) - 1) *
            ∑ x : ZMod p, primeAddExp p ((a * x).val : ℤ) = 0 := by
      rw [sub_mul, one_mul, ← hfactor, hshift, sub_self]
    have hne_one : primeAddExp p (a.val : ℤ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact mt (primeAddExp_zmod_eq_one_iff a).mp ha
    exact (mul_eq_zero.mp hzero).resolve_left hne_one

/-- Integer-frequency orthogonality of `primeAddExp p` over `ZMod p`. -/
theorem sum_primeAddExp_int_mul {p : ℕ} [NeZero p] (m : ℤ) :
    ∑ x : ZMod p, primeAddExp p (m * (x.val : ℤ)) = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  have hterm : ∀ x : ZMod p,
      primeAddExp p (m * (x.val : ℤ)) = primeAddExp p (((m : ZMod p) * x).val : ℤ) := by
    intro x
    have hmx : (m : ZMod p) * x = ((m * (x.val : ℤ) : ℤ) : ZMod p) := by
      simp
    rw [hmx, primeAddExp_zmod_val_intCast]
  simp_rw [hterm]
  rw [sum_primeAddExp_zmod_mul]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ### Section 3: Prime Gauss Sums, Exact Modulus `√p`, and Finite-Fourier Expansion -/

/-- The **prime Gauss sum** associated to a multiplicative character `χ : MulChar (ZMod p) ℂ`
with respect to the standard additive character `x ↦ e_p(x)`. -/
noncomputable def primeGaussSum {p : ℕ} [NeZero p] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ x : ZMod p, χ x * primeAddExp p x.val

/-- Definitional unfolding of `primeGaussSum`. -/
theorem primeGaussSum_def {p : ℕ} [NeZero p] (χ : MulChar (ZMod p) ℂ) :
    primeGaussSum χ = ∑ x : ZMod p, χ x * primeAddExp p x.val :=
  rfl

/-- `primeGaussSum χ` coincides with Mathlib's `gaussSum χ ZMod.stdAddChar`. -/
theorem primeGaussSum_eq_gaussSum_stdAddChar {p : ℕ} [NeZero p]
    (χ : MulChar (ZMod p) ℂ) :
    primeGaussSum χ = gaussSum χ ZMod.stdAddChar := by
  rw [primeGaussSum, gaussSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [primeAddExp_eq_stdAddChar, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The prime Gauss sum of the principal character modulo a prime `p` equals `-1`. -/
@[simp]
theorem primeGaussSum_one {p : ℕ} [Fact p.Prime] :
    primeGaussSum (1 : MulChar (ZMod p) ℂ) = -1 := by
  have hfull : ∑ x : ZMod p, primeAddExp p ((1 * x).val : ℤ) = 0 := by
    rw [sum_primeAddExp_zmod_mul]
    simp
  have hsplit :
      ∑ x : ZMod p, primeAddExp p ((1 * x).val : ℤ) =
        1 + primeGaussSum (1 : MulChar (ZMod p) ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun x : ZMod p ↦ primeAddExp p ((1 * x).val : ℤ)) (Finset.mem_univ (0 : ZMod p))]
    simp only [mul_zero, ZMod.val_zero, CharP.cast_eq_zero, primeAddExp_zero]
    congr 1
    rw [primeGaussSum, ← Finset.add_sum_erase Finset.univ
      (fun x : ZMod p ↦ (1 : MulChar (ZMod p) ℂ) x * primeAddExp p (x.val : ℤ))
      (Finset.mem_univ (0 : ZMod p))]
    rw [MulChar.map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    rw [one_mul, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0), one_mul]
  have h0 : 1 + primeGaussSum (1 : MulChar (ZMod p) ℂ) = 0 := hsplit.symm.trans hfull
  exact eq_neg_of_add_eq_zero_right h0

/-- For a nonzero element `y` of `ZMod p` (`p` prime), `χ y * star (χ y) = 1`. -/
private lemma mulChar_mul_star_of_ne_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {y : ZMod p} (hy : y ≠ 0) :
    χ y * star (χ y) = 1 := by
  let u : (ZMod p)ˣ := Units.mk0 y hy
  have hnorm : ‖χ u‖ = 1 := DirichletCharacter.unit_norm_eq_one χ u
  have hu : (u : ZMod p) = y := rfl
  rw [← hu, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
    Complex.ofReal_one]

/-- For `b ≠ 0` in `ZMod p` (`p` prime), `χ b⁻¹ = star (χ b)`. -/
private lemma mulChar_inv_eq_star_of_ne_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {b : ZMod p} (hb : b ≠ 0) :
    χ b⁻¹ = star (χ b) := by
  have h1 : χ b * χ b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb, map_one]
  have h2 : χ b * star (χ b) = 1 := mulChar_mul_star_of_ne_zero χ hb
  have hne : χ b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Product identity `primeGaussSum χ * star (primeGaussSum χ) = p` for any nonprincipal character
`χ ≠ 1` modulo a prime `p`, proved by substituting `x = u * y` for `y ≠ 0` and applying additive
orthogonality together with `∑ u, χ u = 0`. -/
theorem primeGaussSum_mul_star_self {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    primeGaussSum χ * star (primeGaussSum χ) = (p : ℂ) := by
  rw [primeGaussSum, star_sum, Finset.mul_sum]
  have houter :
      (∑ y : ZMod p, (∑ x : ZMod p, χ x * primeAddExp p (x.val : ℤ)) *
          star (χ y * primeAddExp p (y.val : ℤ))) =
        ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          ∑ u : ZMod p, χ u * primeAddExp p (((u - 1) * y).val : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have hzero :
        (∑ x : ZMod p, χ x * primeAddExp p (x.val : ℤ)) *
          star (χ (0 : ZMod p) * primeAddExp p ((0 : ZMod p).val : ℤ)) = 0 := by
      rw [MulChar.map_zero, zero_mul, star_zero, mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    rw [Finset.sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight₀ y hy0)
      (fun u ↦ χ u * primeAddExp p (((u - 1) * y).val : ℤ))
      (fun x ↦ χ x * primeAddExp p (x.val : ℤ) * star (χ y * primeAddExp p (y.val : ℤ)))
      fun u ↦ ?_
    symm
    change χ (u * y) * primeAddExp p ((u * y).val : ℤ) *
        star (χ y * primeAddExp p (y.val : ℤ)) =
      χ u * primeAddExp p (((u - 1) * y).val : ℤ)
    have hsub : (u - 1) * y = u * y - y := by ring
    rw [star_mul, map_mul, hsub, primeAddExp_zmod_sub]
    calc
      (χ u * χ y) * primeAddExp p ((u * y).val : ℤ) *
          (star (primeAddExp p (y.val : ℤ)) * star (χ y)) =
        χ u * (χ y * star (χ y)) *
          (primeAddExp p ((u * y).val : ℤ) * star (primeAddExp p (y.val : ℤ))) := by ring
      _ = χ u * primeAddExp p ((u * y).val : ℤ) * star (primeAddExp p (y.val : ℤ)) := by
        rw [mulChar_mul_star_of_ne_zero χ hy0, mul_one, mul_assoc]
      _ = χ u * (primeAddExp p ((u * y).val : ℤ) * star (primeAddExp p (y.val : ℤ))) := by ring
  rw [houter, Finset.sum_comm]
  have hinner : ∀ u : ZMod p,
      (∑ y ∈ Finset.univ.erase (0 : ZMod p), primeAddExp p (((u - 1) * y).val : ℤ)) =
        (if u = 1 then (p : ℂ) else 0) - 1 := by
    intro u
    have htot := sum_primeAddExp_zmod_mul (p := p) (u - 1)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at htot
    simp only [mul_zero, ZMod.val_zero, CharP.cast_eq_zero, primeAddExp_zero, sub_eq_zero] at htot
    exact eq_sub_of_add_eq' htot
  have hsum_u :
      (∑ u : ZMod p, ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          χ u * primeAddExp p (((u - 1) * y).val : ℤ)) =
        ∑ u : ZMod p, χ u * ((if u = 1 then (p : ℂ) else 0) - 1) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, hinner]
  rw [hsum_u]
  have hchar_zero : ∑ u : ZMod p, χ u = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have hexpand :
      (∑ u : ZMod p, χ u * ((if u = 1 then (p : ℂ) else 0) - 1)) =
        (∑ u : ZMod p, if u = 1 then χ u * (p : ℂ) else 0) - ∑ u : ZMod p, χ u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu1
    · ring
    · ring
  rw [hexpand, hchar_zero, sub_zero, Finset.sum_ite_eq' Finset.univ (1 : ZMod p)]
  simp

/-- Squared Euclidean norm `‖primeGaussSum χ‖ ^ 2 = p` for `p` prime and `χ ≠ 1`. -/
theorem norm_sq_primeGaussSum {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    ‖primeGaussSum χ‖ ^ 2 = (p : ℝ) := by
  have hprod := primeGaussSum_mul_star_self hχ
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
  exact Complex.ofReal_injective (by simpa using hprod)

/-- **Exact Gauss-sum modulus**: for every prime `p` and every nonprincipal multiplicative character
`χ : MulChar (ZMod p) ℂ` (`χ ≠ 1`), `‖primeGaussSum χ‖ = √p`. -/
theorem norm_primeGaussSum_eq_sqrt {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    ‖primeGaussSum χ‖ = Real.sqrt (p : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (primeGaussSum χ)), norm_sq_primeGaussSum hχ]

/-- The Gauss sum of a nonprincipal character modulo a prime `p` is nonzero. -/
theorem primeGaussSum_ne_zero {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    primeGaussSum χ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_primeGaussSum_eq_sqrt hχ]
  exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

/-- Separability (shift formula) for prime Gauss sums: for `p` prime, `χ ≠ 1`, and *every* residue
class `b : ZMod p` (including `b = 0`), shifting the additive frequency by `b` multiplies
`primeGaussSum χ` by `star (χ b)`. -/
theorem sum_mulChar_mul_primeAddExp_zmod_mul {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (b : ZMod p) :
    ∑ x : ZMod p, χ x * primeAddExp p ((b * x).val : ℤ) =
      star (χ b) * primeGaussSum χ := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_mul, ZMod.val_zero, CharP.cast_eq_zero, primeAddExp_zero, mul_one,
      MulChar.map_zero, star_zero]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  · rw [primeGaussSum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ b hb)
      (fun x ↦ χ x * primeAddExp p ((b * x).val : ℤ))
      (fun y ↦ star (χ b) * (χ y * primeAddExp p (y.val : ℤ))) fun x ↦ ?_
    change χ x * primeAddExp p ((b * x).val : ℤ) =
      star (χ b) * (χ (b * x) * primeAddExp p ((b * x).val : ℤ))
    have hbx : χ x = star (χ b) * χ (b * x) := by
      rw [map_mul, ← mul_assoc, ← mulChar_inv_eq_star_of_ne_zero χ hb, ← map_mul,
        inv_mul_cancel₀ hb, map_one, one_mul]
    rw [← mul_assoc, ← hbx]

/-- Conjugated Gauss-sum shift identity: for `p` prime, `χ ≠ 1`, and every `b : ZMod p`, the
conjugated character-phase sum equals `χ b * star (primeGaussSum χ)`. -/
theorem sum_star_mulChar_mul_star_primeAddExp {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (b : ZMod p) :
    ∑ a : ZMod p, star (χ a) * star (primeAddExp p ((b * a).val : ℤ)) =
      χ b * star (primeGaussSum χ) := by
  have hshift := congrArg star (sum_mulChar_mul_primeAddExp_zmod_mul hχ b)
  rw [star_sum, star_mul, star_star, mul_comm (star (primeGaussSum χ))] at hshift
  convert hshift using 2 with a
  rw [star_mul, mul_comm]

/-- Bijection rewriting a sum over `ZMod p` as a sum over `Finset.range p`. -/
private lemma sum_zmod_eq_sum_range {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    ∑ x : ZMod p, f x = ∑ a ∈ Finset.range p, f (a : ZMod p) := by
  symm
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ : ((a₁ : ZMod p).val) = a₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁)
    have h₂ : ((a₂ : ZMod p).val) = a₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)
    rw [← h₁, ← h₂, heq]
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

/-- Decomposition `Finset.range p = insert 0 (Finset.Icc 1 (p - 1))` for `1 ≤ p`. -/
private lemma range_eq_insert_zero_Icc {p : ℕ} (hp : 1 ≤ p) :
    Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
  ext a
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

/-- **Finite-Fourier expansion of a nonprincipal multiplicative character modulo a prime `p`**:
for every `n : ℤ`, `χ (n : ZMod p)` expands as `(primeGaussSum χ / p)` times the conjugated
character-weighted sum of `exp(-2π i a n / p)` over `a ∈ Finset.Icc 1 (p - 1)`. -/
theorem mulChar_eq_gaussSum_fourier {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (n : ℤ) :
    χ (n : ZMod p) =
      (primeGaussSum χ / (p : ℂ)) *
        ∑ a ∈ Finset.Icc 1 (p - 1),
          star (χ (a : ZMod p)) *
            Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ)) := by
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsum_zmod :
      ∑ x : ZMod p, star (χ x) * star (primeAddExp p (((n : ZMod p) * x).val : ℤ)) =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          star (χ (a : ZMod p)) *
            Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ)) := by
    rw [sum_zmod_eq_sum_range, range_eq_insert_zero_Icc hp_pos]
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
    rw [Finset.sum_insert hnotmem]
    have h0 :
        star (χ ((0 : ℕ) : ZMod p)) *
          star (primeAddExp p (((n : ZMod p) * ((0 : ℕ) : ZMod p)).val : ℤ)) = 0 := by
      rw [Nat.cast_zero, MulChar.map_zero, star_zero, zero_mul]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hprod : (n : ZMod p) * (a : ZMod p) = (((a : ℤ) * n : ℤ) : ZMod p) := by
      push_cast
      ring
    rw [hprod, primeAddExp_zmod_val_intCast, star_primeAddExp, primeAddExp_neg_mul_eq_exp]
    push_cast
    rfl
  rw [← hsum_zmod, sum_star_mulChar_mul_star_primeAddExp hχ (n : ZMod p)]
  calc
    χ (n : ZMod p) = χ (n : ZMod p) * ((p : ℂ) / (p : ℂ)) := by rw [div_self hpC, mul_one]
    _ = χ (n : ZMod p) * ((primeGaussSum χ * star (primeGaussSum χ)) / (p : ℂ)) := by
      rw [primeGaussSum_mul_star_self hχ]
    _ = (primeGaussSum χ / (p : ℂ)) * (χ (n : ZMod p) * star (primeGaussSum χ)) := by ring

/-! ### Section 4: Geometric Exponential Kernel and Jordan's Sine Lower Bound -/

/-- Telescoping identity for integer-interval geometric exponential sums over `Ioc M (M + N)`. -/
theorem one_sub_exp_mul_sum_Ioc_exp (p a : ℕ) (M : ℤ) (N : ℕ) :
    (1 - Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ)) =
      Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + 1 : ℤ) : ℂ) / (p : ℂ)) -
        Complex.exp
          (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + (N : ℤ) + 1 : ℤ) : ℂ) / (p : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIoc : Finset.Ioc M (M + ((N + 1 : ℕ) : ℤ)) =
        insert (M + (N : ℤ) + 1) (Finset.Ioc M (M + (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : M + (N : ℤ) + 1 ∉ Finset.Ioc M (M + (N : ℤ)) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.sum_insert hnotmem, mul_add, ih]
    have hstep :
        Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) *
            Complex.exp
              (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + (N : ℤ) + 1 : ℤ) : ℂ) / (p : ℂ)) =
          Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) *
            ((M + ((N + 1 : ℕ) : ℤ) + 1 : ℤ) : ℂ) / (p : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hstep]
    ring

/-- Chord-length identity `‖1 - exp(-2 i θ)‖ = 2 * |sin θ|` for every real angle `θ : ℝ`. -/
theorem norm_one_sub_exp_neg_two_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (- 2 * (θ : ℂ) * Complex.I)‖ = 2 * |Real.sin θ| := by
  have hfactor :
      (1 : ℂ) - Complex.exp (- 2 * (θ : ℂ) * Complex.I) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    have h2 : ((-θ : ℝ) : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I =
        - 2 * (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_zero, h2]
  have hdiff :
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        2 * (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [hfactor, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I (-θ), one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

/-- Symmetry of `sin(π a / p)` under `a ↦ min a (p - a)` for `1 ≤ a ≤ p - 1`. -/
theorem sin_pi_mul_div_eq_sin_min {p a : ℕ} (ha : a ∈ Finset.Icc 1 (p - 1)) :
    Real.sin (Real.pi * (a : ℝ) / (p : ℝ)) =
      Real.sin (Real.pi * (min a (p - a) : ℝ) / (p : ℝ)) := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
  have hp_pos : 0 < p := by omega
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  rcases le_total (a : ℝ) ((p : ℝ) - (a : ℝ)) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge]
    have hsub :
        Real.pi * ((p : ℝ) - (a : ℝ)) / (p : ℝ) =
          Real.pi - Real.pi * (a : ℝ) / (p : ℝ) := by
      field_simp [hpR_ne]
    rw [hsub, Real.sin_pi_sub]

/-- Jordan's inequality lower bound `2 * min a (p - a) / p ≤ sin(π a / p)` on `Icc 1 (p - 1)`. -/
theorem two_mul_min_div_le_sin_pi_mul_div {p a : ℕ} (ha : a ∈ Finset.Icc 1 (p - 1)) :
    2 * (min a (p - a) : ℝ) / (p : ℝ) ≤ Real.sin (Real.pi * (a : ℝ) / (p : ℝ)) := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℝ := min (a : ℝ) ((p : ℝ) - (a : ℝ))
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hapR : (a : ℝ) + 1 ≤ (p : ℝ) := by
    have hnat : a + 1 ≤ p := by omega
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one (le_min haR (by linarith))
  have hm2 : 2 * m ≤ (p : ℝ) := by
    linarith [min_le_left (a : ℝ) ((p : ℝ) - (a : ℝ)), min_le_right (a : ℝ) ((p : ℝ) - (a : ℝ))]
  have hx0 : 0 ≤ Real.pi * m / (p : ℝ) := by positivity
  have hx_pi2 : Real.pi * m / (p : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hpR_pos zero_lt_two]
    nlinarith [Real.pi_pos, hm2]
  have hjordan := Real.mul_le_sin hx0 hx_pi2
  have hcancel : 2 / Real.pi * (Real.pi * m / (p : ℝ)) = 2 * m / (p : ℝ) := by
    field_simp [Real.pi_ne_zero, hpR_pos.ne']
  rw [sin_pi_mul_div_eq_sin_min ha]
  simpa only [m, hcancel] using hjordan

/-- Lower bound `4 * min a (p - a) / p ≤ ‖1 - exp(-2π i a / p)‖` for `a ∈ Finset.Icc 1 (p - 1)`. -/
theorem four_mul_min_div_le_norm_one_sub_exp {p a : ℕ} (ha : a ∈ Finset.Icc 1 (p - 1)) :
    4 * (min a (p - a) : ℝ) / (p : ℝ) ≤
      ‖(1 : ℂ) - Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))‖ := by
  have hexp :
      - 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ) =
        - 2 * ((Real.pi * (a : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, norm_one_sub_exp_neg_two_mul_I]
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hapR : (a : ℝ) + 1 ≤ (p : ℝ) := by
    have hnat : a + 1 ≤ p := by omega
    exact_mod_cast hnat
  have hm_nonneg : (0 : ℝ) ≤ min (a : ℝ) ((p : ℝ) - (a : ℝ)) :=
    le_trans zero_le_one (le_min haR (by linarith))
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_lower := two_mul_min_div_le_sin_pi_mul_div ha
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (a : ℝ) / (p : ℝ)) := by
    refine le_trans ?_ hsin_lower
    exact div_nonneg (mul_nonneg zero_le_two hm_nonneg) hp_pos.le
  rw [abs_of_nonneg hsin_nonneg]
  have h4 :
      4 * min (a : ℝ) ((p : ℝ) - (a : ℝ)) / (p : ℝ) =
        2 * (2 * min (a : ℝ) ((p : ℝ) - (a : ℝ)) / (p : ℝ)) := by ring
  linarith

/-- **Dirichlet / geometric exponential kernel bound**: for every prime `p`, every nonzero residue
representative `a ∈ Finset.Icc 1 (p - 1)`, and every interval `Finset.Ioc M (M + N)`,
`‖∑_{n ∈ Ioc M (M + N)} exp(-2π i a n / p)‖ ≤ p / (2 * min a (p - a))`. -/
theorem norm_sum_Ioc_exp_neg_two_pi_I_le {p : ℕ} [Fact p.Prime] {a : ℕ}
    (ha : a ∈ Finset.Icc 1 (p - 1)) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ))‖ ≤
      (p : ℝ) / (2 * (min a (p - a) : ℝ)) := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hapR : (a : ℝ) + 1 ≤ (p : ℝ) := by
    have hnat : a + 1 ≤ p := by omega
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (min a (p - a) : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_min haR (by linarith))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have htel := congrArg norm (one_sub_exp_mul_sum_Ioc_exp p a M N)
  rw [norm_mul] at htel
  have hunit : ∀ k : ℤ,
      ‖Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (p : ℂ))‖ = 1 := by
    intro k
    have ha_int : (a : ℂ) = ((a : ℤ) : ℂ) := by simp
    rw [ha_int, ← primeAddExp_neg_mul_eq_exp]
    exact norm_primeAddExp p (-((a : ℤ) * k))
  have hnum :
      ‖Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + 1 : ℤ) : ℂ) / (p : ℂ)) -
          Complex.exp
            (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + (N : ℤ) + 1 : ℤ) : ℂ) / (p : ℂ))‖ ≤
        2 := by
    calc
      ‖Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + 1 : ℤ) : ℂ) / (p : ℂ)) -
          Complex.exp
            (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + (N : ℤ) + 1 : ℤ) : ℂ) / (p : ℂ))‖ ≤
        ‖Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + 1 : ℤ) : ℂ) / (p : ℂ))‖ +
          ‖Complex.exp
            (- 2 * Real.pi * Complex.I * (a : ℂ) * ((M + (N : ℤ) + 1 : ℤ) : ℂ) / (p : ℂ))‖ :=
        norm_sub_le _ _
      _ = 1 + 1 := by rw [hunit (M + 1), hunit (M + (N : ℤ) + 1)]
      _ = 2 := by norm_num
  have hden := four_mul_min_div_le_norm_one_sub_exp ha
  set S : ℝ :=
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ))‖
  have hS_nonneg : 0 ≤ S := norm_nonneg _
  have hprod_le : (4 * (min a (p - a) : ℝ) / (p : ℝ)) * S ≤ 2 := by
    calc
      (4 * (min a (p - a) : ℝ) / (p : ℝ)) * S ≤
          ‖(1 : ℂ) - Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))‖ * S :=
        mul_le_mul_of_nonneg_right hden hS_nonneg
      _ ≤ 2 := by linarith [htel, hnum]
  have h4m_pos : 0 < 4 * (min a (p - a) : ℝ) := by positivity
  have hdiv_pos : 0 < 4 * (min a (p - a) : ℝ) / (p : ℝ) := div_pos h4m_pos hp_pos
  rw [← le_div_iff₀' hdiv_pos] at hprod_le
  have hsimp : 2 / (4 * (min a (p - a) : ℝ) / (p : ℝ)) =
      (p : ℝ) / (2 * (min a (p - a) : ℝ)) := by
    field_simp [hp_pos.ne', hm_pos.ne']
    ring
  rwa [hsimp] at hprod_le

/-! ### Section 5: Integral-Comparison Harmonic Sum Bound and Symmetry Pairing -/

/-- Integral comparison `1 / m ≤ ∫_{m-1}^m (1 / x) dx` for every integer `m ≥ 2`. -/
theorem one_div_le_integral_one_div {m : ℕ} (hm : 2 ≤ m) :
    1 / (m : ℝ) ≤ ∫ x : ℝ in ((m : ℝ) - 1)..(m : ℝ), 1 / x := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hle : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
  have hint_const :
      ∫ _ : ℝ in ((m : ℝ) - 1)..(m : ℝ), (1 / (m : ℝ)) = 1 / (m : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hint_const]
  refine intervalIntegral.integral_mono_on hle (intervalIntegrable_const) ?_ ?_
  · have hzero_not_mem : (0 : ℝ) ∉ [[(m : ℝ) - 1, (m : ℝ)]] :=
      Set.notMem_uIcc_of_lt hm1_pos hm_pos
    exact (continuousOn_const.div continuousOn_id fun x hx ↦
      ne_of_mem_of_not_mem hx hzero_not_mem).intervalIntegrable
  · intro x hx
    exact one_div_le_one_div_of_le (lt_of_lt_of_le hm1_pos hx.1) hx.2

/-- Logarithmic increment bound `1 / m ≤ log m - log (m - 1)` for `m ≥ 2`, obtained by evaluating
`∫_{m-1}^m (1 / x) dx`. -/
theorem one_div_le_log_sub_log {m : ℕ} (hm : 2 ≤ m) :
    1 / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  calc
    1 / (m : ℝ) ≤ ∫ x : ℝ in ((m : ℝ) - 1)..(m : ℝ), 1 / x := one_div_le_integral_one_div hm
    _ = Real.log ((m : ℝ) / ((m : ℝ) - 1)) := integral_one_div_of_pos hm1_pos hm_pos
    _ = Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) := Real.log_div hm_pos.ne' hm1_pos.ne'
    _ = Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]

/-- Telescoping bound `∑_{m=2}^K (1 / m) ≤ log K` for `1 ≤ K`. -/
theorem sum_Icc_two_one_div_le_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 2 K, (1 / (m : ℝ)) ≤ Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have hterm := one_div_le_log_sub_log (m := k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hterm
      linarith [ih hk1, hterm]

/-- Harmonic sum bound `∑_{m=1}^K (1 / m) ≤ 1 + log K` for every `1 ≤ K`. -/
theorem sum_Icc_one_div_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
  rw [hsplit, Finset.sum_insert hnotmem, Nat.cast_one, div_one]
  linarith [sum_Icc_two_one_div_le_log hK]

/-- **Prime-modulus harmonic sum bound**: for every prime `p`,
`∑_{m ∈ Icc 1 ((p - 1) / 2)} (1 / m) ≤ 1 + log p`. -/
theorem sum_Icc_half_prime_one_div_le_one_add_log (p : ℕ) [Fact p.Prime] :
    ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (1 / (m : ℝ)) ≤ 1 + Real.log (p : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · have hlog_nonneg : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have hempty : Finset.Icc 1 ((2 - 1) / 2) = ∅ := by decide
    rw [hempty, Finset.sum_empty]
    linarith
  · have hK1 : 1 ≤ (p - 1) / 2 := by omega
    have hK_le : ((p - 1) / 2 : ℕ) ≤ p := by omega
    have hK_pos : (0 : ℝ) < (((p - 1) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hK1
    have hlog_le : Real.log (((p - 1) / 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hK_pos (Nat.cast_le.mpr hK_le)
    linarith [sum_Icc_one_div_le_one_add_log hK1, hlog_le]

/-- Symmetry pairing `a ↔ p - a` on `Finset.Icc 1 (p - 1)` for odd `p ≥ 3`:
`∑_{a=1}^{p-1} (1 / min a (p - a)) = 2 * ∑_{m=1}^{(p-1)/2} (1 / m)`. -/
theorem sum_Icc_one_div_min_sub_eq_two_mul {p : ℕ} (hodd : Odd p) (hp3 : 3 ≤ p) :
    ∑ a ∈ Finset.Icc 1 (p - 1), (1 / (min a (p - a) : ℝ)) =
      2 * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (1 / (m : ℝ)) := by
  rcases hodd with ⟨H, rfl⟩
  have hH1 : 1 ≤ H := by omega
  have hdiv : (2 * H + 1 - 1) / 2 = H := by omega
  have htop : 2 * H + 1 - 1 = 2 * H := by omega
  rw [hdiv, htop]
  have hunion : Finset.Icc 1 (2 * H) = Finset.Icc 1 H ∪ Finset.Icc (H + 1) (2 * H) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) (2 * H)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hleft :
      ∑ a ∈ Finset.Icc 1 H, (1 / min (a : ℝ) (((2 * H + 1 : ℕ) : ℝ) - (a : ℝ))) =
        ∑ m ∈ Finset.Icc 1 H, (1 / (m : ℝ)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haH : (a : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2
    have hcast : ((2 * H + 1 : ℕ) : ℝ) = 2 * (H : ℝ) + 1 := by
      push_cast
      ring
    rw [min_eq_left (by linarith)]
  have hright :
      ∑ a ∈ Finset.Icc (H + 1) (2 * H), (1 / min (a : ℝ) (((2 * H + 1 : ℕ) : ℝ) - (a : ℝ))) =
        ∑ m ∈ Finset.Icc 1 H, (1 / (m : ℝ)) := by
    symm
    refine Finset.sum_bij (fun m _ ↦ 2 * H + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨2 * H + 1 - a, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm_le : m ≤ 2 * H + 1 := by omega
      have hmH : (m : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hm.2
      have hcast : ((2 * H + 1 : ℕ) : ℝ) = 2 * (H : ℝ) + 1 := by
        push_cast
        ring
      rw [Nat.cast_sub hm_le]
      have hsub : ((2 * H + 1 : ℕ) : ℝ) - (((2 * H + 1 : ℕ) : ℝ) - (m : ℝ)) = (m : ℝ) := by ring
      rw [hsub, min_eq_right (by linarith)]
  rw [hleft, hright, two_mul]

/-- Weighted symmetry sum `∑_{a=1}^{p-1} p / (2 * min a (p - a)) = p * ∑_{m=1}^{(p-1)/2} (1 / m)`
for odd `p ≥ 3`. -/
theorem sum_Icc_div_two_mul_min_eq {p : ℕ} (hodd : Odd p) (hp3 : 3 ≤ p) :
    ∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℝ) / (2 * (min a (p - a) : ℝ))) =
      (p : ℝ) * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (1 / (m : ℝ)) := by
  have hrew :
      (∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℝ) / (2 * (min a (p - a) : ℝ)))) =
        ((p : ℝ) / 2) * ∑ a ∈ Finset.Icc 1 (p - 1), (1 / (min a (p - a) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hrew, sum_Icc_one_div_min_sub_eq_two_mul hodd hp3]
  ring

/-! ### Section 6: The Pólya–Vinogradov Inequality for Prime Moduli -/

/-- **Sharp Pólya–Vinogradov bound for nonprincipal characters modulo a prime `p`**:
for `[Fact p.Prime]`, `χ ≠ 1`, `M : ℤ`, and `N : ℕ`,
`‖∑_{n ∈ Ioc M (M + N)} χ (n : ZMod p)‖ ≤ √p * (1 + log p)`. -/
theorem norm_sum_Ioc_mulChar_le_sqrt_mul_one_add_log {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp3 : 3 ≤ p := three_le_of_mulChar_ne_one hχ
  have hodd : Odd p := odd_of_mulChar_ne_one hχ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg (p : ℝ)
  have hf :
      (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)) =
        (primeGaussSum χ / (p : ℂ)) *
          ∑ a ∈ Finset.Icc 1 (p - 1),
            star (χ (a : ZMod p)) *
              ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ)) := by
    trans ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        (primeGaussSum χ / (p : ℂ)) *
          ∑ a ∈ Finset.Icc 1 (p - 1),
            star (χ (a : ZMod p)) *
              Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ))
    · refine Finset.sum_congr rfl fun n _ ↦ mulChar_eq_gaussSum_fourier hχ n
    · rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
  rw [hf, norm_mul, norm_div, norm_primeGaussSum_eq_sqrt hχ, Complex.norm_natCast]
  have hsum_le :
      ‖∑ a ∈ Finset.Icc 1 (p - 1),
          star (χ (a : ZMod p)) *
            ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
              Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ))‖ ≤
        ∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℝ) / (2 * (min a (p - a) : ℝ))) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a ha ↦ ?_)
    rw [norm_mul, norm_star]
    have hchar_le : ‖χ (a : ZMod p)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (a : ZMod p)
    have hexp_le := norm_sum_Ioc_exp_neg_two_pi_I_le ha M N
    calc
      ‖χ (a : ZMod p)‖ *
          ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
              Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ))‖ ≤
        1 * ((p : ℝ) / (2 * (min a (p - a) : ℝ))) :=
        mul_le_mul hchar_le hexp_le (norm_nonneg _) zero_le_one
      _ = (p : ℝ) / (2 * (min a (p - a) : ℝ)) := one_mul _
  calc
    (Real.sqrt (p : ℝ) / (p : ℝ)) *
        ‖∑ a ∈ Finset.Icc 1 (p - 1),
            star (χ (a : ZMod p)) *
              ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
                Complex.exp (- 2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (p : ℂ))‖ ≤
      (Real.sqrt (p : ℝ) / (p : ℝ)) *
        ∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℝ) / (2 * (min a (p - a) : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg hsqrt_nonneg hp_pos.le)
    _ = (Real.sqrt (p : ℝ) / (p : ℝ)) *
          ((p : ℝ) * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (1 / (m : ℝ))) := by
      rw [sum_Icc_div_two_mul_min_eq hodd hp3]
    _ = Real.sqrt (p : ℝ) * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (1 / (m : ℝ)) := by
      field_simp [hp_pos.ne']
    _ ≤ Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_Icc_half_prime_one_div_le_one_add_log p) hsqrt_nonneg

/-- **Pólya–Vinogradov inequality for nonprincipal multiplicative characters modulo a prime `p`**
(Pólya 1918, Vinogradov 1918, Davenport Ch. 23, Iwaniec–Kowalski Theorem 12.4). -/
theorem norm_sum_Ioc_mulChar_le_polyaVinogradov {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hsharp := norm_sum_Ioc_mulChar_le_sqrt_mul_one_add_log hχ M N
  have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg (p : ℝ)
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le)
  have hrhs_nonneg : 0 ≤ Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) :=
    mul_nonneg hsqrt_nonneg (by linarith)
  linarith

/-- **Pólya–Vinogradov inequality for nonprincipal Dirichlet characters modulo a prime `p`**. -/
theorem norm_sum_Ioc_dirichletCharacter_le_polyaVinogradov {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) :=
  norm_sum_Ioc_mulChar_le_polyaVinogradov hχ M N

/-- Natural-number interval corollary of the Pólya–Vinogradov inequality over `Finset.Ioc M N`. -/
theorem norm_sum_Ioc_nat_mulChar_le_polyaVinogradov {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M N, χ (n : ZMod p)‖ ≤
      2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  rcases le_or_gt M N with hle | hgt
  · have hbij :
        ∑ n ∈ Finset.Ioc M N, χ (n : ZMod p) =
          ∑ m ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + ((N - M : ℕ) : ℤ)), χ (m : ZMod p) := by
      refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Ioc] at hn ⊢
        omega
      · intro n₁ _ n₂ _ heq
        exact Int.ofNat.inj heq
      · intro m hm
        simp only [Finset.mem_Ioc] at hm
        refine ⟨m.toNat, ?_, ?_⟩
        · simp only [Finset.mem_Ioc]
          omega
        · omega
      · intro n _
        simp
    rw [hbij]
    exact norm_sum_Ioc_mulChar_le_polyaVinogradov hχ (M : ℤ) (N - M)
  · have hempty : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, norm_zero]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg (p : ℝ)
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le)
    positivity

/-! ### Section 7: Concrete Legendre Witnesses (`p = 5`, `p = 7`) and Sharpness Counterexample -/

/-- The complex-valued **Legendre multiplicative character** modulo a prime `p`, defined by
embedding `quadraticChar (ZMod p) : MulChar (ZMod p) ℤ` into `ℂ`. -/
noncomputable def primeLegendreChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Definitional unfolding of `primeLegendreChar`. -/
theorem primeLegendreChar_def (p : ℕ) [Fact p.Prime] :
    primeLegendreChar p = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :=
  rfl

/-- Pointwise evaluation of `primeLegendreChar p` via `quadraticChar (ZMod p)`. -/
theorem primeLegendreChar_apply (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    primeLegendreChar p x = (quadraticChar (ZMod p) x : ℂ) :=
  rfl

/-- At `p = 2`, the Legendre character `primeLegendreChar 2` equals the principal character `1`. -/
@[simp]
theorem primeLegendreChar_two :
    primeLegendreChar 2 = 1 :=
  mulChar_mod_two_eq_one (primeLegendreChar 2)

/-- `primeLegendreChar p` is a quadratic multiplicative character (`χ x ∈ {0, 1, -1}`). -/
theorem primeLegendreChar_isQuadratic (p : ℕ) [Fact p.Prime] :
    (primeLegendreChar p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)

/-- Every value of `primeLegendreChar p` is fixed under complex conjugation (`star χ = χ`). -/
theorem star_primeLegendreChar (p : ℕ) [Fact p.Prime] :
    star (primeLegendreChar p) = primeLegendreChar p := by
  ext u
  rw [MulChar.star_apply, primeLegendreChar_apply, RCLike.star_def, map_intCast]

/-- For every odd prime `p ≠ 2`, `primeLegendreChar p` is nonprincipal
(`primeLegendreChar p ≠ 1`). -/
theorem primeLegendreChar_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    primeLegendreChar p ≠ 1 := by
  rw [primeLegendreChar_def, MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp
  exact quadraticChar_ne_one hchar

/-- Signed Gauss-sum square formula `(primeGaussSum (primeLegendreChar p)) ^ 2 = χ(-1) * p` for
every odd prime `p ≠ 2`. -/
theorem primeGaussSum_primeLegendreChar_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    primeGaussSum (primeLegendreChar p) ^ 2 = primeLegendreChar p (-1) * (p : ℂ) := by
  have hne : primeLegendreChar p ≠ 1 := primeLegendreChar_ne_one hp
  have hconj :
      star (primeGaussSum (primeLegendreChar p)) =
        primeLegendreChar p (-1) * primeGaussSum (primeLegendreChar p) := by
    rw [primeGaussSum, star_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p))
      (fun x ↦ star (primeLegendreChar p x * primeAddExp p (x.val : ℤ)))
      (fun y ↦ primeLegendreChar p (-1) * (primeLegendreChar p y * primeAddExp p (y.val : ℤ)))
      fun x ↦ ?_
    change star (primeLegendreChar p x * primeAddExp p (x.val : ℤ)) =
      primeLegendreChar p (-1) * (primeLegendreChar p (-x) * primeAddExp p ((-x).val : ℤ))
    have hstar_x : star (primeLegendreChar p x) = primeLegendreChar p x := by
      rw [← MulChar.star_apply, star_primeLegendreChar]
    have hneg_x : primeLegendreChar p (-1) * primeLegendreChar p (-x) =
        primeLegendreChar p x := by
      rw [← map_mul]
      have hmul : (-1 : ZMod p) * (-x) = x := by ring
      rw [hmul]
    rw [star_mul, mul_comm, hstar_x, ← primeAddExp_zmod_neg, ← mul_assoc, hneg_x]
  have hsq_neg1 : primeLegendreChar p (-1) * primeLegendreChar p (-1) = 1 := by
    rw [← map_mul]
    have h1 : (-1 : ZMod p) * (-1 : ZMod p) = 1 := by ring
    rw [h1, map_one]
  have hprod := primeGaussSum_mul_star_self hne
  rw [hconj] at hprod
  calc
    primeGaussSum (primeLegendreChar p) ^ 2 =
        1 * (primeGaussSum (primeLegendreChar p) * primeGaussSum (primeLegendreChar p)) := by ring
    _ = (primeLegendreChar p (-1) * primeLegendreChar p (-1)) *
          (primeGaussSum (primeLegendreChar p) * primeGaussSum (primeLegendreChar p)) := by
      rw [hsq_neg1]
    _ = primeLegendreChar p (-1) *
          (primeGaussSum (primeLegendreChar p) *
            (primeLegendreChar p (-1) * primeGaussSum (primeLegendreChar p))) := by ring
    _ = primeLegendreChar p (-1) * (p : ℂ) := by rw [hprod]

/-- Pólya–Vinogradov bound specialized to the Legendre character modulo any odd prime `p ≠ 2`. -/
theorem norm_sum_Ioc_primeLegendreChar_le_polyaVinogradov {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), primeLegendreChar p (n : ZMod p)‖ ≤
      2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) :=
  norm_sum_Ioc_mulChar_le_polyaVinogradov (primeLegendreChar_ne_one hp) M N

/-- Scoped primality witness for `p = 5`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality witness for `p = 7`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete Producer 1: nonprincipality of the even Legendre character modulo `5`. -/
theorem primeLegendreChar_five_ne_one : primeLegendreChar 5 ≠ 1 :=
  primeLegendreChar_ne_one (by decide)

/-- Explicit values of `primeLegendreChar 5` confirming even parity (`χ(-1) = 1`) and quadratic
nonresidue `χ(2) = -1`. -/
theorem primeLegendreChar_five_values :
    primeLegendreChar 5 1 = 1 ∧ primeLegendreChar 5 2 = -1 ∧ primeLegendreChar 5 (-1) = 1 := by
  have h1 : quadraticChar (ZMod 5) 1 = 1 := by decide
  have h2 : quadraticChar (ZMod 5) 2 = -1 := by decide
  have h4 : quadraticChar (ZMod 5) (-1) = 1 := by decide
  exact ⟨by simp [primeLegendreChar_apply, h1],
    by simp [primeLegendreChar_apply, h2],
    by simp [primeLegendreChar_apply, h4]⟩

/-- Unconditional Gauss-sum square and modulus for the concrete Legendre character modulo `5`. -/
theorem primeGaussSum_primeLegendreChar_five :
    primeGaussSum (primeLegendreChar 5) ^ 2 = 5 ∧
      ‖primeGaussSum (primeLegendreChar 5)‖ = Real.sqrt 5 := by
  refine ⟨?_, ?_⟩
  · rw [primeGaussSum_primeLegendreChar_sq (by decide), primeLegendreChar_five_values.2.2, one_mul]
    norm_num
  · simpa using norm_primeGaussSum_eq_sqrt primeLegendreChar_five_ne_one

/-- Unconditional Pólya–Vinogradov bound for the concrete Legendre character modulo `5`. -/
theorem norm_sum_Ioc_primeLegendreChar_five_le (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), primeLegendreChar 5 (n : ZMod 5)‖ ≤
      2 * Real.sqrt 5 * (1 + Real.log 5) := by
  simpa using norm_sum_Ioc_mulChar_le_polyaVinogradov primeLegendreChar_five_ne_one M N

/-- Concrete Producer 2: nonprincipality of the odd Legendre character modulo `7`. -/
theorem primeLegendreChar_seven_ne_one : primeLegendreChar 7 ≠ 1 :=
  primeLegendreChar_ne_one (by decide)

/-- Explicit values of `primeLegendreChar 7` confirming odd parity (`χ(-1) = -1`) and quadratic
nonresidue `χ(3) = -1`. -/
theorem primeLegendreChar_seven_values :
    primeLegendreChar 7 1 = 1 ∧ primeLegendreChar 7 3 = -1 ∧ primeLegendreChar 7 (-1) = -1 := by
  have h1 : quadraticChar (ZMod 7) 1 = 1 := by decide
  have h3 : quadraticChar (ZMod 7) 3 = -1 := by decide
  have h6 : quadraticChar (ZMod 7) (-1) = -1 := by decide
  exact ⟨by simp [primeLegendreChar_apply, h1],
    by simp [primeLegendreChar_apply, h3],
    by simp [primeLegendreChar_apply, h6]⟩

/-- Unconditional Gauss-sum square `-7` and modulus `√7` for the odd Legendre character mod `7`. -/
theorem primeGaussSum_primeLegendreChar_seven :
    primeGaussSum (primeLegendreChar 7) ^ 2 = -7 ∧
      ‖primeGaussSum (primeLegendreChar 7)‖ = Real.sqrt 7 := by
  refine ⟨?_, ?_⟩
  · rw [primeGaussSum_primeLegendreChar_sq (by decide), primeLegendreChar_seven_values.2.2]
    norm_num
  · simpa using norm_primeGaussSum_eq_sqrt primeLegendreChar_seven_ne_one

/-- Unconditional Pólya–Vinogradov bound for the concrete Legendre character modulo `7`. -/
theorem norm_sum_Ioc_primeLegendreChar_seven_le (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), primeLegendreChar 7 (n : ZMod 7)‖ ≤
      2 * Real.sqrt 7 * (1 + Real.log 7) := by
  simpa using norm_sum_Ioc_mulChar_le_polyaVinogradov primeLegendreChar_seven_ne_one M N

/-- Summing any `ZMod p`-periodic function over a complete integer period `Finset.Ioc m (m + p)`
recovers its full sum over `ZMod p`. -/
theorem sum_Ioc_add_period_zmod {p : ℕ} [NeZero p] (m : ℤ) (f : ZMod p → ℂ) :
    ∑ n ∈ Finset.Ioc m (m + (p : ℤ)), f (n : ZMod p) = ∑ x : ZMod p, f x := by
  have hrange :
      ∑ n ∈ Finset.Ioc m (m + (p : ℤ)), f (n : ZMod p) =
        ∑ j ∈ Finset.range p, f ((m + 1 + (j : ℤ) : ℤ) : ZMod p) := by
    symm
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ m + 1 + (j : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ioc]
      omega
    · intro j₁ _ j₂ _ heq
      omega
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      refine ⟨(n - (m + 1)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
  rw [hrange]
  have hshift :
      ∑ x : ZMod p, f x = ∑ y : ZMod p, f ((m : ZMod p) + 1 + y) := by
    symm
    exact Fintype.sum_equiv (Equiv.addLeft ((m : ZMod p) + 1))
      (fun y ↦ f ((m : ZMod p) + 1 + y)) (fun x ↦ f x) (fun _ ↦ rfl)
  rw [hshift, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

/-- Over one complete period of length `p`, the principal character `(1 : MulChar (ZMod p) ℂ)`
sums to `p - 1`. -/
private lemma sum_Ioc_principal_mulChar_period {p : ℕ} [Fact p.Prime] (m : ℤ) :
    ∑ n ∈ Finset.Ioc m (m + (p : ℤ)), (1 : MulChar (ZMod p) ℂ) (n : ZMod p) =
      ((p - 1 : ℕ) : ℂ) := by
  rw [sum_Ioc_add_period_zmod, MulChar.sum_one_eq_card_units, Fintype.card_units, ZMod.card]

/-- Over `k` complete periods `Finset.Ioc 0 (p * k)`, the principal character modulo a prime `p`
sums to `(p - 1) * k`. -/
theorem sum_Ioc_principal_mulChar_mul_period {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∑ n ∈ Finset.Ioc 0 ((p : ℤ) * (k : ℤ)), (1 : MulChar (ZMod p) ℂ) (n : ZMod p) =
      (((p - 1) * k : ℕ) : ℂ) := by
  have hp_pos : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsplit :
        Finset.Ioc (0 : ℤ) ((p : ℤ) * ((k + 1 : ℕ) : ℤ)) =
          Finset.Ioc 0 ((p : ℤ) * (k : ℤ)) ∪
            Finset.Ioc ((p : ℤ) * (k : ℤ)) ((p : ℤ) * (k : ℤ) + (p : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (p : ℤ) * (k : ℤ) := mul_nonneg hp_pos (Nat.cast_nonneg k)
      have h2 : (p : ℤ) * (k : ℤ) ≤ (p : ℤ) * (k : ℤ) + (p : ℤ) := by linarith
      have hend : (p : ℤ) * ((k + 1 : ℕ) : ℤ) = (p : ℤ) * (k : ℤ) + (p : ℤ) := by
        push_cast
        ring
      rw [hend]
      exact (Finset.Ioc_union_Ioc_eq_Ioc h1 h2).symm
    have hdisj :
        Disjoint (Finset.Ioc (0 : ℤ) ((p : ℤ) * (k : ℤ)))
          (Finset.Ioc ((p : ℤ) * (k : ℤ)) ((p : ℤ) * (k : ℤ) + (p : ℤ))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Ioc] at hn1 hn2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, sum_Ioc_principal_mulChar_period]
    push_cast
    ring

/-- **Sharpness counterexample (exact norm growth for the principal character `χ = 1`)**: for every
prime `p` and every `k : ℕ`,
`‖∑_{n ∈ Ioc 0 (p * k)} (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ = (p - 1) * k`. -/
theorem norm_sum_Ioc_principal_mulChar_mul_period {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ‖∑ n ∈ Finset.Ioc 0 ((p : ℤ) * (k : ℤ)), (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ =
      ((p - 1 : ℕ) : ℝ) * (k : ℝ) := by
  rw [sum_Ioc_principal_mulChar_mul_period, Complex.norm_natCast, Nat.cast_mul]

/-- Unboundedness of character sums for the principal character `χ = 1`: for every prime `p` and
every real threshold `B`, some `k`-period character sum strictly exceeds `B`. -/
theorem exists_lt_norm_sum_Ioc_principal_mulChar {p : ℕ} [Fact p.Prime] (B : ℝ) :
    ∃ k : ℕ,
      B < ‖∑ n ∈ Finset.Ioc 0 ((p : ℤ) * (k : ℤ)), (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    have hnat : 1 ≤ p - 1 := by omega
    exact_mod_cast hnat
  let k : ℕ := Nat.floor (max 0 B) + 1
  refine ⟨k, ?_⟩
  rw [norm_sum_Ioc_principal_mulChar_mul_period]
  have hk_gt : max 0 B < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one (max 0 B)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hB_lt_k : B < (k : ℝ) := lt_of_le_of_lt (le_max_right 0 B) hk_gt
  nlinarith

/-- **Sharpness counterexample (failure of the Pólya–Vinogradov inequality at `χ = 1`)**: for every
prime `p`, the principal character `(1 : MulChar (ZMod p) ℂ)` violates the uniform `O(√p log p)`
bound across intervals `Finset.Ioc M (M + N)`, proving that `hχ : χ ≠ 1` is strictly necessary. -/
theorem not_forall_norm_sum_Ioc_principal_le_polyaVinogradov (p : ℕ) [Fact p.Prime] :
    ¬ ∀ (M : ℤ) (N : ℕ),
      ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ ≤
        2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  intro hforall
  obtain ⟨k, hk⟩ :=
    exists_lt_norm_sum_Ioc_principal_mulChar (p := p)
      (2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))
  have hspecial := hforall 0 (p * k)
  have hcast : (0 : ℤ) + ((p * k : ℕ) : ℤ) = (p : ℤ) * (k : ℤ) := by
    push_cast
    ring
  rw [hcast] at hspecial
  linarith

end BurgessPrimeBound
