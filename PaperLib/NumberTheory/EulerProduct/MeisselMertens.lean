module

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.LFunctions.Mertens

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.SumPrimePow

/-!
# Quantitative Rational Mertens Estimates and the Meissel–Mertens Constant

This module develops explicit quantitative Mertens estimates over $\mathbb{Q}$, the prime
reciprocal summatory function, classical prime logarithmic defects, the Meissel–Mertens constant,
and its Euler–Mascheroni closed form:
* summability of prime reciprocal squares and the explicit tail bound
  $\sum_{p > x} 1 / p^2 \le \frac{4 \log 4}{x \log x}$ for $x > e$;
* the explicit first Mertens estimate $\bigl|\sum_{p \le \lfloor x \rfloor} \frac{\log p}{p} -
  \log x\bigr| \le 7$ for $x \ge 2$;
* `EulerProduct.mertensSecondSum`, `EulerProduct.primeLogDefect`, and
  `EulerProduct.meisselMertensConstant`, identified with `TauCeti.LFunctions.mertensConstant ℚ`;
* the refined second Mertens estimate $\bigl|M_2(x) - \log\log x - B\bigr| \le \frac{15}{\log x}$
  for $x \ge 2$ and limit $M_2(x) - \log\log x \to B$;
* `NumberField.dedekindZeta_residue ℚ = 1` and the Euler–Mascheroni identity
  $B + \sum_{p = 0}^\infty d_p = \gamma$.

## Main declarations

- `EulerProduct.summable_prime_one_div_sq`, `EulerProduct.summable_prime_gt_one_div_sq`,
  `EulerProduct.tsum_prime_gt_one_div_sq_le`
- `EulerProduct.abs_sum_primesLE_log_div_sub_log_le`
- `EulerProduct.mertensSecondSum`, `EulerProduct.primeLogDefect`,
  `EulerProduct.meisselMertensConstant`,
  `EulerProduct.meisselMertensConstant_eq_tauCeti_mertensConstant_rat`
- `EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le`,
  `EulerProduct.tendsto_mertensSecondSum_sub_log_log`
- `EulerProduct.dedekindZeta_residue_rat`,
  `EulerProduct.meisselMertensConstant_eq_eulerMascheroni_add_tsum`,
  `EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction NumberField Topology

namespace EulerProduct

/-! ### Prime Reciprocal-Square Summability and Explicit Tail Bound -/

section PrimeReciprocalSquareTail

/-- The prime-supported reciprocal-square family `p ↦ 1 / p^2` is summable on `ℕ`. -/
theorem summable_prime_one_div_sq :
    Summable (fun p : ℕ ↦ if p.Prime then 1 / (p : ℝ) ^ 2 else 0) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- For every real cutoff `x`, the reciprocal-square series over primes `p > x` is summable. -/
theorem summable_prime_gt_one_div_sq (x : ℝ) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
  summable_prime_one_div_sq.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by
    split_ifs with h₁ h₂ <;> [exact le_rfl; exact absurd h₁.1 h₂; positivity; exact le_rfl]

private lemma hasDerivAt_inv_sq_mul_log {t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (u ^ 2 * Real.log u)⁻¹)
      (-(2 * Real.log t + 1) / (t ^ 3 * Real.log t ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hmul : HasDerivAt (fun u : ℝ ↦ u ^ 2 * Real.log u)
      (2 * t * Real.log t + t ^ 2 * t⁻¹) t := hpow.mul (Real.hasDerivAt_log ht0.ne')
  refine (hmul.inv (mul_pos (sq_pos_of_pos ht0) hlog).ne').congr_deriv ?_
  have : t ≠ 0 := ht0.ne'; have : Real.log t ≠ 0 := hlog.ne'; field_simp

private lemma sum_prime_gt_le_sum_Ioc {x : ℝ} (hx0 : 0 ≤ x) (s : Finset ℕ) (N : ℕ)
    (hN_floor : ⌊x⌋₊ + 1 ≤ N) (hN_sup : s.sup id + 1 ≤ N) :
    (∑ p ∈ s, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤
      ∑ k ∈ Ioc ⌊x⌋₊ N, if k.Prime then 1 / (k : ℝ) ^ 2 else 0 := by
  have hsplit : Icc 0 N = Icc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ N := by
    ext m; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 ⌊x⌋₊) (Ioc ⌊x⌋₊ N) := disjoint_left.mpr fun m hm₁ hm₂ ↦ by
    rw [mem_Icc] at hm₁; rw [mem_Ioc] at hm₂; omega
  have hzero : (∑ p ∈ Icc 0 ⌊x⌋₊,
      if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) = 0 :=
    sum_eq_zero fun p hp ↦ ite_eq_right fun ⟨_, hxp⟩ ↦ by
      linarith [(Nat.cast_le.mpr (mem_Icc.mp hp).2).trans (Nat.floor_le hx0)]
  calc (∑ p ∈ s, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)
      ≤ ∑ p ∈ Icc 0 N, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
        refine sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ mem_Icc.mpr ⟨Nat.zero_le p, ?_⟩) (fun _ _ _ ↦ by split_ifs <;> positivity)
        have hle : p ≤ s.sup id := le_sup (f := id) hp
        omega
    _ = ∑ p ∈ Ioc ⌊x⌋₊ N, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
        rw [hsplit, sum_union hdisj, hzero, zero_add]
    _ ≤ ∑ k ∈ Ioc ⌊x⌋₊ N, if k.Prime then 1 / (k : ℝ) ^ 2 else 0 := by
        refine sum_le_sum fun k _ ↦ ?_
        split_ifs with h₁ h₂ <;> [exact le_rfl; exact absurd h₁.1 h₂; positivity; exact le_rfl]

/-- For every real number `x > exp 1`, the sum of `1 / p^2` over primes `p > x` is at most
`4 * log 4 / (x * log x)`. -/
theorem tsum_prime_gt_one_div_sq_le {x : ℝ} (hx : Real.exp 1 < x) :
    (∑' p : ℕ, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤
      4 * Real.log 4 / (x * Real.log x) := by
  have hx2 : 2 < x :=
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
  have hlogx0 : 0 < Real.log x := zero_lt_one.trans hlogx1
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine (summable_prime_gt_one_div_sq x).tsum_le_of_sum_le fun s ↦ ?_
  let N : ℕ := max (⌊x⌋₊ + 1) (s.sup id + 1)
  have hN_floor : ⌊x⌋₊ + 1 ≤ N := le_max_left _ _
  have hxN : x ≤ (N : ℝ) :=
    ((Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN_floor)).le
  have hN0 : 0 < (N : ℝ) := hx0.trans_le hxN
  have hlogN : Real.log x ≤ Real.log (N : ℝ) := Real.log_le_log hx0 hxN
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 * Real.log t)⁻¹
  have hc_sum (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc x (N : ℝ),
      HasDerivAt f (-(2 * Real.log t + 1) / (t ^ 3 * Real.log t ^ 2)) t :=
    fun t ht ↦ hasDerivAt_inv_sq_mul_log (hx1.trans_le ht.1)
  have hlog_cont : ContinuousOn Real.log (Set.Icc x (N : ℝ)) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc x (N : ℝ)) ↦ (hx0.trans_le ht.1).ne'
  have hdf_cont : ContinuousOn
      (fun t : ℝ ↦ -(2 * Real.log t + 1) / (t ^ 3 * Real.log t ^ 2)) (Set.Icc x (N : ℝ)) :=
    ContinuousOn.div (((continuousOn_const.mul hlog_cont).add continuousOn_const).neg)
      ((continuousOn_id.pow 3).mul (hlog_cont.pow 2)) fun t ht ↦
        (mul_pos (pow_pos (hx0.trans_le ht.1) 3)
          (sq_pos_of_pos (Real.log_pos (hx1.trans_le ht.1)))).ne'
  have hf_int : IntegrableOn (deriv f) (Set.Icc x (N : ℝ)) :=
    hdf_cont.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c hx0.le hxN
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  rw [Nat.floor_natCast] at habel
  have hlhs : (∑ k ∈ Ioc ⌊x⌋₊ N, if k.Prime then 1 / (k : ℝ) ^ 2 else 0) =
      ∑ k ∈ Ioc ⌊x⌋₊ N, f k * c k :=
    sum_congr rfl fun k _ ↦ by
      simp only [c, f]; split_ifs with hk
      · have : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
        field_simp
      · ring
  have hfx_nonneg : 0 ≤ f x * ∑ k ∈ Icc 0 ⌊x⌋₊, c k := by
    rw [hc_sum]; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Chebyshev.theta_nonneg x)
  have hfN_le : f N * (∑ k ∈ Icc 0 N, c k) ≤ Real.log 4 / (x * Real.log x) := by
    have hθN : ∑ k ∈ Icc 0 N, c k = Chebyshev.theta (N : ℝ) := by simpa using hc_sum (N : ℝ)
    rw [hθN]
    calc f N * Chebyshev.theta (N : ℝ)
        ≤ ((N : ℝ) ^ 2 * Real.log N)⁻¹ * (Real.log 4 * N) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N))
            (inv_nonneg.mpr (by positivity))
      _ = Real.log 4 / (N * Real.log N) := by have : (N : ℝ) ≠ 0 := hN0.ne'; field_simp
      _ ≤ Real.log 4 / (x * Real.log x) := by gcongr
  let C : ℝ := 3 * Real.log 4 / Real.log x
  have hint_lhs : IntegrableOn (fun t ↦ -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k))
      (Set.Ioc x (N : ℝ)) :=
    ((integrableOn_mul_sum_Icc c hx0.le hf_int).mono_set Set.Ioc_subset_Icc_self).neg
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ C * (t ^ 2)⁻¹) (Set.Ioc x (N : ℝ)) :=
    ((continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
      fun t (ht : t ∈ Set.Icc x (N : ℝ)) ↦
        (sq_pos_of_pos (hx0.trans_le ht.1)).ne')).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hpoint : ∀ t ∈ Set.Ioc x (N : ℝ),
      -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) ≤ C * (t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := hx0.trans ht.1
    have hlogt : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.1.le
    have hlogt0 : 0 < Real.log t := hlogx0.trans_le hlogt
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
    calc -(-(2 * Real.log t + 1) / (t ^ 3 * Real.log t ^ 2) * Chebyshev.theta t)
        = (2 * Real.log t + 1) / (t ^ 3 * Real.log t ^ 2) * Chebyshev.theta t := by ring
      _ ≤ (3 * Real.log t) / (t ^ 3 * Real.log t ^ 2) * (Real.log 4 * t) := by
          refine mul_le_mul ?_ (Chebyshev.theta_le_log4_mul_x ht0.le)
            (Chebyshev.theta_nonneg t) (by positivity)
          gcongr; linarith
      _ = (3 * Real.log 4 / Real.log t) * (t ^ 2)⁻¹ := by
          have : t ≠ 0 := ht0.ne'; have : Real.log t ≠ 0 := hlogt0.ne'; field_simp
      _ ≤ C * (t ^ 2)⁻¹ := by simp only [C]; gcongr
  have hint_bound : ∫ t in Set.Ioc x (N : ℝ), -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) ≤
      3 * Real.log 4 / (x * Real.log x) := by
    calc ∫ t in Set.Ioc x (N : ℝ), -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        ≤ ∫ t in Set.Ioc x (N : ℝ), C * (t ^ 2)⁻¹ :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpoint
      _ = ∫ t in x..(N : ℝ), C * (t ^ 2)⁻¹ := (intervalIntegral.integral_of_le hxN).symm
      _ = (-C * (N : ℝ)⁻¹) - (-C * x⁻¹) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -C * u⁻¹)
            (fun t ht ↦ ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxN).mpr hint_rhs)
          rw [Set.uIcc_of_le hxN] at ht
          simpa [neg_mul] using (hasDerivAt_inv (hx0.trans_le ht.1).ne').const_mul (-C)
      _ ≤ C * x⁻¹ := by linarith [show 0 ≤ C * (N : ℝ)⁻¹ by positivity]
      _ = 3 * Real.log 4 / (x * Real.log x) := by simp only [C]; field_simp
  calc (∑ p ∈ s, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)
      ≤ ∑ k ∈ Ioc ⌊x⌋₊ N, if k.Prime then 1 / (k : ℝ) ^ 2 else 0 :=
        sum_prime_gt_le_sum_Ioc hx0.le s N hN_floor (le_max_right _ _)
    _ = f N * (∑ k ∈ Icc 0 N, c k) - f x * (∑ k ∈ Icc 0 ⌊x⌋₊, c k) +
          ∫ t in Set.Ioc x (N : ℝ), -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) := by
        rw [hlhs, habel, integral_neg]; ring
    _ ≤ Real.log 4 / (x * Real.log x) + 3 * Real.log 4 / (x * Real.log x) := by linarith
    _ = 4 * Real.log 4 / (x * Real.log x) := by ring

/-- Concrete non-vacuity witness: the reciprocal-square series over primes `p > 3` (`3 > exp 1`)
is strictly positive. -/
theorem tsum_prime_gt_three_one_div_sq_pos :
    0 < ∑' p : ℕ, if p.Prime ∧ (3 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
  have hle := (summable_prime_gt_one_div_sq 3).sum_le_tsum ({5} : Finset ℕ)
    (fun _ _ ↦ by split_ifs <;> positivity)
  rw [sum_singleton, ite_eq_left ⟨by decide, by norm_num⟩] at hle
  linarith [show (0 : ℝ) < 1 / (5 : ℝ) ^ 2 by norm_num]

end PrimeReciprocalSquareTail

/-! ### Quantitative Mertens First Estimate over `ℚ` -/

section MertensFirstEstimate

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast; linarith [log_two_lt_one]

private lemma log_le_sqrt_of_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ √y := by
  have hsq : 0 < √y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (√y / 2) ≤ √y / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hsq)
  rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hy.le] at h1
  linarith [log_two_lt_one]

private lemma inv_mul_sqrt_le_two_div_sqrt_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * √(m : ℝ)) ≤ 2 / √((m : ℝ) - 1) - 2 / √(m : ℝ) := by
  have hy2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set y : ℝ := (m : ℝ)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hsq0 : 0 < √y := Real.sqrt_pos.mpr hy0; have hsq1 : 0 < √(y - 1) := Real.sqrt_pos.mpr hy1
  have hkey : (2 * y + 1) * √(y - 1) ≤ 2 * y * √y := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hy1.le, Real.sq_sqrt hy0.le]; nlinarith
  have hrw : (2 / √(y - 1) - 2 / √y) - 1 / (y * √y) =
      (2 * y * √y - (2 * y + 1) * √(y - 1)) / (y * √y * √(y - 1)) := by field_simp; ring
  linarith [show 0 ≤ (2 / √(y - 1) - 2 / √y) - 1 / (y * √y) from
    hrw ▸ div_nonneg (by linarith) (by positivity)]

private lemma sum_Ioc_one_inv_pow_le {y : ℝ} (hy : 1 < y) :
    ∀ M : ℕ, 1 ≤ M →
      (∑ k ∈ Ioc 1 M, (1 / y ^ k)) ≤ 1 / (y * (y - 1)) - 1 / (y ^ M * (y - 1)) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hy1 : 0 < y - 1 := sub_pos.mpr hy
  refine Nat.le_induction (by simp [pow_one]) fun M hM ih ↦ ?_
  rw [sum_Ioc_succ_top hM]
  calc (∑ k ∈ Ioc 1 M, 1 / y ^ k) + 1 / y ^ (M + 1)
      ≤ (1 / (y * (y - 1)) - 1 / (y ^ M * (y - 1))) + 1 / y ^ (M + 1) := by linarith
    _ = 1 / (y * (y - 1)) - 1 / (y ^ (M + 1) * (y - 1)) := by
        have : y ≠ 0 := hy0.ne'; have : y - 1 ≠ 0 := hy1.ne'
        rw [pow_succ]; field_simp; ring

private lemma sum_Ioc_two_log_div_mul_sub_one_le :
    ∀ M : ℕ, 2 ≤ M →
      (∑ n ∈ Ioc 2 M, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
        2 - 2 / √((M : ℝ) - 1) := by
  refine Nat.le_induction (by norm_num) fun M hM ih ↦ ?_
  rw [sum_Ioc_succ_top hM]
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1_pos : 0 < (M : ℝ) + 1 := by linarith
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hcast : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
  rw [hcast]
  have hstep : Real.log ((M + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) * (M : ℝ)) ≤
      2 / √((M : ℝ) - 1) - 2 / √(M : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc Real.log ((M : ℝ) + 1) / (((M : ℝ) + 1) * (M : ℝ))
        ≤ √((M : ℝ) + 1) / (((M : ℝ) + 1) * (M : ℝ)) := by
          gcongr; exact log_le_sqrt_of_pos hM1_pos
      _ = 1 / ((M : ℝ) * √((M : ℝ) + 1)) := by
          have hsq : √((M : ℝ) + 1) ^ 2 = (M : ℝ) + 1 := Real.sq_sqrt hM1_pos.le
          have hne : √((M : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hM1_pos).ne'
          field_simp; nlinarith
      _ ≤ 1 / ((M : ℝ) * √(M : ℝ)) := by gcongr; linarith
      _ ≤ 2 / √((M : ℝ) - 1) - 2 / √(M : ℝ) := inv_mul_sqrt_le_two_div_sqrt_sub hM
  linarith [ih, hstep]

private lemma sum_primesLE_higher_powers_le {N : ℕ} (hN : 2 ≤ N) :
    (∑ p ∈ Nat.primesLE N, ∑ k ∈ Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k) ≤ 5 / 2 := by
  let g : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
  have hg_nonneg (n : ℕ) : 0 ≤ g n := by
    rcases n with _ | _ | m
    · simp [g]
    · simp [g]
    · simp only [g]
      have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hgeom : (∑ p ∈ Nat.primesLE N, ∑ k ∈ Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k) ≤
      ∑ p ∈ Nat.primesLE N, g p := by
    refine sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hlog_pos : 1 ≤ p.log N := Nat.log_pos hp_prime.one_lt (Nat.le_of_mem_primesLE hp)
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1.le
    calc (∑ k ∈ Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k)
        = Real.log (p : ℝ) * ∑ k ∈ Ioc 1 (p.log N), (1 / (p : ℝ) ^ k) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_one_div _ _).symm
      _ ≤ Real.log (p : ℝ) *
            (1 / ((p : ℝ) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_one_inv_pow_le hp1 (p.log N) hlog_pos) hlogp
      _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogp
          have : 0 ≤ 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1)) :=
            div_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr hp1.le))
          linarith
      _ = g p := mul_one_div _ _
  have hsub : Nat.primesLE N ⊆ insert 2 (Ioc 2 N) := fun p hp ↦ by
    have := Nat.two_le_of_mem_primesLE hp; have := Nat.le_of_mem_primesLE hp
    rw [mem_insert, mem_Ioc]; omega
  have hg2 : g 2 ≤ 1 / 2 := by simp only [g]; push_cast; linarith [log_two_lt_one]
  have htail : ∑ n ∈ Ioc 2 N, g n ≤ 2 := by
    have := sum_Ioc_two_log_div_mul_sub_one_le N hN
    linarith [show (0 : ℝ) ≤ 2 / √((N : ℝ) - 1) by positivity]
  calc (∑ p ∈ Nat.primesLE N, ∑ k ∈ Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k)
      ≤ ∑ p ∈ Nat.primesLE N, g p := hgeom
    _ ≤ ∑ n ∈ insert 2 (Ioc 2 N), g n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ hg_nonneg n)
    _ = g 2 + ∑ n ∈ Ioc 2 N, g n := sum_insert (by simp)
    _ ≤ 5 / 2 := by linarith

/-- **Quantitative Mertens first estimate over `ℚ`**: for every real number `x ≥ 2`, the sum
`∑_{p ≤ ⌊x⌋₊} log p / p` over primes up to `⌊x⌋₊` differs from `log x` by at most `7`. -/
theorem abs_sum_primesLE_log_div_sub_log_le {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 7 := by
  let N : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : 0 < (N : ℝ) := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0; have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hcheb : (∑ n ∈ Ioc 0 N, Real.log (n : ℝ)) =
      ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
    have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N
    rwa [ArithmeticFunction.vonMangoldt_mul_zeta] at h
  have hlower_N : (∑ n ∈ Ioc 0 N, Real.log (n : ℝ)) ≤
      (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) := by
    rw [hcheb, mul_sum]
    refine sum_le_sum fun d hd ↦ ?_
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
    calc Λ d * ((N / d : ℕ) : ℝ)
        ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hupper_N : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) ≤
      (∑ n ∈ Ioc 0 N, Real.log (n : ℝ)) + Chebyshev.psi (N : ℝ) := by
    have hpsi : Chebyshev.psi (N : ℝ) = ∑ d ∈ Ioc 0 N, Λ d := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [hcheb, hpsi, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun d hd ↦ ?_
    have hd_nat : 0 < d := (mem_Ioc.mp hd).1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_nat
    have hdiv : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hd0]
      have hle : (N : ℝ) ≤ (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast (Nat.lt_mul_div_succ N hd_nat).le
      linarith
    calc (N : ℝ) * (Λ d / (d : ℝ))
        = Λ d * ((N : ℝ) / (d : ℝ)) := by ring
      _ ≤ Λ d * (((N / d : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ d * ((N / d : ℕ) : ℝ) + Λ d := by ring
  have hvon_lo : Real.log (N : ℝ) - 1 ≤ ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hN0]; nlinarith [Real.le_sum_log_nat N, hlower_N]
  have hvon_hi : (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) ≤ Real.log (N : ℝ) + Real.log 4 + 4 := by
    have hsum_up : (∑ n ∈ Ioc 0 N, Real.log (n : ℝ)) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      simpa using Real.sum_log_le' hN1
    rw [← mul_le_mul_iff_right₀ hN0]
    nlinarith [hsum_up, Chebyshev.psi_le_const_mul_self hN0.le, hupper_N]
  have hlogNx_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN0 hNx
  have hlogx_sub : Real.log x - Real.log (N : ℝ) ≤ 1 / 2 := by
    calc Real.log x - Real.log (N : ℝ)
        = Real.log (x / (N : ℝ)) := (Real.log_div (by linarith) hN0.ne').symm
      _ ≤ x / (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN0)
      _ ≤ 1 / (N : ℝ) := by rw [div_sub_one hN0.ne', div_le_div_iff_of_pos_right hN0]; linarith
      _ ≤ 1 / 2 := by gcongr; exact_mod_cast hN2
  let H : ℝ := ∑ p ∈ Nat.primesLE N, ∑ k ∈ Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k
  have hH_nonneg : 0 ≤ H :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hH_le : H ≤ 5 / 2 := sum_primesLE_higher_powers_le hN2
  have hsplit_von : (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) =
      (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) + H := by
    have hIcc : Ioc 0 N = Icc 1 N := by ext m; simp only [mem_Ioc, mem_Icc]; omega
    rw [hIcc, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log (f := fun d ↦ Λ d / (d : ℝ))
      (fun d hd ↦ by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd, zero_div]) N]
    simp only [H, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hlog_pos : 1 ≤ p.log N := Nat.log_pos hp_prime.one_lt (Nat.le_of_mem_primesLE hp)
    have hcongr : (∑ k ∈ Icc 1 (p.log N), Λ (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
        ∑ k ∈ Icc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k :=
      sum_congr rfl fun k hk ↦ by
        have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime, Nat.cast_pow]
    rw [hcongr, ← add_sum_Ioc_eq_sum_Icc hlog_pos, pow_one]
  rw [abs_le]
  constructor <;> linarith [hvon_lo, hvon_hi, hlogNx_le, hlogx_sub, log_four_lt_two,
    hH_nonneg, hH_le, hsplit_von]

end MertensFirstEstimate

/-! ### Meissel–Mertens Sum, Prime Logarithmic Defect, and Meissel–Mertens Constant -/

section MeisselMertensDefs

/-- The prime reciprocal summatory function `M₂(x) = ∑_{p ≤ ⌊x⌋₊} 1 / p`. -/
noncomputable def mertensSecondSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ))

/-- Function-level defining equation for `EulerProduct.mertensSecondSum`. -/
lemma mertensSecondSum_def :
    mertensSecondSum = fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) := rfl

/-- Evaluation of `EulerProduct.mertensSecondSum` as a finite sum over `Nat.primesLE ⌊x⌋₊`. -/
@[simp, grind =] lemma mertensSecondSum_eq (x : ℝ) :
    mertensSecondSum x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) := rfl

/-- Below `2`, there are no primes at most `⌊x⌋₊`, so `mertensSecondSum x = 0`. -/
theorem mertensSecondSum_of_lt_two {x : ℝ} (hx : x < 2) : mertensSecondSum x = 0 := by
  rw [mertensSecondSum_eq]
  refine sum_eq_zero fun p hp ↦ ?_
  have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
  have hp_le : p ≤ ⌊x⌋₊ := Nat.le_of_mem_primesLE hp
  by_cases hx0 : 0 ≤ x
  · have hlt : ⌊x⌋₊ < 2 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx); omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)] at hp_le; omega

/-- The prime reciprocal summatory function `mertensSecondSum` is nonnegative everywhere. -/
theorem mertensSecondSum_nonneg (x : ℝ) : 0 ≤ mertensSecondSum x := by
  rw [mertensSecondSum_eq]; exact sum_nonneg fun _ _ ↦ by positivity

/-- The prime reciprocal summatory function `mertensSecondSum` is monotone on `ℝ`. -/
theorem mertensSecondSum_mono : Monotone mertensSecondSum := fun _ _ hxy ↦ by
  rw [mertensSecondSum_eq, mertensSecondSum_eq]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩

/-- At `x = 2`, the prime reciprocal summatory function evaluates to `1 / 2`. -/
theorem mertensSecondSum_two : mertensSecondSum 2 = 1 / 2 := by
  rw [mertensSecondSum_eq]
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hset : Nat.primesLE 2 = {2} := by
    ext p; simp only [Nat.mem_primesLE, mem_singleton]
    exact ⟨fun ⟨_, hp⟩ ↦ by have := hp.two_le; omega, by rintro rfl; exact ⟨le_rfl, Nat.prime_two⟩⟩
  rw [hfloor, hset, sum_singleton]; norm_num

/-- The classical prime logarithmic defect `d_p = -log(1 - 1 / p) - 1 / p` for prime `p`,
extended by `0` on non-primes. -/
noncomputable def primeLogDefect (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

/-- Defining equation for `EulerProduct.primeLogDefect`. -/
lemma primeLogDefect_def (p : ℕ) :
    primeLogDefect p = if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0 := rfl

/-- Evaluation of `EulerProduct.primeLogDefect` at a prime natural number. -/
@[simp, grind =]
lemma primeLogDefect_apply_of_prime {p : ℕ} (hp : p.Prime) :
    primeLogDefect p = -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) := ite_eq_left hp

/-- Evaluation of `EulerProduct.primeLogDefect` at a non-prime natural number. -/
@[simp, grind =]
lemma primeLogDefect_apply_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    primeLogDefect p = 0 := ite_eq_right hp

/-- `EulerProduct.primeLogDefect` vanishes at `0`. -/
@[simp, grind =] lemma primeLogDefect_zero : primeLogDefect 0 = 0 :=
  primeLogDefect_apply_of_not_prime Nat.not_prime_zero

/-- `EulerProduct.primeLogDefect` vanishes at `1`. -/
@[simp, grind =] lemma primeLogDefect_one : primeLogDefect 1 = 0 :=
  primeLogDefect_apply_of_not_prime Nat.not_prime_one

/-- Every prime logarithmic defect `primeLogDefect p` is nonnegative. -/
theorem primeLogDefect_nonneg (p : ℕ) : 0 ≤ primeLogDefect p := by
  by_cases hp : p.Prime
  · rw [primeLogDefect_apply_of_prime hp]
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact Real.neg_log_one_sub_sub_nonneg ((div_lt_one (zero_lt_one.trans hp1)).mpr hp1)
  · rw [primeLogDefect_apply_of_not_prime hp]

/-- Strict positivity witness: `primeLogDefect 2 = log 2 - 1 / 2 > 0`. -/
theorem primeLogDefect_two_pos : 0 < primeLogDefect 2 := by
  rw [primeLogDefect_apply_of_prime Nat.prime_two]; push_cast
  have h1 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  have hexp : (2 : ℝ)⁻¹ < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hlog : -Real.log 2 < -1 / 2 := by
    rw [← Real.log_inv]; exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  rw [h1, Real.log_inv]; linarith

/-- The series of classical prime logarithmic defects `∑ p, primeLogDefect p` is summable. -/
theorem summable_primeLogDefect : Summable primeLogDefect := by
  refine summable_prime_one_div_sq.of_nonneg_of_le primeLogDefect_nonneg fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [primeLogDefect_apply_of_prime hp, ite_eq_left hp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hx_half : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
    calc -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)
        ≤ (1 / (p : ℝ)) ^ 2 / (2 * (1 - 1 / (p : ℝ))) :=
          Real.neg_log_one_sub_sub_le (by positivity) (by linarith)
      _ ≤ (1 / (p : ℝ)) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
      _ = 1 / (p : ℝ) ^ 2 := one_div_pow _ 2
  · rw [primeLogDefect_apply_of_not_prime hp, ite_eq_right hp]

/-- The **Meissel–Mertens constant** `B = lim_{x → ∞} (M₂(x) - log (log x))`. -/
noncomputable def meisselMertensConstant : ℝ :=
  limUnder atTop (fun x : ℝ ↦ mertensSecondSum x - Real.log (Real.log x))

/-- Defining equation for `EulerProduct.meisselMertensConstant`. -/
lemma meisselMertensConstant_def :
    meisselMertensConstant =
      limUnder atTop (fun x : ℝ ↦ mertensSecondSum x - Real.log (Real.log x)) := rfl

private lemma image_natGenerator_primesLE_rat (x : ℝ) :
    (TauCeti.primesLE ℚ x).image Rat.HeightOneSpectrum.natGenerator = Nat.primesLE ⌊x⌋₊ := by
  ext p
  simp only [mem_image, TauCeti.mem_normLE, Nat.mem_primesLE]
  refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  · subst hgen
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hx0 : 0 ≤ x := by
      by_contra! hneg; rw [Nat.floor_of_nonpos hneg.le] at hp_le; omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx0),
      Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩

private lemma mertensSecondSum_eq_primeSummatory_rat (x : ℝ) :
    mertensSecondSum x =
      TauCeti.primeSummatory ℚ (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) x := by
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
    fun v w h ↦ IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  rw [mertensSecondSum_eq, ← image_natGenerator_primesLE_rat x,
    sum_image (fun v _ w _ h ↦ hinj h), TauCeti.primeSummatory_apply]
  exact sum_congr rfl fun v _ ↦ by rw [Rat.HeightOneSpectrum.absNorm_asIdeal, one_div]

/-- The classical Meissel–Mertens constant coincides with the rational specialization
`TauCeti.LFunctions.mertensConstant ℚ` of the number-field Mertens constant. -/
theorem meisselMertensConstant_eq_tauCeti_mertensConstant_rat :
    meisselMertensConstant = TauCeti.LFunctions.mertensConstant ℚ := by
  have hlim := (TauCeti.LFunctions.tendsto_primeSummatory_inv_absNorm_sub_log_log ℚ).congr
    fun x ↦ by rw [← mertensSecondSum_eq_primeSummatory_rat]
  rw [meisselMertensConstant_def, hlim.limUnder_eq]

end MeisselMertensDefs

/-! ### Refined Mertens Second Theorem over `ℚ` -/

section MertensSecondRefined

private lemma mertensSecondSum_eq_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    mertensSecondSum x =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) / Real.log x +
        (Real.log (Real.log x) - Real.log (Real.log 2)) +
        ∫ t in Set.Ioc 2 x,
          ((∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log t) *
            (t⁻¹ / Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  let S : ℝ → ℝ := fun t ↦ ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ)
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hc_sum (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = S t := by
    simp only [c, S, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc 2 x, HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := fun t ht ↦
    Real.hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
  have hIcc_Ioi : Set.Icc 2 x ⊆ Set.Ioi 1 := fun t ht ↦ one_lt_two.trans_le ht.1
  have hcont2 : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc 2 x) :=
    (TauCeti.Real.continuousOn_inv_div_log_pow 2).mono hIcc_Ioi
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) :=
    hcont2.integrableOn_Icc.neg.congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]; ring) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c (ite_eq_right Nat.not_prime_zero)
    (ite_eq_right Nat.not_prime_one) x (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Icc 0 ⌊x⌋₊, f k * c k = mertensSecondSum x := by
    rw [mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]; split_ifs with hk
    · have : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
    · ring
  have hint_eq : ∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc 2 x,
        (t⁻¹ / Real.log t + (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (one_lt_two.trans ht.1)).ne'
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]; field_simp; ring
  have hint₁ : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Ioc 2 x) := by
    simpa only [pow_one] using
      ((TauCeti.Real.continuousOn_inv_div_log_pow 1).mono hIcc_Ioi).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have hint₂ : IntegrableOn (fun t ↦ (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2))
      (Set.Ioc 2 x) := by
    have hS_int : IntegrableOn (fun t ↦ (t⁻¹ / Real.log t ^ 2) * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        (Set.Icc 2 x) :=
      integrableOn_mul_sum_Icc c zero_le_two hcont2.integrableOn_Icc
    have hlog_int : IntegrableOn (fun t ↦ (t⁻¹ / Real.log t ^ 2) * Real.log t) (Set.Icc 2 x) :=
      (hcont2.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc 2 x) ↦
        (by linarith [ht.1] : (0 : ℝ) < t).ne')).integrableOn_Icc
    refine ((hS_int.sub hlog_int).mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.sub_apply, hc_sum]; ring
  rw [hlhs, hc_sum, hint_eq, integral_add hint₁ hint₂, ← intervalIntegral.integral_of_le hx,
    integral_inv_div_log one_lt_two (one_lt_two.trans_le hx)] at habel
  have hfx : f x * S x = S x / Real.log x := inv_mul_eq_div (Real.log x) (S x)
  change mertensSecondSum x = S x / Real.log x + (Real.log (Real.log x) - Real.log (Real.log 2)) +
    ∫ t in Set.Ioc 2 x, (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)
  linarith [habel, hfx]

private lemma exists_mertensSecondSum_bound :
    ∃ B₀ : ℝ, ∀ {x : ℝ}, 2 ≤ x →
      |mertensSecondSum x - Real.log (Real.log x) - B₀| ≤ 15 / Real.log x := by
  let S : ℝ → ℝ := fun t ↦ ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ)
  let R : ℝ → ℝ := fun t ↦ (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)
  have hS_mono : Monotone S := fun a b hab ↦ by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
      (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hab), hp.2⟩
  have hR_le (t : ℝ) (ht : 2 ≤ t) : ‖R t‖ ≤ 7 * (t⁻¹ / Real.log t ^ 2) := by
    have hpos : 0 ≤ t⁻¹ / Real.log t ^ 2 :=
      div_nonneg (inv_nonneg.mpr (zero_le_two.trans ht)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (abs_sum_primesLE_log_div_sub_log_le ht) hpos
  have hR_meas : AEStronglyMeasurable R :=
    ((hS_mono.measurable.sub Real.measurable_log).mul
      (measurable_inv.div (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  have hR_int {a : ℝ} (ha : 2 ≤ a) : IntegrableOn R (Set.Ioi a) :=
    ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le ha)).const_mul 7).mono'
      hR_meas.restrict ((ae_restrict_mem measurableSet_Ioi).mono
        fun t (ht : a < t) ↦ hR_le t (ha.trans ht.le))
  refine ⟨1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t, fun {x} hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hsplit : ∫ t in Set.Ioc 2 x, R t =
      (∫ t in Set.Ioi 2, R t) - ∫ t in Set.Ioi x, R t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((hR_int le_rfl).mono_set Set.Ioc_subset_Ioi_self) (hR_int hx)]; ring
  have htail : |∫ t in Set.Ioi x, R t| ≤ 7 / Real.log x := by
    rw [← Real.norm_eq_abs, div_eq_mul_inv,
      ← integral_inv_div_log_sq_Ioi (one_lt_two.trans_le hx), ← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrableOn_inv_div_log_sq_Ioi (one_lt_two.trans_le hx)).const_mul 7)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : x < t) ↦ hR_le t (hx.trans ht.le))
  have hSx : |S x / Real.log x - 1| ≤ 7 / Real.log x := by
    rw [← div_self hlogx.ne', ← sub_div, abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (abs_sum_primesLE_log_div_sub_log_le hx) hlogx.le
  rw [mertensSecondSum_eq_div_log_add_integral hx]
  change |S x / Real.log x + (Real.log (Real.log x) - Real.log (Real.log 2)) +
      (∫ t in Set.Ioc 2 x, R t) - Real.log (Real.log x) -
      (1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t)| ≤ 15 / Real.log x
  rw [hsplit]
  calc |S x / Real.log x + (Real.log (Real.log x) - Real.log (Real.log 2)) +
          ((∫ t in Set.Ioi 2, R t) - ∫ t in Set.Ioi x, R t) - Real.log (Real.log x) -
          (1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t)|
      = |(S x / Real.log x - 1) - ∫ t in Set.Ioi x, R t| := by congr 1; ring
    _ ≤ |S x / Real.log x - 1| + |∫ t in Set.Ioi x, R t| := abs_sub _ _
    _ ≤ 7 / Real.log x + 7 / Real.log x := add_le_add hSx htail
    _ = 14 / Real.log x := by ring
    _ ≤ 15 / Real.log x := div_le_div_of_nonneg_right (by norm_num) hlogx.le

private lemma tendsto_of_abs_sub_le {B : ℝ}
    (hB : ∀ {y : ℝ}, 2 ≤ y → |mertensSecondSum y - Real.log (Real.log y) - B| ≤ 15 / Real.log y) :
    Tendsto (fun y : ℝ ↦ mertensSecondSum y - Real.log (Real.log y)) atTop (𝓝 B) := by
  have hzero : Tendsto (fun y : ℝ ↦ mertensSecondSum y - Real.log (Real.log y) - B)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun y : ℝ ↦ 15 / Real.log y) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    rw [Real.norm_eq_abs]; exact hB hy
  simpa using hzero.add_const B

/-- **Refined Mertens second theorem over `ℚ`**: for every real number `x ≥ 2`,
`|mertensSecondSum x - log (log x) - meisselMertensConstant| ≤ 15 / log x`. -/
theorem abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le {x : ℝ} (hx : 2 ≤ x) :
    |mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant| ≤ 15 / Real.log x := by
  obtain ⟨B₀, hB₀⟩ := exists_mertensSecondSum_bound
  rw [meisselMertensConstant_def, (tendsto_of_abs_sub_le hB₀).limUnder_eq]
  exact hB₀ hx

/-- As `x → ∞`, `mertensSecondSum x - log (log x)` converges to `meisselMertensConstant`. -/
theorem tendsto_mertensSecondSum_sub_log_log :
    Tendsto (fun x : ℝ ↦ mertensSecondSum x - Real.log (Real.log x))
      atTop (𝓝 meisselMertensConstant) :=
  tendsto_of_abs_sub_le abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le

end MertensSecondRefined

/-! ### Euler–Mascheroni Formula for the Meissel–Mertens Constant -/

section EulerMascheroniFormula

/-- The Dedekind zeta function of `ℚ` has residue `1` at `s = 1`. -/
theorem dedekindZeta_residue_rat : NumberField.dedekindZeta_residue ℚ = 1 := by
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [NumberField.dedekindZeta_residue_def,
    NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hfin,
    NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hfin,
    NumberField.Units.regulator_rat_eq_one, Rat.classNumber_eq,
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hfin]; exact odd_one),
    Rat.numberField_discr]
  norm_num

/-- Closed-form expression for the Meissel–Mertens constant over `Nat.Primes` in terms of
the Euler–Mascheroni constant:
`meisselMertensConstant = γ + ∑' p : Nat.Primes, (log (1 - p⁻¹) + p⁻¹)`. -/
theorem meisselMertensConstant_eq_eulerMascheroni_add_tsum :
    meisselMertensConstant = Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - ((p : ℕ) : ℝ)⁻¹) + ((p : ℕ) : ℝ)⁻¹) := by
  rw [meisselMertensConstant_eq_tauCeti_mertensConstant_rat,
    TauCeti.LFunctions.mertensConstant_eq ℚ, dedekindZeta_residue_rat, Real.log_one, add_zero]
  congr 1
  rw [← (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hnorm : (((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]; rfl
  rw [hnorm]

/-- **Euler–Mascheroni identity for the Meissel–Mertens constant**:
`meisselMertensConstant + ∑' p : ℕ, primeLogDefect p = Real.eulerMascheroniConstant`. -/
theorem meisselMertensConstant_add_tsum_primeLogDefect :
    meisselMertensConstant + (∑' p : ℕ, primeLogDefect p) = Real.eulerMascheroniConstant := by
  let g : ℕ → ℝ := fun n ↦ Real.log (1 - (n : ℝ)⁻¹) + (n : ℝ)⁻¹
  have hg_eq : (fun n : ℕ ↦ if n.Prime then g n else 0) = fun n ↦ -primeLogDefect n := by
    funext n
    by_cases hn : n.Prime
    · rw [ite_eq_left hn, primeLogDefect_apply_of_prime hn]
      simp only [g, one_div]; ring
    · simp [hn]
  have htsum : (∑' p : Nat.Primes, (Real.log (1 - ((p : ℕ) : ℝ)⁻¹) + ((p : ℕ) : ℝ)⁻¹)) =
      -(∑' p : ℕ, primeLogDefect p) := by
    calc (∑' p : Nat.Primes, g p)
        = ∑' n : ℕ, if n.Prime then g n else 0 := Nat.Primes.tsum_eq_tsum_ite g
      _ = ∑' n : ℕ, -primeLogDefect n := by rw [hg_eq]
      _ = -(∑' n : ℕ, primeLogDefect n) := tsum_neg
  rw [meisselMertensConstant_eq_eulerMascheroni_add_tsum, htsum]
  ring

end EulerMascheroniFormula

end EulerProduct
