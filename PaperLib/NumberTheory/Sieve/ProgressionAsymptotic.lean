module

public import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion

/-!
# Unconditional Siegel–Walfisz Theorem for Primes in Arithmetic Progressions

Upgrades the unconditional Siegel–Walfisz theorem so that the exponential saving rate $c > 0$ in
$\exp(-c\sqrt{\log x})$ is an **absolute** constant independent of the polylogarithmic modulus
exponent $A > 0$ (or $B > 0$), for twisted Chebyshev sums `Chebyshev.psiTwist`, progression
Chebyshev sums `Chebyshev.psiMod` and `Chebyshev.thetaIntMod`, and the progression prime counting
function `Nat.primeCountingMod` relative to `TauCeti.Real.logIntegral x / q.totient`.

## Main declarations

- `MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound_abs`: uniform exponential
  saving for `Chebyshev.psiTwist` with absolute rate $c > 0$ independent of $A$.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error_abs`: exponential-saving
  Siegel–Walfisz theorem for `Chebyshev.psiMod` with absolute rate $c > 0$ independent of $A$.
- `Chebyshev.exists_siegel_walfisz_thetaIntMod_exp_error`: exponential-saving Siegel–Walfisz
  theorem for `Chebyshev.thetaIntMod` with absolute rate $c > 0$ independent of $B$.
- `Nat.primeCountingMod_eq_thetaIntMod_div_log_add_integral`: exact Abel summation identity
  expressing `Nat.primeCountingMod` in terms of `Chebyshev.thetaIntMod`.
- `Nat.exists_abs_primeCountingMod_sub_logIntegral_le`: unconditional Siegel–Walfisz theorem for
  `Nat.primeCountingMod` relative to `TauCeti.Real.logIntegral x / q.totient` with absolute rate
  $c_3 > 0$.
- `Nat.primeCountingMod_five_one_one`: concrete evaluation witness `Nat.primeCountingMod 5 1 1 = 3`.
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open scoped LSeries.notation

namespace MeasureTheory.PolynomialSiegelWalfisz

private lemma one_le_mul_exp_neg_sqrt {x c : ℝ} (hx : 3 ≤ x) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 : ℝ) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hlog1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
    have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hx_ge : Real.exp (c * Real.sqrt (Real.log x)) ≤ x :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by linarith))
  calc
    (1 : ℝ) = Real.exp (c * Real.sqrt (Real.log x)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; simp
    _ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le

private lemma log_div_r_mul_inv_r_le {C_r M c₀ u K : ℝ}
    (hC_r : 0 < C_r) (hM : 0 < M) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hu4 : 4 ≤ u) (hK : 4 ≤ K)
    (hlogM : Real.log M + 2 ≤ 2 * c₀ * Real.sqrt u) :
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u) ≤
      (C_r * K / c₀ ^ 2) * u ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < c₀ / Real.sqrt u := div_pos hc₀ hsqrt_pos
  have hsq_le : Real.sqrt u ≤ u := by
    have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hlog_bd : Real.log (M / (c₀ / Real.sqrt u)) + 1 ≤ K * u / c₀ := by
    rw [Real.log_div hM.ne' hr_pos.ne']
    have hlogr := neg_log_div_sqrt_le hc₀ hc₀_le hu4
    have hM_le : Real.log M + 2 ≤ 2 * u :=
      hlogM.trans (mul_le_mul (by linarith : 2 * c₀ ≤ 2) hsq_le hsqrt_pos.le zero_le_two)
    have h2u_le : 2 * u ≤ 2 * u / c₀ := le_div_self (by linarith) hc₀ hc₀_le
    have hadd : 2 * u / c₀ + 2 * u / c₀ = 4 * u / c₀ := by ring
    have h4 : (4 : ℝ) * u / c₀ ≤ K * u / c₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith)) hc₀.le
    linarith
  have hsq_mul : u * Real.sqrt u ≤ u ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsq_le (by linarith)
  calc
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u)
      ≤ C_r * (K * u / c₀) / (c₀ / Real.sqrt u) := by gcongr
    _ = (C_r * K / c₀ ^ 2) * (u * Real.sqrt u) := by field_simp
    _ ≤ (C_r * K / c₀ ^ 2) * u ^ 2 := mul_le_mul_of_nonneg_left hsq_mul (by positivity)

private lemma norm_psiTwist_le_mul_log {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Chebyshev.psiTwist_def]
  calc
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one n)
    _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, Real.log x := Finset.sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans
          (Nat.floor_le (by linarith))
        exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hnx)
    _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp
    _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hlog_nn

private lemma log_qT_add_two_le {A c₀ u q T : ℝ}
    (hA : 0 < A) (hc₀ : 0 < c₀) (hu4 : 4 ≤ u) (hq_pos : 0 < q) (hT2 : 2 ≤ T)
    (hT_eq : T = Real.exp (c₀ * Real.sqrt u)) (hq_le : q ≤ (2 * u) ^ A)
    (hu_M : ((4 * A + 10) / c₀) ^ 4 ≤ u) :
    Real.log (q * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
  have hlog1 : Real.log (q * (T + 4)) ≤ A * Real.log (2 * u) + c₀ * Real.sqrt u + Real.log 3 := by
    calc
      Real.log (q * (T + 4)) ≤ Real.log ((2 * u) ^ A * (3 * T)) :=
        Real.log_le_log (by positivity)
          (mul_le_mul hq_le (by linarith) (by positivity) (by positivity))
      _ = Real.log ((2 * u) ^ A) + Real.log (3 * T) :=
          Real.log_mul (by positivity) (by positivity)
      _ = A * Real.log (2 * u) + (Real.log 3 + Real.log T) := by
          rw [Real.log_rpow (by positivity),
            Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)]
      _ = A * Real.log (2 * u) + c₀ * Real.sqrt u + Real.log 3 := by
          rw [hT_eq, Real.log_exp]; ring
  have hlog2u : Real.log (2 * u) ≤ 4 * u ^ (1 / 4 : ℝ) := by
    rw [Real.log_mul two_ne_zero (by linarith)]
    have hexp := Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log u)
    rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)] at hexp
    linarith [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 ≤ 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3
  have hM_le : (4 * A + 10) / c₀ ≤ u ^ (1 / 4 : ℝ) := by
    have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by linarith)
  have hsq_eq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
    rw [← Real.rpow_add (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have h1le : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hkey : A * Real.log (2 * u) + Real.log 3 + 2 ≤ c₀ * Real.sqrt u := by
    calc
      A * Real.log (2 * u) + Real.log 3 + 2
        ≤ (4 * A + 10) * u ^ (1 / 4 : ℝ) := by nlinarith
      _ = c₀ * ((4 * A + 10) / c₀) * u ^ (1 / 4 : ℝ) := by field_simp
      _ ≤ c₀ * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by gcongr
      _ = c₀ * Real.sqrt u := by rw [mul_assoc, hsq_eq]
  linarith

private lemma zeroFree_rect_of_large_u {A c₀ c₁ c₂ u r T : ℝ} {q : ℕ} [NeZero q]
    (hA : 0 < A) (hc₀ : 0 < c₀) (hc₀_1 : c₀ ≤ 1) (hc₀_zf : 12 * c₀ ≤ c₁)
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hu4 : 4 ≤ u)
    (hr_eq : r = c₀ / Real.sqrt u)
    (hq_le : (q : ℝ) ≤ (2 * u) ^ A)
    (hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u)
    (hu_c2 : (6 * c₀ / c₂) ^ 4 ≤ u)
    (hc₁ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - c₁ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
        (¬ χ.IsQuadratic ∨ s.im ≠ 0) → χ.LFunction s ≠ 0)
    (hc₂ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ.IsQuadratic →
      ∀ σ : ℝ, 1 - c₂ * (q : ℝ) ^ (-(1 / (4 * max A 1))) ≤ σ → χ.LFunction (σ : ℂ) ≠ 0)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0 := by
  intro w hw_re hw_im
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  by_cases hcond : ¬ χ.IsQuadratic ∨ w.im ≠ 0
  · refine hc₁ q χ hχ w ?_ hcond
    have hlog_w : Real.log ((q : ℝ) * (|w.im| + 3)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
      have : Real.log ((q : ℝ) * (|w.im| + 3)) ≤ Real.log ((q : ℝ) * (T + 4)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le)
      linarith
    have hlog_w_pos : 0 < Real.log ((q : ℝ) * (|w.im| + 3)) + 2 := by
      linarith [Real.log_nonneg (by nlinarith [abs_nonneg w.im] : 1 ≤ (q : ℝ) * (|w.im| + 3))]
    have hstep : 3 * r ≤ c₁ / (2 * c₀ * Real.sqrt u) := by
      rw [hr_eq, mul_div_assoc', div_le_div_iff₀ hsqrt_pos (by positivity)]
      nlinarith
    have hbd := hstep.trans (div_le_div_of_nonneg_left hc₁_pos.le hlog_w_pos hlog_w)
    linarith
  · push Not at hcond
    obtain ⟨hquad, him0⟩ := hcond
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hw_eq]
    refine hc₂ q χ hχ hquad w.re ?_
    let ε : ℝ := 1 / (4 * max A 1)
    have hAε : A * ε ≤ 1 / 4 := by
      dsimp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith [le_max_left A 1]
    have hq_neg : (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (q : ℝ) ^ (-ε) := by
      calc
        (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(A * ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = ((2 * u) ^ A) ^ (-ε) := by rw [← Real.rpow_mul (by linarith)]; congr 1; ring
        _ ≤ (q : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos hq_pos hq_le (neg_nonpos.mpr (by positivity))
    have h2pow : (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow zero_le_two (by linarith)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.rpow_neg zero_le_two, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one 2))
    have hu4_le : 6 * c₀ / c₂ ≤ u ^ (1 / 4 : ℝ) := by
      have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by linarith)
    have hu_pos4 : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h3c0 : 3 * c₀ * u ^ (-(1 / 4 : ℝ)) ≤ c₂ / 2 := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_div_iff₀ hu_pos4 zero_lt_two]
      have hmul : 6 * c₀ ≤ u ^ (1 / 4 : ℝ) * c₂ := (div_le_iff₀ hc₂_pos).mp hu4_le
      linarith
    have hr_eq' : r = c₀ * u ^ (-(1 / 2 : ℝ)) := by
      rw [hr_eq, Real.sqrt_eq_rpow, Real.rpow_neg (by linarith), div_eq_mul_inv]
    have hu_sq : u ^ (-(1 / 2 : ℝ)) = u ^ (-(1 / 4 : ℝ)) * u ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
    have h3r_le : 3 * r ≤ c₂ * (q : ℝ) ^ (-ε) := by
      calc
        3 * r = (3 * c₀ * u ^ (-(1 / 4 : ℝ))) * u ^ (-(1 / 4 : ℝ)) := by
            rw [hr_eq', hu_sq]; ring
        _ ≤ (c₂ / 2) * u ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h3c0 (by positivity)
        _ = c₂ * ((1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
        _ ≤ c₂ * (q : ℝ) ^ (-ε) :=
            mul_le_mul_of_nonneg_left (h2pow.trans hq_neg) hc₂_pos.le
    linarith

private lemma differentiableOn_neg_logDeriv_LFunction_mul {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y r c T : ℝ} (hy : 0 < y) (hc1 : 1 - r ≤ c)
    (hT0 : 0 ≤ T) (hr_lo : 0 < 1 - r)
    (hzf : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0) (hr0 : 0 ≤ r) :
    DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s))
      (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
  intro z hz
  have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
  have him : -T ≤ z.im ∧ z.im ≤ T := by
    simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2
  have hne0 : χ.LFunction z ≠ 0 :=
    hzf z (by linarith) ((abs_le.mpr him).trans (by linarith))
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hd_ld : DifferentiableAt ℂ (fun w ↦ -logDeriv χ.LFunction w) z := by
    change DifferentiableAt ℂ (fun w ↦ -(deriv χ.LFunction w / χ.LFunction w)) z
    have hd_deriv := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).deriv
    exact (hd_deriv.differentiableAt.div
      (DirichletCharacter.differentiable_LFunction hχ z) hne0).neg
  have hd_pow : DifferentiableAt ℂ (fun w ↦ (y : ℂ) ^ w / w) z :=
    (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).div
      differentiableAt_id hz0
  exact (hd_ld.mul hd_pow).differentiableWithinAt

private lemma psiTwist_exp_bound_of_large_log {A c₀ c₁ c₂ C_p C_r K_abs x : ℝ}
    {q : ℕ} [NeZero q] (hA : 0 < A) (hc₀_pos : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20)
    (hc₀_zf : 12 * c₀ ≤ c₁) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hC_p_pos : 0 < C_p) (hC_r_pos : 0 < C_r)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T →
      (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hrect : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
          ‖logDeriv χ.LFunction z‖ ≤ C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r)
    (hc₁ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - c₁ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
        (¬ χ.IsQuadratic ∨ s.im ≠ 0) → χ.LFunction s ≠ 0)
    (hc₂ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ.IsQuadratic →
      ∀ σ : ℝ, 1 - c₂ * (q : ℝ) ^ (-(1 / (4 * max A 1))) ≤ σ → χ.LFunction (σ : ℂ) ≠ 0)
    (hK_abs_pos : 0 < K_abs) (hK_abs : ∀ z : ℝ, 3 ≤ z →
      (Real.log z) ^ (3 : ℝ) * Real.exp (-(c₀ / 2) * Real.sqrt (Real.log z)) ≤ K_abs)
    (hx : 3 ≤ x) (hq_le : (q : ℝ) ≤ (Real.log x) ^ A) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hsmall : max 8 (max (2 * ((Real.log 2 / c₀) ^ 2 + 1))
      (max (2 * (((4 * A + 10) / c₀) ^ 4 + 1)) (2 * ((6 * c₀ / c₂) ^ 4 + 1)))) < Real.log x) :
    ‖Chebyshev.psiTwist χ x‖ ≤
      (2 * (C_p + 20 * (C_r * (A + 10) / c₀ ^ 2)) * K_abs) * x *
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
  let M_u : ℝ := (4 * A + 10) / c₀
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c₀) ^ 2 + 1))
    (max (2 * (M_u ^ 4 + 1)) (2 * ((6 * c₀ / c₂) ^ 4 + 1))))
  let M_coef : ℝ := C_r * (A + 10) / c₀ ^ 2
  let C_big : ℝ := 2 * (C_p + 20 * M_coef) * K_abs
  have hlogx_gt1 : 1 < Real.log x := by
    have : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  let N : ℕ := ⌊x⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  let y : ℝ := (N : ℝ) + 1 / 2
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_2x : y ≤ 2 * x := by
    have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp only [y]; linarith
  have hx_le_2y : x ≤ 2 * y := by
    have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    dsimp only [y]; linarith
  let u : ℝ := Real.log y
  have hlogx_le_2u : Real.log x ≤ 2 * u := by
    have h1 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) hx_le_2y
    rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
    linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ y)]
  have hu_gt : u₀ < 2 * u := hsmall.trans_le hlogx_le_2u
  have hu4 : 4 ≤ u := by
    have : (8 : ℝ) ≤ u₀ := le_max_left _ _
    linarith
  have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
    have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
  let r : ℝ := c₀ / Real.sqrt u
  let T : ℝ := Real.exp (c₀ * Real.sqrt u)
  let c : ℝ := 1 + 1 / u
  have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hu4
  have hr_pos : 0 < r := by positivity
  have hr20 : r ≤ 1 / 20 := (div_le_self hc₀_pos.le (by linarith)).trans hc₀_20
  have hT2 : 2 ≤ T := by
    have hu_T : (Real.log 2 / c₀) ^ 2 ≤ u := by
      have : 2 * ((Real.log 2 / c₀) ^ 2 + 1) ≤ u₀ :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hsq : Real.log 2 / c₀ ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hc₀_pos.le)]
      exact Real.sqrt_le_sqrt hu_T
    have hlog2 : Real.log 2 ≤ c₀ * Real.sqrt u := by rwa [div_le_iff₀ hc₀_pos, mul_comm] at hsq
    exact (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr hlog2)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A :=
    hq_le.trans (Real.rpow_le_rpow (by linarith) hlogx_le_2u hA.le)
  have hu_M : M_u ^ 4 ≤ u := by
    have : 2 * (M_u ^ 4 + 1) ≤ u₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hu_c2 : (6 * c₀ / c₂) ^ 4 ≤ u := by
    have : 2 * ((6 * c₀ / c₂) ^ 4 + 1) ≤ u₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u :=
    log_qT_add_two_le hA hc₀_pos hu4 hq_pos hT2 rfl hq_le_2u hu_M
  have hzf_rect : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0 :=
    zeroFree_rect_of_large_u hA hc₀_pos (by linarith) hc₀_zf hc₁_pos hc₂_pos hu4 rfl
      hq_le_2u hlog_qT hu_c2 hc₁ hc₂ hχ
  have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
      ‖-logDeriv χ.LFunction z‖ ≤ M_coef * u ^ 2 := by
    intro z hz_lo hz_hi hz_im _
    have hc2 : c ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      dsimp only [c]; linarith
    rw [norm_neg]
    refine (hrect q χ hχ r T hr_pos hr20 (by linarith) hzf_rect z hz_lo (hz_hi.trans hc2)
      hz_im).trans ?_
    exact log_div_r_mul_inv_r_le hC_r_pos (by positivity) hc₀_pos (by linarith) hu4
      (by linarith) hlog_qT
  have hH_diff : DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s))
      (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
    have hc1 : 1 - r ≤ c := by
      have : 0 < 1 / u := div_pos zero_lt_one (by linarith)
      dsimp only [c]; linarith
    exact differentiableOn_neg_logDeriv_LFunction_mul hχ hy_pos hc1 (by linarith) (by linarith)
      hzf_rect hr_pos.le
  have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗Λ) n‖ ≤ vonMangoldt n := fun n ↦ by
    simp only [Pi.mul_apply, norm_mul]
    rw [show ‖(↗Λ : ℕ → ℂ) n‖ = vonMangoldt n by
      simp [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (by
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using χ.norm_le_one 0
      · simpa using χ.norm_le_one n)
  have hmain := perron_rect_shift_error hC_p_pos hperron hN3 (rfl : y = _) (rfl : u = _)
    (rfl : r = _) (rfl : T = _) (rfl : c = _) hc₀_pos hc₀_20 (by positivity) hu4 hT2 hf_bd
    (F := fun s ↦ -logDeriv χ.LFunction s) (R := 0)
    (fun t ↦ by
      have hre : 1 < ((c : ℂ) + t * I).re := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
      have hL : LSeries (χ ·) ((c : ℂ) + t * I) = χ.LFunction ((c : ℂ) + t * I) :=
        (DirichletCharacter.LFunction_eq_LSeries χ hre).symm
      have hd : deriv (LSeries (χ ·)) ((c : ℂ) + t * I) =
          deriv χ.LFunction ((c : ℂ) + t * I) :=
        (DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre).symm
      rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre]
      change -deriv (LSeries (χ ·)) ((c : ℂ) + t * I) / LSeries (χ ·) ((c : ℂ) + t * I) =
        -logDeriv χ.LFunction ((c : ℂ) + t * I)
      rw [hd, hL, logDeriv_apply]; ring)
    hH_diff (fun s _ _ ↦ by simp only [zero_mul, sub_zero]) hF_bd
  have hsum_eq : ∑ n ∈ Icc 1 N, (↗χ * ↗Λ) n = Chebyshev.psiTwist χ x := by
    rw [Chebyshev.psiTwist_def, show Icc 1 N = Ioc 0 N by ext n; simp [mem_Icc, mem_Ioc]; omega]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm]
  rw [hsum_eq, sub_zero] at hmain
  have habs : u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u) ≤ K_abs := by
    simpa [u, Real.rpow_natCast] using hK_abs y hy3
  have hexp_split : Real.exp (-c₀ * Real.sqrt u) =
      Real.exp (-(c₀ / 2) * Real.sqrt u) * Real.exp (-(c₀ / 2) * Real.sqrt u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_x : Real.exp (-(c₀ / 2) * Real.sqrt u) ≤
      Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by nlinarith [hsqrt_rel])
  have hstep1 : ‖Chebyshev.psiTwist χ x‖ ≤
      (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
        Real.exp (-(c₀ / 2) * Real.sqrt u) := by
    rw [hexp_split] at hmain
    exact hmain.trans_eq (by ring)
  calc
    ‖Chebyshev.psiTwist χ x‖
      ≤ (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
          Real.exp (-(c₀ / 2) * Real.sqrt u) := hstep1
    _ ≤ (C_p + 20 * M_coef) * (2 * x) * K_abs *
          Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by gcongr
    _ = C_big * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
        dsimp only [C_big]; ring

/-- Uniform exponential saving for twisted Chebyshev sums `Chebyshev.psiTwist χ x` over all
nonprincipal characters `χ` modulo `q ≤ (log x) ^ A`, with an absolute exponential rate `c > 0`
independent of `A`. -/
theorem exists_psiTwist_exp_bound_abs :
    ∃ c > 0, ∀ (A : ℝ), 0 < A → ∃ C > 0, ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_LFunction_zeroFree_region
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r_pos, hrect⟩ := exists_logDeriv_LFunction_bound_of_zeroFree
  let c₀ : ℝ := min (c₁ / 12) (1 / 20)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_right _ _
  have hc₀_zf : 12 * c₀ ≤ c₁ := by have : c₀ ≤ c₁ / 12 := min_le_left _ _; linarith
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ := rpow_log_mul_exp_neg_sqrt_le (c₀ / 2) 3 (by positivity)
  refine ⟨c₀ / 4, by positivity, fun A hA ↦ ?_⟩
  let ε : ℝ := 1 / (4 * max A 1)
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_siegel_real_zero_gap (ε := ε) (by positivity)
  let M_u : ℝ := (4 * A + 10) / c₀
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c₀) ^ 2 + 1))
    (max (2 * (M_u ^ 4 + 1)) (2 * ((6 * c₀ / c₂) ^ 4 + 1))))
  let C_big : ℝ := 2 * (C_p + 20 * (C_r * (A + 10) / c₀ ^ 2)) * K_abs
  let C_small : ℝ := u₀ * Real.exp (c₀ / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx q _ hq_le χ hχ ↦ ?_⟩
  by_cases hsmall : Real.log x ≤ u₀
  · have hexp_ge : 1 ≤ Real.exp (c₀ / 4 * Real.sqrt u₀) *
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc
      ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := norm_psiTwist_le_mul_log χ (by linarith)
      _ ≤ x * u₀ := mul_le_mul_of_nonneg_left hsmall (by linarith)
      _ ≤ (x * u₀) * (Real.exp (c₀ / 4 * Real.sqrt u₀) *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
  · push Not at hsmall
    exact (psiTwist_exp_bound_of_large_log hA hc₀_pos hc₀_20 hc₀_zf hc₁_pos hc₂_pos hC_p_pos
      hC_r_pos hperron hrect hc₁ hc₂ hK_abs_pos hK_abs hx hq_le hχ hsmall).trans (by
      gcongr; exact le_max_left _ _)

private lemma sum_Icc_vonMangoldt_not_coprime_le (N q : ℕ) [NeZero q] :
    (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) ≤
      2 * Real.log q * Real.log N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Finset.Icc_eq_empty_of_lt]
  have hsub : (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hΛ
    have hp_dvd_q : p ∣ q := by
      by_contra hndvd
      exact hncop ((hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_q, NeZero.ne q⟩,
      Finset.mem_filter.mpr ⟨hnI, dvd_pow_self p hk_pos.ne'⟩⟩
  have heq : (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) =
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0), vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hΛ : vonMangoldt n = 0 <;> simp [hΛ]
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := by
      calc
        2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ q.primeFactors.card : ℕ))
      (Nat.cast_le.mpr hpow)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hbiUnion_le : ∀ (S : Finset ℕ),
      (∑ n ∈ S.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n) ≤
        ∑ p ∈ S, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := (Icc 1 N).filter (fun n ↦ a ∣ n))
        (s₂ := s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n))) (f := vonMangoldt)
      have h2 : 0 ≤ ∑ n ∈ (Icc 1 N).filter (fun n ↦ a ∣ n) ∩
          s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
      linarith
  rw [heq]
  calc
    (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0), vonMangoldt n)
      ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n :=
        hbiUnion_le q.primeFactors
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N :=
        Finset.sum_le_sum fun p hp ↦
          Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
    _ = (q.primeFactors.card : ℝ) * Real.log N := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log q * Real.log N :=
        mul_le_mul_of_nonneg_right hcard_le (Real.log_natCast_nonneg N)

private lemma abs_psiMod_sub_psi_div_le {x B : ℝ} {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (hB : 0 ≤ B)
    (htwist : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖Chebyshev.psiTwist χ x‖ ≤ B) :
    |Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient| ≤
      (q.totient : ℝ)⁻¹ * (2 * Real.log q * Real.log ⌊x⌋₊) + B := by
  classical
  let N : ℕ := ⌊x⌋₊
  have hIoc_eq : Ioc 0 N = Icc 1 N := by ext n; simp [mem_Ioc, mem_Icc]; omega
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have horth := Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha x
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (· ≠ 1)
  have hsplit_chi : (∑ χ : DirichletCharacter ℂ q, star (χ a) * Chebyshev.psiTwist χ x) =
      Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x +
        ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x := by
    have h1mem : (1 : DirichletCharacter ℂ q) ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) :=
      Finset.mem_univ 1
    rw [← Finset.add_sum_erase _ _ h1mem, MulChar.one_apply ha, star_one, one_mul]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext χ; simp [nonprinc]
  have hone_sum : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x =
      (Chebyshev.psi x : ℂ) -
        ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) := by
    rw [Chebyshev.psiTwist_def, Chebyshev.psi, Complex.ofReal_sum, hIoc_eq,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      simp [hcop, MulChar.map_nonunit _ hnu]
  have hdiff_c : ((Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        (-(∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)) +
          ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, horth, hsplit_chi,
      hone_sum]
    ring
  have hnorm_diff : |Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient| ≤
      (q.totient : ℝ)⁻¹ *
        ((∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) +
          ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖) := by
    have hn := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hn
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖-(∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)) +
          ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖
        ≤ ‖∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)‖ +
            ‖∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖ :=
          (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) +
            ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖ := by
          refine add_le_add ?_ ?_
          · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
            rw [norm_mul, norm_star]
            exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)
  have hcard_le : (nonprinc.card : ℝ) ≤ q.totient := by
    have h1 : nonprinc.card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast h1.trans_eq h2
  have hsum_le : (q.totient : ℝ)⁻¹ * ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖ ≤ B := by
    calc
      (q.totient : ℝ)⁻¹ * ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖
        ≤ (q.totient : ℝ)⁻¹ * ((nonprinc.card : ℝ) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum fun χ hχ ↦ htwist χ (Finset.mem_filter.mp hχ).2).trans
            (by simp [nonprinc])
      _ ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hB) (by positivity)
      _ = B := inv_mul_cancel_left₀ htot_pos.ne' B
  have hcop := mul_le_mul_of_nonneg_left (sum_Icc_vonMangoldt_not_coprime_le N q)
    (by positivity : 0 ≤ (q.totient : ℝ)⁻¹)
  rw [mul_add] at hnorm_diff
  linarith

/-- Exponential-saving Siegel–Walfisz theorem for `Chebyshev.psiMod` with an absolute exponential
rate `c > 0` independent of `A`. -/
theorem exists_siegel_walfisz_exp_error_abs :
    ∃ c > 0, ∀ (A : ℝ), 0 < A → ∃ C > 0, ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ZMod q), IsUnit a →
        |Chebyshev.psiMod q a x - x / q.totient| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, hc₁_pos, htwist_abs⟩ := exists_psiTwist_exp_bound_abs
  obtain ⟨C₂, c₂, hC₂_pos, hc₂_pos, hPNT⟩ := exists_pnt_psi_exp_error
  let c : ℝ := min c₁ (min c₂ (1 / 4))
  have hc_pos : 0 < c := lt_min hc₁_pos (lt_min hc₂_pos (by norm_num))
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := rpow_log_mul_exp_neg_sqrt_le c 2 hc_pos
  refine ⟨c, hc_pos, fun A hA ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, htwist⟩ := htwist_abs A hA
  refine ⟨C₁ + C₂ + 2 * A * K₂ + 1, by positivity, fun x hx q _ hq_le a ha ↦ ?_⟩
  let N : ℕ := ⌊x⌋₊
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hexp_c1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₁ := min_le_left _ _
      nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hexp_c2 : Real.exp (-c₂ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hB_nn : 0 ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
  have hmod_psi := abs_psiMod_sub_psi_div_le (x := x) (q := q) ha hB_nn fun χ hχ ↦
    (htwist x hx q hq_le χ hχ).trans (mul_le_mul_of_nonneg_left hexp_c1 (by positivity))
  have hN_pos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr hN_pos) (Nat.floor_le (by linarith))
  have hlogq : Real.log (q : ℝ) ≤ A * Real.log x := by
    have h0 := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hq_le
    rw [Real.log_rpow hlogx_pos] at h0
    have hloglog : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    exact h0.trans (mul_le_mul_of_nonneg_left hloglog hA.le)
  have h2 : 2 * Real.log (q : ℝ) * Real.log (N : ℝ) ≤ 2 * A * (Real.log x) ^ 2 := by
    have hq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
    have hN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    calc
      2 * Real.log (q : ℝ) * Real.log (N : ℝ) ≤ 2 * (A * Real.log x) * Real.log x := by gcongr
      _ = 2 * A * (Real.log x) ^ 2 := by ring
  have hsq_exp : (Real.log x) ^ 2 ≤ K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hx_ge : Real.exp (2 * c * Real.sqrt (Real.log x)) ≤ x := by
      have hc4 : 2 * c ≤ 1 / 2 := by
        have : c ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hlog1 : 1 ≤ Real.log x := by
        have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
      have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
        have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hlogx_pos.le] at this
      exact (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by linarith))
    have hK_x : (Real.log x) ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) ≤ K₂ := by
      simpa [Real.rpow_natCast] using hK₂ x hx
    calc
      (Real.log x) ^ 2
        = ((Real.log x) ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) *
            Real.exp (2 * c * Real.sqrt (Real.log x)) *
            Real.exp (-c * Real.sqrt (Real.log x)) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          have : -c * Real.sqrt (Real.log x) +
              (2 * c * Real.sqrt (Real.log x) + -c * Real.sqrt (Real.log x)) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
      _ ≤ K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr
  have hlog_defect : (q.totient : ℝ)⁻¹ * (2 * Real.log (q : ℝ) * Real.log (N : ℝ)) ≤
      (2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hinv1 : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htot1
    calc
      (q.totient : ℝ)⁻¹ * (2 * Real.log (q : ℝ) * Real.log (N : ℝ))
        ≤ 1 * (2 * A * (Real.log x) ^ 2) :=
          mul_le_mul hinv1 h2 (by positivity) zero_le_one
      _ = 2 * A * (Real.log x) ^ 2 := one_mul _
      _ ≤ 2 * A * (K₂ * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left hsq_exp (by positivity)
      _ = (2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have hpnt_div : |Chebyshev.psi x / q.totient - x / q.totient| ≤
      C₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← sub_div, abs_div, abs_of_pos htot_pos]
    exact (div_le_self (abs_nonneg _) htot1).trans
      ((hPNT x hx).trans (mul_le_mul_of_nonneg_left hexp_c2 (by positivity)))
  have htri : |Chebyshev.psiMod q a x - x / q.totient| ≤
      |Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient| +
        |Chebyshev.psi x / q.totient - x / q.totient| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient)
        (Chebyshev.psi x / q.totient - x / q.totient)
  have hnn : 0 ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
  linarith

end MeasureTheory.PolynomialSiegelWalfisz

section ThetaAndPrimeCounting

private lemma isUnit_zmod_of_isCoprime {q : ℕ} {b : ℤ} (hc : IsCoprime b (q : ℤ)) :
    IsUnit (b : ZMod q) := by
  rcases hc with ⟨u, v, huv⟩
  have h := congr_arg (Int.cast : ℤ → ZMod q) huv; push_cast at h
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at h
  exact IsUnit.of_mul_eq_one (u : ZMod q) h

/-- Exponential-saving Siegel–Walfisz theorem for `Chebyshev.thetaIntMod` with an absolute
exponential rate `c > 0` independent of `B`. -/
theorem Chebyshev.exists_siegel_walfisz_thetaIntMod_exp_error :
    ∃ c > 0, ∀ (B : ℝ), 0 < B → ∃ C > 0, ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, hc₁_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error_abs
  obtain ⟨K₂, hK₂_pos, hK₂⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (1 / 4 : ℝ) 1 (by norm_num)
  let c : ℝ := min c₁ (1 / 4)
  have hc_pos : 0 < c := lt_min hc₁_pos (by norm_num)
  refine ⟨c, hc_pos, fun B hB ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hSW_B⟩ := hSW B hB
  refine ⟨C₁ + 2 * K₂, by positivity, fun x hx q hq hq_le b hb ↦ ?_⟩
  let hnq : NeZero q := ⟨by omega⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_ge1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hpsi : |Chebyshev.psiIntMod x q b - x / (q.totient : ℝ)| ≤
      C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [Chebyshev.psiIntMod_eq_psiMod]
    have h1 := @hSW_B x hx q hnq hq_le (b : ZMod q) (isUnit_zmod_of_isCoprime hb)
    have hexp : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by
        have : c ≤ c₁ := min_le_left _ _
        nlinarith [Real.sqrt_nonneg (Real.log x)])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hdiff : |Chebyshev.psiIntMod x q b - Chebyshev.thetaIntMod x q b| ≤
      (2 * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod x q b))]
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      simpa [Real.sqrt_sq hlog_pos.le] using
        Real.sqrt_le_sqrt (by nlinarith : Real.log x ≤ (Real.log x) ^ 2)
    have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith),
        show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
        Real.exp_add, Real.exp_log (by linarith)]
    have hexp_split : Real.exp (-(1 / 2 : ℝ) * Real.log x) ≤
        Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) *
          Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : c ≤ 1 / 4 := min_le_right _ _
      nlinarith [Real.sqrt_nonneg (Real.log x)]
    have hK_x : Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) ≤ K₂ := by
      simpa [Real.rpow_one] using hK₂ x hx
    calc
      Chebyshev.psiIntMod x q b - Chebyshev.thetaIntMod x q b
        ≤ Chebyshev.psi x - Chebyshev.theta x :=
          Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta x q b
      _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le (by linarith)
      _ = 2 * x * (Real.log x * Real.exp (-(1 / 2 : ℝ) * Real.log x)) := by
          rw [hsqrt_x]; ring
      _ ≤ 2 * x * (Real.log x * (Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) *
            Real.exp (-c * Real.sqrt (Real.log x)))) := by gcongr
      _ = 2 * x * (Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) *
            Real.exp (-c * Real.sqrt (Real.log x)) := by ring
      _ ≤ 2 * x * K₂ * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr
      _ = (2 * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have htri : |Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)| ≤
      |Chebyshev.psiIntMod x q b - x / (q.totient : ℝ)| +
        |Chebyshev.psiIntMod x q b - Chebyshev.thetaIntMod x q b| := by
    simpa [sub_sub_sub_cancel_left] using abs_sub
      (Chebyshev.psiIntMod x q b - x / (q.totient : ℝ))
      (Chebyshev.psiIntMod x q b - Chebyshev.thetaIntMod x q b)
  exact (htri.trans (add_le_add hpsi hdiff)).trans_eq (by ring)

private noncomputable def thetaIntModCoeff (q : ℕ) (b : ℤ) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ℤ) ≡ b [ZMOD (q : ℤ)] then Real.log n else 0

private lemma sum_Icc_thetaIntModCoeff_eq (t : ℝ) (q : ℕ) (b : ℤ) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, thetaIntModCoeff q b k = Chebyshev.thetaIntMod t q b := by
  rw [Chebyshev.thetaIntMod_def]
  have hc0 : thetaIntModCoeff q b 0 = 0 := by simp [thetaIntModCoeff, Nat.not_prime_zero]
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hc0, zero_add, Finset.sum_filter]
  rfl

private lemma integrableOn_thetaIntMod_div_id_mul_log_sq (x : ℝ) (q : ℕ) (b : ℤ) :
    IntegrableOn (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) (Set.Icc 2 x)
      volume := by
  have heq : (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) =
      fun t ↦ (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, thetaIntModCoeff q b k := by
    ext t; rw [sum_Icc_thetaIntModCoeff_eq, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine integrableOn_mul_sum_Icc (thetaIntModCoeff q b) (by norm_num)
    (ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_)
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlog_ne : Real.log t ≠ 0 :=
    (Real.log_pos (by linarith [ht.1] : (1 : ℝ) < t)).ne'
  have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog_ne)
  exact (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden

/-- Exact Abel summation identity expressing `Nat.primeCountingMod` in terms of
`Chebyshev.thetaIntMod` for $x \ge 2$. -/
theorem Nat.primeCountingMod_eq_thetaIntMod_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) (q : ℕ)
    (b : ℤ) :
    (Nat.primeCountingMod x q b : ℝ) =
      Chebyshev.thetaIntMod x q b / Real.log x +
        ∫ t in Set.Ioc 2 x, Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := thetaIntModCoeff q b
  have hc0 : c 0 = 0 := by simp [c, thetaIntModCoeff, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, thetaIntModCoeff, Nat.not_prime_one]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ ↦ (Real.log u)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.differentiableAt_log ht0).inv hlog_ne
  have hint : IntegrableOn (deriv (fun u : ℝ ↦ (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact ((continuousAt_id.inv₀ ht0).neg).div ((Real.continuousAt_log ht0).pow 2) hlog2
  have habel := sum_mul_eq_sub_sub_integral_mul c zero_le_two hx hdiff hint
  have h2le : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hc_sum2 : ∑ k ∈ Icc 0 2, c k = c 2 := by
    rw [show (Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp [hc0, hc1]
  have hsplit : ∑ k ∈ Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k =
      (Real.log 2)⁻¹ * c 2 + ∑ k ∈ Ioc 2 ⌊x⌋₊, (Real.log k)⁻¹ * c k := by
    have hunion : Icc 0 ⌊x⌋₊ = {0, 1} ∪ Icc 2 ⌊x⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    rw [hunion, Finset.sum_union (by simp), Finset.sum_pair (by omega),
      ← add_sum_Ioc_eq_sum_Icc (f := fun k : ℕ ↦ (Real.log k)⁻¹ * c k) h2le]
    simp [hc0, hc1]
  have hlhs : ∑ k ∈ Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k = (Nat.primeCountingMod x q b : ℝ) := by
    rw [Nat.primeCountingMod_def, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hc0, mul_zero, zero_add,
      show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext k; simp [mem_Ioc, mem_Icc]; omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c, thetaIntModCoeff]
    split_ifs with hk
    · have hlog_ne : Real.log k ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.1.one_lt)).ne'
      simp [hlog_ne]
    · simp
  have hint_eq : ∫ t in Set.Ioc 2 x,
      deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc 2 x, Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [Real.deriv_inv_log_apply, sum_Icc_thetaIntModCoeff_eq]
    ring
  rw [hfl2, hc_sum2, sum_Icc_thetaIntModCoeff_eq, hint_eq] at habel
  rw [← hlhs, hsplit, habel, div_eq_mul_inv]
  ring

private lemma intervalIntegral_inv_mul_log_sq_le {b : ℝ} (hb : 2 ≤ b) :
    ∫ t in (2 : ℝ)..b, (t * Real.log t ^ 2)⁻¹ ≤ 2 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 b) := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlog2
    exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden).continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b,
      HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (t * Real.log t ^ 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t ≠ 1 := by linarith [ht.1]
    have htm1 : t ≠ -1 := by linarith [ht.1]
    have hd := (Real.hasDerivAt_inv_log ht0 ht1 htm1).neg
    refine hd.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hlogb_nn : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by linarith))
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (Real.log_pos one_lt_two) two_pos]
    linarith [Real.log_two_gt_d9]
  linarith

private lemma abs_integral_thetaIntMod_sub_small_le {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (b : ℤ)
    (hx : 4 ≤ x) (hint : IntervalIntegrable
      (fun t ↦ (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
      volume 2 (Real.sqrt x)) :
    |∫ t in (2 : ℝ)..Real.sqrt x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      4 * Real.sqrt x := by
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hx
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  have hcont : ContinuousOn (fun t : ℝ ↦ (2 * Real.sqrt x) * (t * Real.log t ^ 2)⁻¹)
      (Set.uIcc 2 (Real.sqrt x)) := by
    intro t ht
    rw [Set.uIcc_of_le hsqrt_ge2] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlog2
    exact (continuousAt_const.mul
      ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden)).continuousWithinAt
  have hpt : ∀ t ∈ Set.Icc (2 : ℝ) (Real.sqrt x),
      |(Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
        (2 * Real.sqrt x) * (t * Real.log t ^ 2)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hden_pos : 0 < t * Real.log t ^ 2 :=
      mul_pos ht_pos (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
    have hθ_nn : 0 ≤ Chebyshev.thetaIntMod t q b := by
      rw [Chebyshev.thetaIntMod_def]
      exact Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
    have hθ_le : Chebyshev.thetaIntMod t q b ≤ 2 * t := by
      have h1 : Chebyshev.thetaIntMod t q b ≤ Chebyshev.theta t := by
        rw [Chebyshev.thetaIntMod_def, Chebyshev.theta]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
          fun _ _ _ ↦ Real.log_natCast_nonneg _
      have h2 : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht_pos.le
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hlog4 ht_pos.le))
    have hdiv_nn : 0 ≤ t / (q.totient : ℝ) := div_nonneg ht_pos.le (by positivity)
    have hdiv_le : t / (q.totient : ℝ) ≤ t := div_le_self ht_pos.le htot1
    have habs : |Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)| ≤ 2 * Real.sqrt x := by
      rw [abs_le]
      exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
    rw [abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hden_pos.le)
  calc
    |∫ t in (2 : ℝ)..Real.sqrt x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)|
      ≤ ∫ t in (2 : ℝ)..Real.sqrt x,
          |(Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs hsqrt_ge2
    _ ≤ ∫ t in (2 : ℝ)..Real.sqrt x, (2 * Real.sqrt x) * (t * Real.log t ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hsqrt_ge2 hint.abs hcont.intervalIntegrable hpt
    _ = (2 * Real.sqrt x) * ∫ t in (2 : ℝ)..Real.sqrt x, (t * Real.log t ^ 2)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * Real.sqrt x) * 2 :=
        mul_le_mul_of_nonneg_left (intervalIntegral_inv_mul_log_sq_le hsqrt_ge2) (by positivity)
    _ = 4 * Real.sqrt x := by ring

private lemma abs_primeCountingMod_sub_logIntegral_le_two_mul {x : ℝ} (hx : 2 ≤ x) {q : ℕ}
    (hq : 1 ≤ q) (b : ℤ) :
    |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤ 2 * x := by
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  have hpi_nn : 0 ≤ (Nat.primeCountingMod x q b : ℝ) := Nat.cast_nonneg _
  have hpi_le : (Nat.primeCountingMod x q b : ℝ) ≤ x := by
    rw [Nat.primeCountingMod_def]
    have hcard : ((Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ b [ZMOD (q : ℤ)])).card ≤ ⌊x⌋₊ :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x / (q.totient : ℝ) :=
    div_nonneg (TauCeti.Real.logIntegral_nonneg hx) (by positivity)
  have hli_le : TauCeti.Real.logIntegral x / (q.totient : ℝ) ≤ 2 * x := by
    have h1 : TauCeti.Real.logIntegral x ≤ (x - 2) / Real.log 2 := by
      rw [TauCeti.Real.logIntegral_def]
      simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : (x - 2) / Real.log 2 ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact (_root_.div_le_self (TauCeti.Real.logIntegral_nonneg hx) htot1).trans (h1.trans h2)
  rw [abs_le]; constructor <;> linarith

private lemma abs_integral_thetaIntMod_sub_large_le {x B C₁ c c₃ : ℝ} {q : ℕ} (hq : 1 ≤ q) (b : ℤ)
    (hx : 4 ≤ x) (hB : 0 < B) (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hc₃ : c₃ ≤ c / 2)
    (hlog4 : 4 ≤ Real.log x) (h2pow : (2 : ℝ) ^ (B + 1) ≤ Real.log x)
    (hq_le : (q : ℝ) ≤ (Real.log x) ^ B)
    (htheta_B1 : ∀ (t : ℝ), 3 ≤ t → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ (B + 1) →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)| ≤
          C₁ * t * Real.exp (-c * Real.sqrt (Real.log t)))
    (hb : IsCoprime b (q : ℤ))
    (hu2 : IntervalIntegrable
      (fun t ↦ (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
      volume (Real.sqrt x) x) :
    |∫ t in Real.sqrt x..x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      C₁ * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsqrt_ge3 : 3 ≤ Real.sqrt x := by
    have hlog_sq : 2 ≤ Real.log (Real.sqrt x) := by rw [Real.log_sqrt (by linarith)]; linarith
    exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans
      ((Real.exp_le_exp.mpr hlog_sq).trans_eq (Real.exp_log (Real.sqrt_pos.mpr (by linarith))))
  have hsqrt_le_x : Real.sqrt x ≤ x := by rw [Real.sqrt_le_self_iff]; exact Or.inr (by linarith)
  have hpt : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |(Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
        C₁ * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
    intro t ht
    have ht3 : 3 ≤ t := hsqrt_ge3.trans ht.1
    have ht_pos : 0 < t := by linarith
    have hlogt_ge : Real.log x / 2 ≤ Real.log t := by
      rw [← Real.log_sqrt (by linarith)]; exact Real.log_le_log (by linarith) ht.1
    have hlogt_ge2 : 2 ≤ Real.log t := by linarith
    have hlogt_sq : 1 ≤ Real.log t ^ 2 := by nlinarith
    have hq_t : (q : ℝ) ≤ (Real.log t) ^ (B + 1) := by
      have hpow_eq : (Real.log x / 2) ^ (B + 1) =
          (Real.log x) ^ B * (Real.log x / (2 : ℝ) ^ (B + 1)) := by
        rw [Real.div_rpow hlogx_pos.le zero_le_two, Real.rpow_add hlogx_pos, Real.rpow_one]; ring
      have hratio : 1 ≤ Real.log x / (2 : ℝ) ^ (B + 1) := (one_le_div (by positivity)).mpr h2pow
      calc
        (q : ℝ) ≤ (Real.log x) ^ B := hq_le
        _ ≤ (Real.log x / 2) ^ (B + 1) := by
            rw [hpow_eq]; exact le_mul_of_one_le_right (by positivity) hratio
        _ ≤ (Real.log t) ^ (B + 1) :=
            Real.rpow_le_rpow (by linarith) hlogt_ge (by positivity)
    have hsw_t := htheta_B1 t ht3 q hq hq_t b hb
    have hsqrt_t : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log t) := by
      have h := Real.sqrt_le_sqrt (show Real.log x / 4 ≤ Real.log t by linarith)
      rwa [Real.sqrt_div hlogx_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
    have hexp_t : Real.exp (-c * Real.sqrt (Real.log t)) ≤
        Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    have hden_pos : 0 < t * Real.log t ^ 2 := mul_pos ht_pos (by positivity)
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)|
        ≤ C₁ * t * Real.exp (-c * Real.sqrt (Real.log t)) := hsw_t
      _ ≤ C₁ * t * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by gcongr
      _ = C₁ * Real.exp (-c₃ * Real.sqrt (Real.log x)) * t := by ring
      _ ≤ C₁ * Real.exp (-c₃ * Real.sqrt (Real.log x)) * (t * Real.log t ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_mul_of_one_le_right ht_pos.le hlogt_sq
  calc
    |∫ t in Real.sqrt x..x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)|
      ≤ ∫ t in Real.sqrt x..x,
          |(Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs hsqrt_le_x
    _ ≤ ∫ _t in Real.sqrt x..x, C₁ * Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
        intervalIntegral.integral_mono_on hsqrt_le_x hu2.abs intervalIntegrable_const hpt
    _ = (x - Real.sqrt x) * (C₁ * Real.exp (-c₃ * Real.sqrt (Real.log x))) := by
        simp [smul_eq_mul]; ring
    _ ≤ x * (C₁ * Real.exp (-c₃ * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
    _ = C₁ * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by ring

private lemma primeCountingMod_sub_logIntegral_eq {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (b : ℤ) :
    (Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ) =
      (Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)) / Real.log x +
        (2 / Real.log 2) / (q.totient : ℝ) +
        ∫ t in (2 : ℝ)..x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) := by
  have hint1 : IntervalIntegrable
      (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (integrableOn_thetaIntMod_div_id_mul_log_sq x q b)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ))
      volume 2 x :=
    (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
  rw [Nat.primeCountingMod_eq_thetaIntMod_div_log_add_integral hx q b,
    TauCeti.Real.logIntegral_eq_div_log_sub_add hx, ← intervalIntegral.integral_of_le hx]
  have hsub_int : (∫ t in (2 : ℝ)..x, Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) -
      (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) / (q.totient : ℝ) =
      ∫ t in (2 : ℝ)..x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hq0 : (q.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)).ne'
    field_simp
  have hdiv_comm : (x / Real.log x) / (q.totient : ℝ) =
      (x / (q.totient : ℝ)) / Real.log x := div_right_comm _ _ _
  rw [add_div, sub_div, hdiv_comm, sub_div]
  linarith

/-- Unconditional Siegel–Walfisz theorem for `Nat.primeCountingMod` relative to
`TauCeti.Real.logIntegral x / q.totient`, with an absolute exponential rate `c₃ > 0`
independent of `B`. -/
theorem Nat.exists_abs_primeCountingMod_sub_logIntegral_le :
    ∃ c₃ > 0, ∀ (B : ℝ), 0 < B → ∃ C > 0, ∀ (x : ℝ), 2 ≤ x →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc_pos, htheta_sw⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod_exp_error
  let c₃ : ℝ := min (c / 2) (1 / 2)
  have hc₃_pos : 0 < c₃ := lt_min (by positivity) (by norm_num)
  have hc₃_c : c₃ ≤ c := (min_le_left _ _).trans (by linarith)
  have hc₃_half : c₃ ≤ 1 / 2 := min_le_right _ _
  refine ⟨c₃, hc₃_pos, fun B hB ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, htheta_B1⟩ := htheta_sw (B + 1) (by positivity)
  let L₀ : ℝ := max 4 ((2 : ℝ) ^ (B + 1))
  let x₀ : ℝ := Real.exp L₀
  let C_big : ℝ := 2 * C₁ + 8
  let C_small : ℝ := 2 * Real.exp (c₃ * Real.sqrt L₀)
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx q hq hq_le b hb ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  by_cases hsmall : x ≤ x₀
  · have habs := abs_primeCountingMod_sub_logIntegral_le_two_mul hx hq b
    have hlogx_L₀ : Real.log x ≤ L₀ := by
      have := Real.log_le_log (by linarith) hsmall
      rwa [Real.log_exp] at this
    have hexp_ge : 1 ≤ Real.exp (c₃ * Real.sqrt L₀) *
        Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hlogx_L₀])
    calc
      |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)|
        ≤ 2 * x := habs
      _ ≤ (2 * x) * (Real.exp (c₃ * Real.sqrt L₀) *
            Real.exp (-c₃ * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
  · push Not at hsmall
    have hL₀_logx : L₀ ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos L₀) hsmall.le
      rwa [Real.log_exp] at this
    have hlog4 : 4 ≤ Real.log x := (le_max_left _ _).trans hL₀_logx
    have h2pow : (2 : ℝ) ^ (B + 1) ≤ Real.log x := (le_max_right _ _).trans hL₀_logx
    have hx4 : 4 ≤ x := by
      have hexp_x : Real.exp 4 ≤ x :=
        (Real.exp_le_exp.mpr hlog4).trans_eq (Real.exp_log (by linarith))
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hx3 : 3 ≤ x := by linarith
    have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt hx4
    have hsqrt_le_x : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_self_iff]; exact Or.inr (by linarith)
    have hint1 : IntervalIntegrable
        (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) volume 2 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
        (integrableOn_thetaIntMod_div_id_mul_log_sq x q b)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ))
        volume 2 x :=
      (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
    have hint_diff : IntervalIntegrable
        (fun t ↦ (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
        volume 2 x := by
      refine (hint1.sub hint2).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      field_simp
    have hid := primeCountingMod_sub_logIntegral_eq hx hq b
    have hu1 : IntervalIntegrable
        (fun t ↦ (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
        volume 2 (Real.sqrt x) :=
      hint_diff.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (by rw [Set.uIcc_of_le hx]; exact ⟨hsqrt_ge2, hsqrt_le_x⟩))
    have hu2 : IntervalIntegrable
        (fun t ↦ (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
        volume (Real.sqrt x) x :=
      hint_diff.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hx]; exact ⟨hsqrt_ge2, hsqrt_le_x⟩) (Set.right_mem_uIcc))
    have hsplit_int : (∫ t in (2 : ℝ)..x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)) =
        (∫ t in (2 : ℝ)..Real.sqrt x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)) +
        ∫ t in Real.sqrt x..x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals hu1 hu2).symm
    have hterm1 : |(Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)) / Real.log x| ≤
        C₁ * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
      rw [abs_div, abs_of_pos hlogx_pos]
      have hq_B1 : (q : ℝ) ≤ (Real.log x) ^ (B + 1) :=
        hq_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤
          Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
      exact (_root_.div_le_self (abs_nonneg _) (by linarith)).trans
        ((htheta_B1 x hx3 q hq hq_B1 b hb).trans
          (mul_le_mul_of_nonneg_left hexp (by positivity)))
    have h1_le_exp : (1 : ℝ) ≤ x * Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
      MeasureTheory.PolynomialSiegelWalfisz.one_le_mul_exp_neg_sqrt hx3 hc₃_pos.le
        (hc₃_half.trans (by norm_num))
    have hterm2 : |(2 / Real.log 2) / (q.totient : ℝ)| ≤
        4 * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [abs_of_nonneg (by positivity)]
      have h1 : (2 / Real.log 2) / (q.totient : ℝ) ≤ 4 :=
        (_root_.div_le_self (by positivity) htot1).trans
          ((div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith))
      linarith [mul_le_mul_of_nonneg_left h1_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
    have hsqrt_exp : Real.sqrt x ≤ x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
      have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith),
          show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
          Real.exp_add, Real.exp_log (by linarith)]
      have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
        simpa [Real.sqrt_sq hlogx_pos.le] using
          Real.sqrt_le_sqrt (by nlinarith : Real.log x ≤ (Real.log x) ^ 2)
      have hexp : Real.exp (-(1 / 2 : ℝ) * Real.log x) ≤
          Real.exp (-c₃ * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr (by nlinarith)
      rw [hsqrt_x]; exact mul_le_mul_of_nonneg_left hexp (by linarith)
    have hterm3 : |∫ t in (2 : ℝ)..Real.sqrt x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
        4 * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
      (abs_integral_thetaIntMod_sub_small_le hq b hx4 hu1).trans
        ((mul_le_mul_of_nonneg_left hsqrt_exp (by norm_num)).trans_eq (by ring))
    have hterm4 : |∫ t in Real.sqrt x..x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
        C₁ * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
      abs_integral_thetaIntMod_sub_large_le (c₃ := c₃) hq b hx4 hB hC₁_pos.le hc_pos
        (min_le_left _ _) hlog4 h2pow hq_le htheta_B1 hb hu2
    rw [hid, hsplit_int]
    have htri1 := abs_add_le
      ((Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)) / Real.log x +
        (2 / Real.log 2) / (q.totient : ℝ))
      ((∫ t in (2 : ℝ)..Real.sqrt x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2)) +
        ∫ t in Real.sqrt x..x,
          (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
    have htri2 := abs_add_le
      ((Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)) / Real.log x)
      ((2 / Real.log 2) / (q.totient : ℝ))
    have htri3 := abs_add_le
      (∫ t in (2 : ℝ)..Real.sqrt x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
      (∫ t in Real.sqrt x..x,
        (Chebyshev.thetaIntMod t q b - t / (q.totient : ℝ)) / (t * Real.log t ^ 2))
    have hnn : 0 ≤ x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by positivity
    have hsum : C_big * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) ≤
        max C_big C_small * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
      gcongr; exact le_max_left _ _
    dsimp only [C_big] at hsum
    linarith

/-- Concrete evaluation witness: there are `3` primes `≤ 5` congruent to `1` modulo `1`
(namely `2, 3, 5`). -/
theorem Nat.primeCountingMod_five_one_one : Nat.primeCountingMod 5 1 1 = 3 := by
  rw [Nat.primeCountingMod_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
  decide

end ThetaAndPrimeCounting
