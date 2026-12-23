module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic

import PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel
import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
import PaperLib.NumberTheory.ClassFieldHecke.SiegelQuadratic
import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# Explicit Effective Tatuzawa One-Exception Lower Bound for Quadratic $L(1, \chi_D)$

This module establishes an explicit, effective Tatuzawa-type one-exception lower bound for the
residues of Dedekind zeta functions of quadratic number fields and the special values
$L(1, \chi_D)$ of primitive quadratic Dirichlet characters, proved unconditionally under standard
Lean axioms:

1. **Explicit uniform disk bound on `(s - 1) ζ_K(s)`** (`norm_dedekindZetaMulSubOne_le_explicit`):
   replacing the compactness constant in `exists_norm_dedekindZetaMulSubOne_le` with the explicit
   reciprocal gamma-factor bound `Complex.norm_inv_Gammaℝ_le_exp_mul_log`, every number field $K$
   and every $s \in \overline{B}(2, 3 / 2)$ satisfy
   $\|(s - 1)\zeta_K(s)\| \le (58 e^{300})^{[K : \mathbb{Q}]} |d_K|^2$.
2. **Explicit Siegel–Lang residue lower bound** (`siegel_lang_residue_lower_bound_explicit`):
   feeding the explicit disk bound into `siegel_lang_residue_lower_bound_of_bound` yields an
   explicit lower bound on $\kappa_K$ whenever $\zeta_K(\beta) \le 0$ for $\beta \in [3 / 4, 1)$.
3. **Explicit pairwise and one-exception Tatuzawa lower bounds**:
   for every $\delta \in (0, 1 / 2]$, setting `tatuzawaConst δ := δ ^ 3 * Real.exp (-1900)`, at
   least one of any two quadratic number fields $F_1, F_2$ with distinct discriminants satisfies
   $\kappa_{F_i} \ge \mathrm{tatuzawaConst}(\delta) \cdot |d_{F_i}|^{-\delta}$
   (`tatuzawa_dedekindZeta_residue_pair`). Consequently, for every $\delta \in (0, 1 / 2]$, there
   exists at most one exceptional fundamental discriminant $D_{\mathrm{exc}}$ (and at most one
   exceptional odd prime $p_{\mathrm{exc}}$) violating
   $\mathrm{Re}\,L(1, \chi_D) \ge \mathrm{tatuzawaConst}(\delta) / |D|^\delta$
   (`exists_atMostOne_exceptional_fundamentalDiscr_LFunction_one`,
   `exists_atMostOne_exceptional_oddPrime_LFunction_one`).

## Main declarations

- `NumberField.BrauerSiegel.norm_dedekindZetaMulSubOne_le_explicit`: explicit disk bound on
  `dedekindZetaMulSubOne K` over `Metric.closedBall (2 : ℂ) (3 / 2)`.
- `NumberField.BrauerSiegel.siegel_lang_residue_lower_bound_explicit`: explicit Siegel–Lang
  residue lower bound at a real point $\beta \in [3 / 4, 1)$ with $\zeta_K(\beta) \le 0$.
- `NumberField.BrauerSiegel.tatuzawaConst`, `NumberField.BrauerSiegel.tatuzawaConst_def`,
  `NumberField.BrauerSiegel.tatuzawaConst_pos`: explicit positive constant
  $\delta^3 e^{-1900}$.
- `NumberField.BrauerSiegel.tatuzawa_dedekindZeta_residue_pair`,
  `NumberField.BrauerSiegel.tatuzawa_LFunction_one_pair`: explicit pairwise lower bound for any
  two distinct quadratic discriminants.
- `NumberField.BrauerSiegel.exists_atMostOne_exceptional_fundamentalDiscr_LFunction_one`,
  `NumberField.BrauerSiegel.exists_atMostOne_exceptional_oddPrime_LFunction_one`:
  effective one-exception Tatuzawa lower bounds for fundamental discriminants and odd primes.

## References

- T. Tatuzawa, *On a theorem of Siegel*, Japan. J. Math. 21 (1951), 163–178.
- S. Lang, *Algebraic Number Theory*, Chapter XVI.
-/

public section

noncomputable section

open Complex Metric NumberField NumberField.Hecke NumberField.InfinitePlace
open TauCeti.Multiquadratic
open scoped NumberField

namespace NumberField.BrauerSiegel

/-! ### Part 1: Explicit Disk Bound and Siegel–Lang Residue Lower Bound -/

private lemma exp_one_gt_27_div_10 : (27 / 10 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma norm_inv_Gammaℝ_le_exp_135 {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (3 / 2)) :
    ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp 135 := by
  have hs2 : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hs_norm : ‖s‖ ≤ 7 / 2 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 2 := by norm_num; linarith
      _ = 7 / 2 := by norm_num
  have hlog_le : Real.log (2 + ‖s‖) ≤ 2 := by
    have hlt : 2 + ‖s‖ ≤ Real.exp 2 := by
      have he : (27 / 10 : ℝ) ^ (2 : ℕ) < Real.exp 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ exp_one_gt_27_div_10 (by norm_num) (by norm_num)
      norm_num at he
      linarith
    calc Real.log (2 + ‖s‖) ≤ Real.log (Real.exp 2) :=
          Real.log_le_log (by positivity) hlt
      _ = 2 := Real.log_exp 2
  have hexp_le : 15 * (1 + ‖s‖) * Real.log (2 + ‖s‖) ≤ 135 := by
    have h1 : 1 + ‖s‖ ≤ 9 / 2 := by linarith
    have h0 : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
    nlinarith
  exact (Complex.norm_inv_Gammaℝ_le_exp_mul_log s).trans (Real.exp_le_exp.mpr hexp_le)

private lemma norm_inv_Gammaℂ_le_exp_300 {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (3 / 2)) :
    ‖(Gammaℂ s)⁻¹‖ ≤ Real.exp 300 := by
  have hs2 : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hs_norm : ‖s‖ ≤ 7 / 2 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 2 := by norm_num; linarith
      _ = 7 / 2 := by norm_num
  have hs1_norm : ‖s + 1‖ ≤ 9 / 2 := by
    calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 7 / 2 + 1 := by simp [hs_norm]
      _ = 9 / 2 := by norm_num
  have hlog1_le : Real.log (2 + ‖s + 1‖) ≤ 2 := by
    have hlt : 2 + ‖s + 1‖ ≤ Real.exp 2 := by
      have he : (27 / 10 : ℝ) ^ (2 : ℕ) < Real.exp 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ exp_one_gt_27_div_10 (by norm_num) (by norm_num)
      norm_num at he
      linarith
    calc Real.log (2 + ‖s + 1‖) ≤ Real.log (Real.exp 2) :=
          Real.log_le_log (by positivity) hlt
      _ = 2 := Real.log_exp 2
  have hG1 : ‖(Gammaℝ (s + 1))⁻¹‖ ≤ Real.exp 165 := by
    have hexp_le : 15 * (1 + ‖s + 1‖) * Real.log (2 + ‖s + 1‖) ≤ 165 := by
      have h0 : 0 ≤ Real.log (2 + ‖s + 1‖) := Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
      nlinarith
    exact (Complex.norm_inv_Gammaℝ_le_exp_mul_log (s + 1)).trans (Real.exp_le_exp.mpr hexp_le)
  have hG0 : ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp 135 := norm_inv_Gammaℝ_le_exp_135 hs
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, norm_mul]
  calc ‖(Gammaℝ s)⁻¹‖ * ‖(Gammaℝ (s + 1))⁻¹‖
      ≤ Real.exp 135 * Real.exp 165 :=
        mul_le_mul hG0 hG1 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp 300 := by rw [← Real.exp_add]; norm_num

private lemma Gammaℝ_ofReal_eq (x : ℝ) :
    Gammaℝ (x : ℂ) = ((Real.pi ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
  rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
  congr 2 <;> push_cast <;> ring

private lemma Gammaℂ_ofReal_eq (x : ℝ) :
    Gammaℂ (x : ℂ) = ((2 * (2 * Real.pi) ^ (-x) * Real.Gamma x : ℝ) : ℂ) := by
  rw [Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
  push_cast; rfl

private lemma completedDedekindZeta_real_eq (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    (completedDedekindZeta K (σ : ℂ)).re =
      ((discr K).natAbs : ℝ) ^ (σ / 2) *
        (Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2)) ^ nrRealPlaces K *
        (2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ nrComplexPlaces K *
        (dedekindZeta K (σ : ℂ)).re := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hζ := dedekindZeta_real_ge_one (K := K) hσ
  have hζeq : dedekindZeta K (σ : ℂ) = (((dedekindZeta K (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hζ.1])
  have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ ((σ : ℂ) / 2) =
      ((((discr K).natAbs : ℝ) ^ (σ / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hD_pos.le]; push_cast; rfl
  rw [completedDedekindZeta_eq_of_one_lt_re hs, hDpow, Gammaℝ_ofReal_eq σ, Gammaℂ_ofReal_eq σ,
    hζeq]
  norm_cast

private lemma completedDedekindZeta_four_le_explicit
    (K : Type*) [Field K] [NumberField K] :
    (completedDedekindZeta K (4 : ℂ)).re ≤
      ((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hreal := completedDedekindZeta_real_eq K h4
  have h4eq : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  rw [h4eq] at hreal
  rw [hreal]
  have hD2 : ((discr K).natAbs : ℝ) ^ ((4 : ℝ) / 2) = ((discr K).natAbs : ℝ) ^ 2 := by
    norm_num
  have hGR : Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2) ≤ 1 := by
    have hG2 : Real.Gamma ((4 : ℝ) / 2) = 1 := by norm_num
    rw [hG2, mul_one]
    rw [show -(4 : ℝ) / 2 = -2 by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hGC : 2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 ≤ 1 := by
    have hG4 : Real.Gamma (4 : ℝ) = 6 := by
      have : (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [hG4]
    have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow : (2 * Real.pi) ^ (-(4 : ℝ)) = ((2 * Real.pi) ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [hpow]
    have h12 : (12 : ℝ) ≤ (2 * Real.pi) ^ (4 : ℕ) := by
      have h6 : (6 : ℝ) ^ (4 : ℕ) ≤ (2 * Real.pi) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hpi.le 4
      norm_num at h6
      linarith
    have halg : 2 * ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * 6 = 12 / (2 * Real.pi) ^ (4 : ℕ) := by ring
    rw [halg]
    exact (div_le_one (by positivity)).mpr h12
  have hGR0 : 0 ≤ Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by norm_num)).le
  have hGC0 : 0 ≤ 2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (Real.Gamma_pos_of_pos (by norm_num)).le
  have hζ4 : (dedekindZeta K ((4 : ℝ) : ℂ)).re ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
    calc (dedekindZeta K ((4 : ℝ) : ℂ)).re
        ≤ (riemannZeta ((4 : ℝ) : ℂ)).re ^ Module.finrank ℚ K :=
          dedekindZeta_real_le_riemannZeta_pow h4
      _ ≤ (4 / 3 : ℝ) ^ Module.finrank ℚ K := by
          have h := riemannZeta_real_le (α := 3) (by norm_num)
          norm_num at h
          exact pow_le_pow_left₀ (riemannZeta_real_pos h4).2.le (by simpa using h) _
      _ ≤ (2 : ℝ) ^ Module.finrank ℚ K := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hζ0 : 0 ≤ (dedekindZeta K ((4 : ℝ) : ℂ)).re :=
    le_trans zero_le_one (dedekindZeta_real_ge_one (K := K) h4).2
  rw [hD2]
  calc ((discr K).natAbs : ℝ) ^ 2 *
          (Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2)) ^ nrRealPlaces K *
          (2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4) ^ nrComplexPlaces K *
          (dedekindZeta K ((4 : ℝ) : ℂ)).re
      ≤ ((discr K).natAbs : ℝ) ^ 2 * 1 ^ nrRealPlaces K * 1 ^ nrComplexPlaces K *
          (2 : ℝ) ^ Module.finrank ℚ K := by
        have h1 : (Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2)) ^ nrRealPlaces K ≤
            1 ^ nrRealPlaces K := pow_le_pow_left₀ hGR0 hGR _
        have h2 : (2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4) ^ nrComplexPlaces K ≤
            1 ^ nrComplexPlaces K := pow_le_pow_left₀ hGC0 hGC _
        gcongr
    _ = ((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K := by simp

/-- **Explicit uniform disk bound for `(s - 1) ζ_K(s)`**: for every number field `K` and every
`s ∈ closedBall (2 : ℂ) (3 / 2)`,
`‖dedekindZetaMulSubOne K s‖ ≤ (58 * exp 300)^[K : ℚ] * |d_K|²`. -/
theorem norm_dedekindZetaMulSubOne_le_explicit
    (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : s ∈ closedBall (2 : ℂ) (3 / 2)) :
    ‖dedekindZetaMulSubOne K s‖ ≤
      (58 * Real.exp 300) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
  have hs2 : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hs_lo : (1 / 2 : ℝ) ≤ s.re := by
    have habs : |2 - s.re| ≤ 3 / 2 := by
      calc |2 - s.re| = |(s - 2).re| := by
            rw [Complex.sub_re, Complex.re_ofNat]; exact abs_sub_comm _ _
        _ ≤ ‖s - 2‖ := Complex.abs_re_le_norm _
        _ ≤ 3 / 2 := hs2
    linarith [(abs_le.mp habs).2]
  have hs_hi : s.re ≤ 7 / 2 := by
    have habs : |s.re - 2| ≤ 3 / 2 := by
      calc |s.re - 2| = |(s - 2).re| := by simp
        _ ≤ ‖s - 2‖ := Complex.abs_re_le_norm _
        _ ≤ 3 / 2 := hs2
    linarith [(abs_le.mp habs).2]
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD_ge1 : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hΛ4_eq : (completedDedekindZeta K (4 : ℂ)).re =
      (completedDedekindZeta₀ K (4 : ℂ)).re + (2 * zetaKernelConst K) / 12 := by
    have h := congrArg Complex.re (completedDedekindZeta_eq_add_poles (K := K) (4 : ℂ))
    have hdiv1 : ((2 * (zetaKernelConst K : ℂ)) / (4 : ℂ)).re = 2 * zetaKernelConst K / 4 := by
      have : (2 * (zetaKernelConst K : ℂ)) / (4 : ℂ) =
          (((2 * zetaKernelConst K / 4 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hdiv2 : ((2 * (zetaKernelConst K : ℂ)) / ((4 : ℂ) - 1)).re =
        2 * zetaKernelConst K / 3 := by
      have : (2 * (zetaKernelConst K : ℂ)) / ((4 : ℂ) - 1) =
          (((2 * zetaKernelConst K / 3 : ℝ) : ℝ) : ℂ) := by
        rw [show (4 : ℂ) - 1 = ((3 : ℝ) : ℂ) by norm_num]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hdiv1, hdiv2] at h
    linarith
  have hΛ0_4_nonneg : 0 ≤ (completedDedekindZeta₀ K (4 : ℂ)).re := by
    have h := (completedDedekindZeta₀_real_nonneg (K := K) 4).2
    norm_num at h; exact h
  have hc_pos : 0 < zetaKernelConst K := zetaKernelConst_pos (K := K)
  have hsm1 : ‖s - 1‖ ≤ 5 / 2 := by
    calc ‖s - 1‖ = ‖(s - 2) + 1‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 1 := by simp [hs2]
      _ = 5 / 2 := by norm_num
  have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ :=
    hs_lo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hΛ0_s : ‖completedDedekindZeta₀ K s‖ ≤ 2 * (completedDedekindZeta₀ K 4).re :=
    norm_completedDedekindZeta₀_le (by linarith) (by linarith)
  have hbrack : ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖ ≤
      29 * (completedDedekindZeta K (4 : ℂ)).re := by
    have hterm1 : ‖(s - 1) * completedDedekindZeta₀ K s‖ ≤
        5 * (completedDedekindZeta K (4 : ℂ)).re := by
      rw [norm_mul]
      calc ‖s - 1‖ * ‖completedDedekindZeta₀ K s‖
          ≤ (5 / 2) * (2 * (completedDedekindZeta₀ K 4).re) :=
            mul_le_mul hsm1 hΛ0_s (norm_nonneg _) (by norm_num)
        _ = 5 * (completedDedekindZeta₀ K 4).re := by ring
        _ ≤ 5 * (completedDedekindZeta K 4).re := by linarith
    have hterm2 : ‖(2 * zetaKernelConst K : ℂ) / s‖ ≤
        24 * (completedDedekindZeta K (4 : ℂ)).re := by
      have hnum : ‖(2 * zetaKernelConst K : ℂ)‖ = 2 * zetaKernelConst K := by
        rw [show (2 * (zetaKernelConst K : ℂ)) = (((2 * zetaKernelConst K : ℝ) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [norm_div, hnum]
      calc 2 * zetaKernelConst K / ‖s‖
          ≤ 2 * zetaKernelConst K / (1 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hs_norm
        _ = 4 * zetaKernelConst K := by ring
        _ ≤ 24 * (completedDedekindZeta K 4).re := by linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hDpow : ‖(((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos]
    have hre : (-s / 2).re ≤ 0 := by rw [Complex.div_ofNat_re, Complex.neg_re]; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hD_ge1 hre
  have hR_le : ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp 300 :=
    (norm_inv_Gammaℝ_le_exp_135 hs).trans (Real.exp_le_exp.mpr (by norm_num))
  have hC_le : ‖(Gammaℂ s)⁻¹‖ ≤ Real.exp 300 := norm_inv_Gammaℂ_le_exp_300 hs
  have hrank : nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hn_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h29_pow : (29 : ℝ) ≤ (29 : ℝ) ^ Module.finrank ℚ K := by
    conv_lhs => rw [← pow_one (29 : ℝ)]
    exact pow_le_pow_right₀ (by norm_num) hn_pos
  have hM_ge1 : (1 : ℝ) ≤ Real.exp 300 := Real.one_le_exp (by norm_num)
  rw [dedekindZetaMulSubOne_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖(((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ *
          ‖(Gammaℝ s)⁻¹‖ ^ nrRealPlaces K * ‖(Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K *
          ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖
      ≤ 1 * (Real.exp 300) ^ nrRealPlaces K * (Real.exp 300) ^ nrComplexPlaces K *
          (29 * (((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K)) := by
        have h1 : ‖(Gammaℝ s)⁻¹‖ ^ nrRealPlaces K ≤ (Real.exp 300) ^ nrRealPlaces K :=
          pow_le_pow_left₀ (norm_nonneg _) hR_le _
        have h2 : ‖(Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K ≤ (Real.exp 300) ^ nrComplexPlaces K :=
          pow_le_pow_left₀ (norm_nonneg _) hC_le _
        have h3 : ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖ ≤
            29 * (((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K) :=
          hbrack.trans (by linarith [completedDedekindZeta_four_le_explicit K])
        gcongr
    _ = (Real.exp 300) ^ (nrRealPlaces K + nrComplexPlaces K) * 29 *
          (2 : ℝ) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by rw [pow_add]; ring
    _ ≤ (Real.exp 300) ^ Module.finrank ℚ K * (29 : ℝ) ^ Module.finrank ℚ K *
          (2 : ℝ) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        have hMpow := pow_le_pow_right₀ hM_ge1 hrank
        gcongr
    _ = (58 * Real.exp 300) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        rw [← mul_pow, ← mul_pow]; congr 2; ring

/-- **Explicit Siegel–Lang residue lower bound**: for every number field `K` and every real
`β ∈ [3 / 4, 1)` with `(dedekindZetaCont K β).re ≤ 0`,
`((1 - β) / (2 * e)) * (48 * (58 * exp 300)^[K : ℚ] * |d_K|²)^(-6 * (1 - β)) ≤ κ_K`. -/
theorem siegel_lang_residue_lower_bound_explicit
    (K : Type*) [Field K] [NumberField K] {β : ℝ}
    (hβ_lo : 3 / 4 ≤ β) (hβ_hi : β < 1)
    (hζβ : (dedekindZetaCont K (β : ℂ)).re ≤ 0) :
    ((1 - β) / (2 * Real.exp 1)) *
        (48 * ((58 * Real.exp 300) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2)) ^
          (-6 * (1 - β)) ≤
      dedekindZeta_residue K := by
  have hD_ge1 : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hC_ge1 : (1 : ℝ) ≤ 58 * Real.exp 300 := by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 300); linarith
  have hB1 : 1 ≤ (58 * Real.exp 300) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_ge1) (one_le_pow₀ hD_ge1)
  exact siegel_lang_residue_lower_bound_of_bound hB1
    (fun _ hs ↦ norm_dedekindZetaMulSubOne_le_explicit K hs) hβ_lo hβ_hi hζβ

/-! ### Part 2: Explicit Tatuzawa Constant and Pairwise Lower Bound -/

/-- Explicit effective constant `δ³ · exp(-1900)` for the Tatuzawa one-exception lower bound on
quadratic `L(1, χ_D)` for `δ ∈ (0, 1 / 2]`. -/
@[expose] def tatuzawaConst (δ : ℝ) : ℝ :=
  δ ^ 3 * Real.exp (-1900)

/-- Defining formula for `NumberField.BrauerSiegel.tatuzawaConst`. -/
theorem tatuzawaConst_def (δ : ℝ) : tatuzawaConst δ = δ ^ 3 * Real.exp (-1900) :=
  rfl

/-- Positivity of `tatuzawaConst δ` for `0 < δ`. -/
theorem tatuzawaConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < tatuzawaConst δ := by
  rw [tatuzawaConst_def]
  positivity

private lemma nat_le_exp_of_pow {n : ℕ} {m : ℕ} (h : (n : ℝ) ≤ (27 / 10 : ℝ) ^ m) :
    (n : ℝ) ≤ Real.exp (m : ℝ) := by
  calc (n : ℝ) ≤ (27 / 10 : ℝ) ^ m := h
    _ ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) exp_one_gt_27_div_10.le m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma const_disk_le : 58 * Real.exp 300 ≤ Real.exp 305 := by
  have h58 : (58 : ℝ) ≤ Real.exp (5 : ℕ) := nat_le_exp_of_pow (by norm_num)
  calc 58 * Real.exp 300 ≤ Real.exp 5 * Real.exp 300 := by
        exact mul_le_mul_of_nonneg_right (by simpa using h58) (Real.exp_pos _).le
    _ = Real.exp 305 := by rw [← Real.exp_add]; norm_num

private lemma tatuzawa_caseA_const_le :
    192 * Real.exp 1 * Real.exp 3 * (48 * (58 * Real.exp 300) ^ 2) ^ (3 / 2 : ℝ) ≤
      Real.exp 1900 := by
  have h48 : (48 : ℝ) ≤ Real.exp 4 := by
    simpa using nat_le_exp_of_pow (n := 48) (m := 4) (by norm_num)
  have h192 : (192 : ℝ) ≤ Real.exp 6 := by
    simpa using nat_le_exp_of_pow (n := 192) (m := 6) (by norm_num)
  have hbase : 48 * (58 * Real.exp 300) ^ 2 ≤ Real.exp 614 := by
    calc 48 * (58 * Real.exp 300) ^ 2
        ≤ Real.exp 4 * (Real.exp 305) ^ 2 := by
          gcongr; exact const_disk_le
      _ = Real.exp 4 * Real.exp 610 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp 614 := by rw [← Real.exp_add]; norm_num
  have hpow : (48 * (58 * Real.exp 300) ^ 2) ^ (3 / 2 : ℝ) ≤ Real.exp 921 := by
    calc (48 * (58 * Real.exp 300) ^ 2) ^ (3 / 2 : ℝ)
        ≤ (Real.exp 614) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = Real.exp 921 := by rw [← Real.exp_mul]; norm_num
  calc 192 * Real.exp 1 * Real.exp 3 * (48 * (58 * Real.exp 300) ^ 2) ^ (3 / 2 : ℝ)
      ≤ Real.exp 6 * Real.exp 1 * Real.exp 3 * Real.exp 921 := by gcongr
    _ = Real.exp 931 := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ Real.exp 1900 := Real.exp_le_exp.mpr (by norm_num)

private lemma tatuzawa_caseB_const_le :
    512 * 343 * Real.exp 1 * (48 * 256 ^ 2 * (58 * Real.exp 300) ^ 4) ^ (3 / 2 : ℝ) ≤
      Real.exp 1900 := by
  have h48 : (48 : ℝ) ≤ Real.exp 4 := by
    simpa using nat_le_exp_of_pow (n := 48) (m := 4) (by norm_num)
  have h256 : (256 : ℝ) ≤ Real.exp 6 := by
    simpa using nat_le_exp_of_pow (n := 256) (m := 6) (by norm_num)
  have h512 : (512 : ℝ) ≤ Real.exp 7 := by
    simpa using nat_le_exp_of_pow (n := 512) (m := 7) (by norm_num)
  have h343 : (343 : ℝ) ≤ Real.exp 6 := by
    simpa using nat_le_exp_of_pow (n := 343) (m := 6) (by norm_num)
  have hbase : 48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4 ≤ Real.exp 1236 := by
    calc 48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4
        ≤ Real.exp 4 * (Real.exp 6) ^ 2 * (Real.exp 305) ^ 4 := by
          gcongr; exact const_disk_le
      _ = Real.exp 4 * Real.exp 12 * Real.exp 1220 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp 1236 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hpow : (48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4) ^ (3 / 2 : ℝ) ≤ Real.exp 1854 := by
    calc (48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4) ^ (3 / 2 : ℝ)
        ≤ (Real.exp 1236) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = Real.exp 1854 := by rw [← Real.exp_mul]; norm_num
  calc 512 * 343 * Real.exp 1 * (48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4) ^ (3 / 2 : ℝ)
      ≤ Real.exp 7 * Real.exp 6 * Real.exp 1 * Real.exp 1854 := by gcongr
    _ = Real.exp 1868 := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ Real.exp 1900 := Real.exp_le_exp.mpr (by norm_num)

private lemma tatuzawa_dedekindZeta_residue_pair_ordered
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (F₁ F₂ : Type) [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    (hF₁ : Module.finrank ℚ F₁ = 2) (hF₂ : Module.finrank ℚ F₂ = 2)
    (hne : discr F₁ ≠ discr F₂)
    (hle : (discr F₁).natAbs ≤ (discr F₂).natAbs) :
    tatuzawaConst δ / ((discr F₁).natAbs : ℝ) ^ δ ≤ dedekindZeta_residue F₁ ∨
      tatuzawaConst δ / ((discr F₂).natAbs : ℝ) ^ δ ≤ dedekindZeta_residue F₂ := by
  set D₁ : ℝ := ((discr F₁).natAbs : ℝ)
  set D₂ : ℝ := ((discr F₂).natAbs : ℝ)
  have hD₁_ge1 : 1 ≤ D₁ := by dsimp [D₁]; exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F₁)
  have hD₂_ge1 : 1 ≤ D₂ := by dsimp [D₂]; exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F₂)
  have hD₁_pos : 0 < D₁ := by linarith
  have hD₂_pos : 0 < D₂ := by linarith
  have hD₁_le_D₂ : D₁ ≤ D₂ := by dsimp [D₁, D₂]; exact_mod_cast hle
  have hlogD₁_nn : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁_ge1
  have hlogD₂_nn : 0 ≤ Real.log D₂ := Real.log_nonneg hD₂_ge1
  set α : ℝ := min (δ / 96) (1 / (4 * (1 + Real.log D₁)))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le_δ : α ≤ δ / 96 := min_le_left _ _
  have hα_le_log : α ≤ 1 / (4 * (1 + Real.log D₁)) := min_le_right _ _
  have hα_le_quarter : α ≤ 1 / 4 := by linarith
  by_cases hzero : ∃ β₁ : ℝ, 1 - α ≤ β₁ ∧ β₁ < 1 ∧ dedekindZetaCont F₁ (β₁ : ℂ) = 0
  · -- Case B: `ζ_{F₁}` has a real zero `β₁ ∈ [1 - α, 1)`. Bound `κ_{F₂}` via `L = F₁ F₂`.
    right
    obtain ⟨β₁, hβ₁_lo, hβ₁_hi, hζ₁⟩ := hzero
    have hβ₁_pos : 0 < β₁ := by linarith
    have hβ₁_ge34 : 3 / 4 ≤ β₁ := by linarith
    have h1β₁_pos : 0 < 1 - β₁ := by linarith
    have h1β₁_le_α : 1 - β₁ ≤ α := by linarith
    have h1β₁_le_δ : 1 - β₁ ≤ δ / 96 := h1β₁_le_α.trans hα_le_δ
    have hβ₁_log : 1 - 1 / (4 * (1 + Real.log D₁)) ≤ β₁ := by linarith
    obtain ⟨L, _, _, hfinL, hdiscrL_le, hzero_inh, K₂, _, _, hfinK₂, hdiscrK₂_le, hres_fac⟩ :=
      exists_biquadratic_field_of_discr_ne F₁ F₂ hF₁ hF₂ hne
    have hζL : (dedekindZetaCont L (β₁ : ℂ)).re ≤ 0 := by
      rw [hzero_inh β₁ hβ₁_pos hβ₁_hi hζ₁, Complex.zero_re]
    have hSL := siegel_lang_residue_lower_bound_explicit L hβ₁_ge34 hβ₁_hi hζL
    rw [hfinL] at hSL
    have hDL_pos : (0 : ℝ) < ((discr L).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero L)
    have hDL_le : ((discr L).natAbs : ℝ) ≤ 256 * D₂ ^ 4 := by
      have h1 : ((discr L).natAbs : ℝ) ≤ 256 * D₁ ^ 2 * D₂ ^ 2 := by
        dsimp [D₁, D₂]; exact_mod_cast hdiscrL_le
      have hsq : D₁ ^ 2 ≤ D₂ ^ 2 := pow_le_pow_left₀ hD₁_pos.le hD₁_le_D₂ 2
      nlinarith
    have hbase_le :
        48 * ((58 * Real.exp 300) ^ 4 * ((discr L).natAbs : ℝ) ^ 2) ≤
          (48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4) * D₂ ^ 8 := by
      have hsq : ((discr L).natAbs : ℝ) ^ 2 ≤ (256 * D₂ ^ 4) ^ 2 :=
        pow_le_pow_left₀ hDL_pos.le hDL_le 2
      have hC4 : 0 ≤ (58 * Real.exp 300) ^ 4 := by positivity
      nlinarith
    set A : ℝ := 48 * (256 : ℝ) ^ 2 * (58 * Real.exp 300) ^ 4
    have hA_ge1 : 1 ≤ A := by
      dsimp [A]
      have h1 : (1 : ℝ) ≤ 58 * Real.exp 300 := by
        have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 300); linarith
      have h4 : (1 : ℝ) ≤ (58 * Real.exp 300) ^ 4 := one_le_pow₀ h1
      nlinarith
    have hA_pos : 0 < A := by linarith
    have hrpow_L : A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2)) ≤
        (48 * ((58 * Real.exp 300) ^ 4 * ((discr L).natAbs : ℝ) ^ 2)) ^ (-6 * (1 - β₁)) := by
      have h1 : (A * D₂ ^ 8) ^ (-6 * (1 - β₁)) ≤
          (48 * ((58 * Real.exp 300) ^ 4 * ((discr L).natAbs : ℝ) ^ 2)) ^ (-6 * (1 - β₁)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
      have h2 : (A * D₂ ^ 8) ^ (-6 * (1 - β₁)) =
          A ^ (-6 * (1 - β₁)) * D₂ ^ (-48 * (1 - β₁)) := by
        rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_natCast D₂ 8,
          ← Real.rpow_mul hD₂_pos.le]
        congr 2; ring
      have h3 : A ^ (-(3 / 2 : ℝ)) ≤ A ^ (-6 * (1 - β₁)) :=
        Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)
      have h4 : D₂ ^ (-(δ / 2)) ≤ D₂ ^ (-48 * (1 - β₁)) :=
        Real.rpow_le_rpow_of_exponent_le hD₂_ge1 (by linarith)
      calc A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2))
          ≤ A ^ (-6 * (1 - β₁)) * D₂ ^ (-48 * (1 - β₁)) :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = (A * D₂ ^ 8) ^ (-6 * (1 - β₁)) := h2.symm
        _ ≤ _ := h1
    have hresF₁_ub : dedekindZeta_residue F₁ ≤ 32 * (1 + Real.log D₂) ^ 2 * (1 - β₁) := by
      have hmvt := dedekindZeta_residue_le_of_zero_of_finrank_eq_two hF₁ hβ₁_log hβ₁_hi hζ₁
      have hlog_le : 1 + Real.log D₁ ≤ 1 + Real.log D₂ := by gcongr
      have hsq : (1 + Real.log D₁) ^ 2 ≤ (1 + Real.log D₂) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_le 2
      calc dedekindZeta_residue F₁
          ≤ 32 * (1 + Real.log D₁) ^ 2 * (1 - β₁) := hmvt
        _ ≤ 32 * (1 + Real.log D₂) ^ 2 * (1 - β₁) := by gcongr
    have hresK₂_ub : dedekindZeta_residue K₂ ≤ 8 * (1 + Real.log D₂) := by
      have h1 := NumberField.dedekindZeta_residue_le_two_add_log_discr_of_finrank_eq_two K₂ hfinK₂
      have hDK₂_pos : (0 : ℝ) < ((discr K₂).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K₂)
      have hDK₂_le : ((discr K₂).natAbs : ℝ) ≤ 256 * D₂ ^ 4 :=
        (show ((discr K₂).natAbs : ℝ) ≤ ((discr L).natAbs : ℝ) by
          exact_mod_cast hdiscrK₂_le).trans hDL_le
      have hlog256 : Real.log 256 ≤ 6 := by
        have h256 : (256 : ℝ) ≤ Real.exp 6 := by
          simpa using nat_le_exp_of_pow (n := 256) (m := 6) (by norm_num)
        calc Real.log 256 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) h256
          _ = 6 := Real.log_exp 6
      have hlog_le : Real.log ((discr K₂).natAbs : ℝ) ≤ 6 + 4 * Real.log D₂ := by
        calc Real.log ((discr K₂).natAbs : ℝ)
            ≤ Real.log (256 * D₂ ^ 4) := Real.log_le_log hDK₂_pos hDK₂_le
          _ = Real.log 256 + Real.log (D₂ ^ 4) := Real.log_mul (by norm_num) (by positivity)
          _ = Real.log 256 + 4 * Real.log D₂ := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 6 + 4 * Real.log D₂ := by linarith
      linarith
    have hlog3_ub : (1 + Real.log D₂) ^ 3 ≤ (343 / δ ^ 3) * D₂ ^ (δ / 2) := by
      have h1 := one_add_log_le_mul_rpow (a := δ / 6) (by positivity) hD₂_ge1
      have hcoef : 1 + 1 / (δ / 6) ≤ 7 / δ := by
        rw [one_div_div, add_div' _ _ _ hδ0.ne']
        exact div_le_div_of_nonneg_right (by linarith) hδ0.le
      have h2 : 1 + Real.log D₂ ≤ (7 / δ) * D₂ ^ (δ / 6) :=
        h1.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
      calc (1 + Real.log D₂) ^ 3
          ≤ ((7 / δ) * D₂ ^ (δ / 6)) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
        _ = (343 / δ ^ 3) * (D₂ ^ (δ / 6)) ^ 3 := by ring
        _ = (343 / δ ^ 3) * D₂ ^ (δ / 2) := by
            rw [← Real.rpow_natCast (D₂ ^ (δ / 6)) 3, ← Real.rpow_mul hD₂_pos.le]
            congr 2; ring
    have hresL_lb : ((1 - β₁) / (2 * Real.exp 1)) * (A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2))) ≤
        dedekindZeta_residue L :=
      (mul_le_mul_of_nonneg_left hrpow_L (by positivity)).trans hSL
    have hresL_ub : dedekindZeta_residue L ≤
        (1 - β₁) * (256 * (1 + Real.log D₂) ^ 3) * dedekindZeta_residue F₂ := by
      rw [hres_fac, mul_right_comm (dedekindZeta_residue F₁)]
      have hF₂_pos : 0 < dedekindZeta_residue F₂ := dedekindZeta_residue_pos F₂
      have hK₂_pos : 0 < dedekindZeta_residue K₂ := dedekindZeta_residue_pos K₂
      have hprod : dedekindZeta_residue F₁ * dedekindZeta_residue K₂ ≤
          (32 * (1 + Real.log D₂) ^ 2 * (1 - β₁)) * (8 * (1 + Real.log D₂)) :=
        mul_le_mul hresF₁_ub hresK₂_ub hK₂_pos.le (by positivity)
      have hprod2 : dedekindZeta_residue F₁ * dedekindZeta_residue K₂ * dedekindZeta_residue F₂ ≤
          ((32 * (1 + Real.log D₂) ^ 2 * (1 - β₁)) * (8 * (1 + Real.log D₂))) *
            dedekindZeta_residue F₂ :=
        mul_le_mul_of_nonneg_right hprod hF₂_pos.le
      have hrhs :
          ((32 * (1 + Real.log D₂) ^ 2 * (1 - β₁)) * (8 * (1 + Real.log D₂))) *
            dedekindZeta_residue F₂ =
          (1 - β₁) * (256 * (1 + Real.log D₂) ^ 3) * dedekindZeta_residue F₂ := by ring
      exact hprod2.trans_eq hrhs
    have hcancel : (1 / (2 * Real.exp 1)) * (A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2))) ≤
        256 * (1 + Real.log D₂) ^ 3 * dedekindZeta_residue F₂ := by
      have hcomb := hresL_lb.trans hresL_ub
      have hrew : (1 - β₁) * ((1 / (2 * Real.exp 1)) * (A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2)))) ≤
          (1 - β₁) * (256 * (1 + Real.log D₂) ^ 3 * dedekindZeta_residue F₂) := by
        calc
          (1 - β₁) * ((1 / (2 * Real.exp 1)) * (A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2))))
            = ((1 - β₁) / (2 * Real.exp 1)) * (A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2))) := by ring
          _ ≤ (1 - β₁) * (256 * (1 + Real.log D₂) ^ 3) * dedekindZeta_residue F₂ := hcomb
          _ = (1 - β₁) * (256 * (1 + Real.log D₂) ^ 3 * dedekindZeta_residue F₂) := by ring
      exact le_of_mul_le_mul_left hrew h1β₁_pos
    have hF₂_pos : 0 < dedekindZeta_residue F₂ := dedekindZeta_residue_pos F₂
    have hstep : (1 / (2 * Real.exp 1)) * (A ^ (-(3 / 2 : ℝ)) * D₂ ^ (-(δ / 2))) ≤
        (256 * (343 / δ ^ 3) * D₂ ^ (δ / 2)) * dedekindZeta_residue F₂ := by
      refine hcancel.trans ?_
      have h1 : 256 * (1 + Real.log D₂) ^ 3 ≤ 256 * ((343 / δ ^ 3) * D₂ ^ (δ / 2)) := by gcongr
      calc 256 * (1 + Real.log D₂) ^ 3 * dedekindZeta_residue F₂
          ≤ (256 * ((343 / δ ^ 3) * D₂ ^ (δ / 2))) * dedekindZeta_residue F₂ :=
            mul_le_mul_of_nonneg_right h1 hF₂_pos.le
        _ = (256 * (343 / δ ^ 3) * D₂ ^ (δ / 2)) * dedekindZeta_residue F₂ := by ring
    have hconst : 512 * 343 * Real.exp 1 * A ^ (3 / 2 : ℝ) ≤ Real.exp 1900 :=
      tatuzawa_caseB_const_le
    rw [tatuzawaConst_def, div_le_iff₀ (Real.rpow_pos_of_pos hD₂_pos δ)]
    have hD_split : D₂ ^ (δ / 2) * D₂ ^ (δ / 2) = D₂ ^ δ := by
      rw [← Real.rpow_add hD₂_pos]; congr 1; ring
    have hD_neg : D₂ ^ (-(δ / 2)) = (D₂ ^ (δ / 2))⁻¹ := Real.rpow_neg hD₂_pos.le _
    have hA_neg : A ^ (-(3 / 2 : ℝ)) = (A ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hA_pos.le _
    rw [hD_neg, hA_neg] at hstep
    have hlhs_eq :
        (1 / (2 * Real.exp 1)) * ((A ^ (3 / 2 : ℝ))⁻¹ * (D₂ ^ (δ / 2))⁻¹) =
          (2 * Real.exp 1 * A ^ (3 / 2 : ℝ) * D₂ ^ (δ / 2))⁻¹ := by
      rw [one_div]
      symm
      rw [mul_inv, mul_inv, mul_assoc]
    have hpos_den : 0 < 2 * Real.exp 1 * A ^ (3 / 2 : ℝ) * D₂ ^ (δ / 2) := by positivity
    rw [hlhs_eq, inv_le_iff_one_le_mul₀' hpos_den] at hstep
    have hrhs_eq :
        (2 * Real.exp 1 * A ^ (3 / 2 : ℝ) * D₂ ^ (δ / 2)) *
          ((256 * (343 / δ ^ 3) * D₂ ^ (δ / 2)) * dedekindZeta_residue F₂) =
          (512 * 343 * Real.exp 1 * A ^ (3 / 2 : ℝ)) *
            (dedekindZeta_residue F₂ * D₂ ^ δ) / δ ^ 3 := by
      rw [← hD_split]
      have hδ3 : δ ^ 3 ≠ 0 := by positivity
      field_simp [hδ3]
      ring
    rw [hrhs_eq, one_le_div (by positivity)] at hstep
    have hmul2 : δ ^ 3 ≤ Real.exp 1900 * (dedekindZeta_residue F₂ * D₂ ^ δ) :=
      hstep.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
    rw [Real.exp_neg]
    calc δ ^ 3 * (Real.exp 1900)⁻¹
        = δ ^ 3 / Real.exp 1900 := by ring
      _ ≤ dedekindZeta_residue F₂ * D₂ ^ δ :=
          (div_le_iff₀ (Real.exp_pos 1900)).mpr (by linarith)
  · -- Case A: `ζ_{F₁}` has no real zero in `[1 - α, 1)`. Bound `κ_{F₁}` directly.
    left
    push Not at hzero
    have hneg : (dedekindZetaCont F₁ ((1 - α : ℝ) : ℂ)).re ≤ 0 :=
      (dedekindZetaCont_real_neg_of_no_zero hα_pos (by linarith) hzero).le
    have hSL := siegel_lang_residue_lower_bound_explicit F₁
      (β := 1 - α) (by linarith) (by linarith) hneg
    rw [hF₁] at hSL
    have h1m : 1 - (1 - α) = α := by ring
    rw [h1m] at hSL
    set A₁ : ℝ := 48 * (58 * Real.exp 300) ^ 2
    have hA₁_ge1 : 1 ≤ A₁ := by
      dsimp [A₁]
      have h1 : (1 : ℝ) ≤ 58 * Real.exp 300 := by
        have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 300); linarith
      have h2 : (1 : ℝ) ≤ (58 * Real.exp 300) ^ 2 := one_le_pow₀ h1
      nlinarith
    have hA₁_pos : 0 < A₁ := by linarith
    have hsplit : (48 * ((58 * Real.exp 300) ^ 2 * D₁ ^ 2)) ^ (-6 * α) =
        A₁ ^ (-6 * α) * D₁ ^ (-12 * α) := by
      have heq : 48 * ((58 * Real.exp 300) ^ 2 * D₁ ^ 2) = A₁ * D₁ ^ 2 := by dsimp [A₁]; ring
      rw [heq, Real.mul_rpow hA₁_pos.le (by positivity), ← Real.rpow_natCast D₁ 2,
        ← Real.rpow_mul hD₁_pos.le]
      congr 2; ring
    have hA₁_lb : A₁ ^ (-(3 / 2 : ℝ)) ≤ A₁ ^ (-6 * α) :=
      Real.rpow_le_rpow_of_exponent_le hA₁_ge1 (by linarith)
    have hD₁_lb : Real.exp (-3) ≤ D₁ ^ (-12 * α) := by
      rw [Real.rpow_def_of_pos hD₁_pos]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log D₁ * (12 * α) ≤ 3 := by
        have hdiv : 12 * α ≤ 3 / (1 + Real.log D₁) := by
          calc 12 * α ≤ 12 * (1 / (4 * (1 + Real.log D₁))) :=
                mul_le_mul_of_nonneg_left hα_le_log (by norm_num)
            _ = 3 / (1 + Real.log D₁) := by
              have hne0 : 1 + Real.log D₁ ≠ 0 := by linarith only [hlogD₁_nn]
              field_simp [hne0]
              norm_num
        calc Real.log D₁ * (12 * α)
            ≤ Real.log D₁ * (3 / (1 + Real.log D₁)) :=
              mul_le_mul_of_nonneg_left hdiv hlogD₁_nn
          _ = 3 * (Real.log D₁ / (1 + Real.log D₁)) := by ring
          _ ≤ 3 * 1 := by
              gcongr
              exact (div_le_one (by linarith only [hlogD₁_nn])).mpr (by linarith only [hlogD₁_nn])
          _ = 3 := mul_one 3
      linarith only [h1]
    have hα_lb : (δ / 96) * D₁ ^ (-δ) ≤ α := by
      apply le_min
      · have hle1 : D₁ ^ (-δ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hD₁_ge1 (by linarith only [hδ0])
        calc (δ / 96) * D₁ ^ (-δ) ≤ (δ / 96) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = δ / 96 := mul_one _
      · have h1 := one_add_log_le_mul_rpow hδ0 hD₁_ge1
        have hcoef : 1 + 1 / δ ≤ 2 / δ := by
          rw [add_div' _ _ _ hδ0.ne']
          exact div_le_div_of_nonneg_right (by linarith only [hδ1]) hδ0.le
        have h2 : 1 + Real.log D₁ ≤ (2 / δ) * D₁ ^ δ :=
          h1.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
        rw [Real.rpow_neg hD₁_pos.le, le_div_iff₀ (by positivity)]
        have hDδ_pos : 0 < D₁ ^ δ := Real.rpow_pos_of_pos hD₁_pos δ
        have h3 : (δ / 96) * (D₁ ^ δ)⁻¹ * (4 * (1 + Real.log D₁)) ≤
            (δ / 96) * (D₁ ^ δ)⁻¹ * (4 * ((2 / δ) * D₁ ^ δ)) := by gcongr
        have h4 : (δ / 96) * (D₁ ^ δ)⁻¹ * (4 * ((2 / δ) * D₁ ^ δ)) = 1 / 12 := by
          field_simp [hδ0.ne', hDδ_pos.ne']; ring
        linarith only [h3, h4]
    have hres_lb : (δ / (192 * Real.exp 1)) * D₁ ^ (-δ) *
        (A₁ ^ (-(3 / 2 : ℝ)) * Real.exp (-3)) ≤ dedekindZeta_residue F₁ := by
      have h1 : (δ / (192 * Real.exp 1)) * D₁ ^ (-δ) ≤ α / (2 * Real.exp 1) := by
        calc (δ / (192 * Real.exp 1)) * D₁ ^ (-δ)
            = ((δ / 96) * D₁ ^ (-δ)) / (2 * Real.exp 1) := by ring
          _ ≤ α / (2 * Real.exp 1) := div_le_div_of_nonneg_right hα_lb (by positivity)
      have h2 : A₁ ^ (-(3 / 2 : ℝ)) * Real.exp (-3) ≤ A₁ ^ (-6 * α) * D₁ ^ (-12 * α) :=
        mul_le_mul hA₁_lb hD₁_lb (Real.exp_pos _).le (by positivity)
      calc (δ / (192 * Real.exp 1)) * D₁ ^ (-δ) * (A₁ ^ (-(3 / 2 : ℝ)) * Real.exp (-3))
          ≤ (α / (2 * Real.exp 1)) * (A₁ ^ (-6 * α) * D₁ ^ (-12 * α)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (α / (2 * Real.exp 1)) * (48 * ((58 * Real.exp 300) ^ 2 * D₁ ^ 2)) ^ (-6 * α) := by
            rw [hsplit]
        _ ≤ dedekindZeta_residue F₁ := hSL
    have hδ_pow : δ ^ 3 ≤ δ := by
      have hsq : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
      nlinarith only [hδ0, hsq]
    have hconst : 192 * Real.exp 1 * Real.exp 3 * A₁ ^ (3 / 2 : ℝ) ≤ Real.exp 1900 :=
      tatuzawa_caseA_const_le
    rw [tatuzawaConst_def, Real.exp_neg, div_eq_mul_inv, ← Real.rpow_neg hD₁_pos.le]
    have hinv_le : (Real.exp 1900)⁻¹ ≤
        (192 * Real.exp 1 * Real.exp 3 * A₁ ^ (3 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hconst
    have heq : (δ / (192 * Real.exp 1)) * D₁ ^ (-δ) * (A₁ ^ (-(3 / 2 : ℝ)) * Real.exp (-3)) =
        δ * (192 * Real.exp 1 * Real.exp 3 * A₁ ^ (3 / 2 : ℝ))⁻¹ * D₁ ^ (-δ) := by
      rw [Real.rpow_neg hA₁_pos.le, Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne', (Real.exp_pos 3).ne',
        (Real.rpow_pos_of_pos hA₁_pos (3 / 2)).ne']
    rw [heq] at hres_lb
    calc δ ^ 3 * (Real.exp 1900)⁻¹ * D₁ ^ (-δ)
        ≤ δ * (192 * Real.exp 1 * Real.exp 3 * A₁ ^ (3 / 2 : ℝ))⁻¹ * D₁ ^ (-δ) := by
          gcongr
      _ ≤ dedekindZeta_residue F₁ := hres_lb

private lemma discr_quadraticAlgebra_eq_of_isFundamentalDiscr {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] :
    NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D := by
  have hmod := hD.emod_four_eq_zero_or_one
  let O := TauCeti.QuadraticOrder.numberFieldOrder D hmod
  have hmax : O =
      TauCeti.GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff D hmod).mpr hD
  have hidx : O.index = 1 := O.index_eq_one_iff.mpr hmax
  have hdisc := O.discr_eq_index_sq_mul
  rw [TauCeti.QuadraticOrder.numberFieldOrder_discr, hidx] at hdisc
  simpa using hdisc.symm

private lemma lFunction_fundamentalDiscriminantCharCast_congr {D₁ D₂ : ℤ}
    [NeZero D₁.natAbs] [NeZero D₂.natAbs] (h₁ : Int.IsFundamentalDiscr D₁)
    (h₂ : Int.IsFundamentalDiscr D₂) (heq : D₁ = D₂) (s : ℂ) :
    (fundamentalDiscriminantCharCast ℂ D₁ h₁).LFunction s =
      (fundamentalDiscriminantCharCast ℂ D₂ h₂).LFunction s := by
  subst heq
  rfl

private lemma exists_quadraticField_discr_eq_and_residue_eq {D : ℤ}
    [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧
      NumberField.discr K = D ∧
      NumberField.dedekindZeta_residue K =
        ((fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re := by
  have hnsqZ : ¬ IsSquare D := fun h ↦ hD.not_isSquare_rat hD1 (h.map (Int.castRingHom ℚ))
  have : Fact (¬ IsSquare D) := ⟨hnsqZ⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr K = D := discr_quadraticAlgebra_eq_of_isFundamentalDiscr hD
  refine ⟨K, inferInstance, inferInstance, hdeg, hdiscr, ?_⟩
  have hres := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one (K := K) hdeg
  have hchar :
      (fundamentalDiscriminantChar (NumberField.discr K)
        (isFundamentalDiscr_discr hdeg)).ringHomComp (Int.castRingHom ℂ) =
      fundamentalDiscriminantCharCast ℂ (NumberField.discr K) (isFundamentalDiscr_discr hdeg) := by
    ext a
    simp [fundamentalDiscriminantCharCast_apply]
  rw [hchar] at hres
  have h1 := hres.trans (lFunction_fundamentalDiscriminantCharCast_congr _ hD hdiscr 1)
  have h2 := congrArg Complex.re h1
  simpa using h2

/-- **Explicit pairwise Tatuzawa lower bound on quadratic `L(1, χ_D)`**: for every `δ ∈ (0, 1 / 2]`
and every pair of distinct fundamental discriminants `D₁ ≠ D₂` (both `≠ 1`), at least one of
`D₁, D₂` satisfies `tatuzawaConst δ / |D_i|^δ ≤ (L(1, χ_{D_i})).re`. -/
theorem tatuzawa_LFunction_one_pair
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {D₁ D₂ : ℤ} [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (hD₁ : Int.IsFundamentalDiscr D₁) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hD₁_ne : D₁ ≠ 1) (hD₂_ne : D₂ ≠ 1) (hne : D₁ ≠ D₂) :
    tatuzawaConst δ / (D₁.natAbs : ℝ) ^ δ ≤
        ((fundamentalDiscriminantCharCast ℂ D₁ hD₁).LFunction 1).re ∨
      tatuzawaConst δ / (D₂.natAbs : ℝ) ^ δ ≤
        ((fundamentalDiscriminantCharCast ℂ D₂ hD₂).LFunction 1).re := by
  obtain ⟨F₁, _, _, hF₁, hdiscr₁, hres₁⟩ :=
    exists_quadraticField_discr_eq_and_residue_eq hD₁ hD₁_ne
  obtain ⟨F₂, _, _, hF₂, hdiscr₂, hres₂⟩ :=
    exists_quadraticField_discr_eq_and_residue_eq hD₂ hD₂_ne
  rw [← hres₁, ← hres₂, ← hdiscr₁, ← hdiscr₂]
  have hne' : discr F₁ ≠ discr F₂ := by rwa [hdiscr₁, hdiscr₂]
  rcases le_total (discr F₁).natAbs (discr F₂).natAbs with hle | hle
  · exact tatuzawa_dedekindZeta_residue_pair_ordered hδ0 hδ1 F₁ F₂ hF₁ hF₂ hne' hle
  · exact (tatuzawa_dedekindZeta_residue_pair_ordered hδ0 hδ1 F₂ F₁ hF₂ hF₁ hne'.symm hle).symm

/-- **Explicit pairwise Tatuzawa lower bound on quadratic Dedekind zeta residues** (universe-
polymorphic): for every `δ ∈ (0, 1 / 2]` and any two quadratic number fields `F₁, F₂` with
`discr F₁ ≠ discr F₂`, at least one satisfies
`tatuzawaConst δ / |d_{F_i}|^δ ≤ dedekindZeta_residue F_i`. -/
theorem tatuzawa_dedekindZeta_residue_pair
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (F₁ : Type*) [Field F₁] [NumberField F₁]
    (F₂ : Type*) [Field F₂] [NumberField F₂]
    (hF₁ : Module.finrank ℚ F₁ = 2) (hF₂ : Module.finrank ℚ F₂ = 2)
    (hne : discr F₁ ≠ discr F₂) :
    tatuzawaConst δ / ((discr F₁).natAbs : ℝ) ^ δ ≤ dedekindZeta_residue F₁ ∨
      tatuzawaConst δ / ((discr F₂).natAbs : ℝ) ^ δ ≤ dedekindZeta_residue F₂ := by
  have hD₁ : Int.IsFundamentalDiscr (discr F₁) := isFundamentalDiscr_discr hF₁
  have hD₂ : Int.IsFundamentalDiscr (discr F₂) := isFundamentalDiscr_discr hF₂
  have : NeZero (discr F₁).natAbs := hD₁.neZero_natAbs
  have : NeZero (discr F₂).natAbs := hD₂.neZero_natAbs
  have hD₁_ne : discr F₁ ≠ 1 := fun h1 ↦ by
    have hgt := NumberField.abs_discr_gt_two (K := F₁) (by omega)
    rw [h1] at hgt
    norm_num at hgt
  have hD₂_ne : discr F₂ ≠ 1 := fun h1 ↦ by
    have hgt := NumberField.abs_discr_gt_two (K := F₂) (by omega)
    rw [h1] at hgt
    norm_num at hgt
  have hres₁ : dedekindZeta_residue F₁ =
      ((fundamentalDiscriminantCharCast ℂ (discr F₁) hD₁).LFunction 1).re := by
    have h := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one (K := F₁) hF₁
    have hchar :
        (fundamentalDiscriminantChar (discr F₁) hD₁).ringHomComp (Int.castRingHom ℂ) =
        fundamentalDiscriminantCharCast ℂ (discr F₁) hD₁ := by
      ext a; simp [fundamentalDiscriminantCharCast_apply]
    rw [hchar] at h
    simpa using congrArg Complex.re h
  have hres₂ : dedekindZeta_residue F₂ =
      ((fundamentalDiscriminantCharCast ℂ (discr F₂) hD₂).LFunction 1).re := by
    have h := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one (K := F₂) hF₂
    have hchar :
        (fundamentalDiscriminantChar (discr F₂) hD₂).ringHomComp (Int.castRingHom ℂ) =
        fundamentalDiscriminantCharCast ℂ (discr F₂) hD₂ := by
      ext a; simp [fundamentalDiscriminantCharCast_apply]
    rw [hchar] at h
    simpa using congrArg Complex.re h
  rw [hres₁, hres₂]
  exact tatuzawa_LFunction_one_pair hδ0 hδ1 hD₁ hD₂ hD₁_ne hD₂_ne hne

/-! ### Part 3: Effective One-Exception Tatuzawa Bounds -/

/-- **Effective Tatuzawa one-exception lower bound for fundamental discriminants**: for every
`δ ∈ (0, 1 / 2]`, there exists at most one exceptional fundamental discriminant `D_exc` such that
every fundamental discriminant `D ≠ 1` with `D ≠ D_exc` satisfies
`tatuzawaConst δ / |D|^δ ≤ (L(1, χ_D)).re`. -/
theorem exists_atMostOne_exceptional_fundamentalDiscr_LFunction_one
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ D_exc : ℤ, ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D),
      D ≠ 1 → D ≠ D_exc →
      tatuzawaConst δ / (D.natAbs : ℝ) ^ δ ≤
        ((fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re := by
  by_cases hex : ∃ (D₀ : ℤ) (_ : NeZero D₀.natAbs) (hD₀ : Int.IsFundamentalDiscr D₀),
      D₀ ≠ 1 ∧
      ((fundamentalDiscriminantCharCast ℂ D₀ hD₀).LFunction 1).re <
        tatuzawaConst δ / (D₀.natAbs : ℝ) ^ δ
  · obtain ⟨D₀, _, hD₀, hD₀_ne, hlt⟩ := hex
    refine ⟨D₀, fun D _ hD hD_ne hne ↦ ?_⟩
    rcases tatuzawa_LFunction_one_pair hδ0 hδ1 hD₀ hD hD₀_ne hD_ne hne.symm with h | h
    · linarith
    · exact h
  · push Not at hex
    exact ⟨0, fun D _ hD hD_ne _ ↦ hex D _ hD hD_ne⟩

/-- **Effective Tatuzawa one-exception lower bound for odd prime discriminants**: for every
`δ ∈ (0, 1 / 2]`, there exists at most one exceptional odd prime `p_exc` such that every odd prime
`p ≠ p_exc` satisfies `tatuzawaConst δ / p^δ ≤ (L(1, χ_{p*})).re`, where
`p* = oddPrimeDiscriminant p = (-1)^((p - 1) / 2) p`. -/
theorem exists_atMostOne_exceptional_oddPrime_LFunction_one
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ p_exc : ℕ, ∀ (p : ℕ), p.Prime → p ≠ 2 →
      [NeZero (oddPrimeDiscriminant p).natAbs] →
      ∀ (hD : Int.IsFundamentalDiscr (oddPrimeDiscriminant p)),
      p ≠ p_exc →
      tatuzawaConst δ / (p : ℝ) ^ δ ≤
        ((fundamentalDiscriminantCharCast ℂ (oddPrimeDiscriminant p) hD).LFunction 1).re := by
  obtain ⟨D_exc, hexc⟩ := exists_atMostOne_exceptional_fundamentalDiscr_LFunction_one hδ0 hδ1
  refine ⟨D_exc.natAbs, fun p hp _ _ hD hp_ne ↦ ?_⟩
  have hnatAbs : (oddPrimeDiscriminant p).natAbs = p := oddPrimeDiscriminant_natAbs p
  have hD_ne1 : oddPrimeDiscriminant p ≠ 1 := by
    intro h1
    have := congrArg Int.natAbs h1
    rw [hnatAbs] at this
    exact hp.ne_one this
  have hD_ne_exc : oddPrimeDiscriminant p ≠ D_exc := by
    intro heq
    apply hp_ne
    rw [← hnatAbs, heq]
  simpa [hnatAbs] using hexc (oddPrimeDiscriminant p) hD hD_ne1 hD_ne_exc

end NumberField.BrauerSiegel

end
