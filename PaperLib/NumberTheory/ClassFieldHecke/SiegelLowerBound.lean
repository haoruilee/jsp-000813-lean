module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Positivity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Quantitative Dedekind Zeta Bounds and the Siegel–Lang Residue Lower Bound

This module builds on the Hecke integral representation from
`PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral` to establish three quantitative pillars
for the Brauer–Siegel theorem:

1. **Real Euler-product comparison** (`dedekindZeta_real_le_riemannZeta_pow`,
   `riemannZeta_real_le`): for every number field `K` and real `σ > 1`,
   `1 ≤ ζ_K(σ) ≤ ζ(σ)^[K : ℚ]` and `ζ(1 + α) ≤ 1 + 1 / α` for `α > 0`.
2. **Unconditional residue upper bound and uniform disk bound**
   (`exists_dedekindZeta_residue_le`, `exists_norm_dedekindZetaMulSubOne_le`):
   there exist universal constants `M₁ ≥ 1` and `C₁ ≥ 58` such that for every number field `K`,
   `κ_K ≤ 2 * |d_K|^(α / 2) * (2 * M₁ / α)^[K : ℚ]` for all `α ∈ (0, 1]`, and
   `‖(s - 1) ζ_K(s)‖ ≤ C₁^[K : ℚ] * |d_K|²` on the closed disk `‖s - 2‖ ≤ 3 / 2`.
3. **The Siegel–Lang key lemma** (`siegel_lang_residue_lower_bound`):
   for every number field `K` and real `β ∈ [3 / 4, 1)` with `ζ_K(β) ≤ 0`,
   `((1 - β) / (2 * e)) * (C₂^[K : ℚ] * |d_K|²)^(-6 * (1 - β)) ≤ κ_K`.

## References

* S. Lang, *Algebraic Number Theory*, Chapter XVI, §1 (Siegel's theorem).
* C. L. Siegel, *Über die Classenzahl quadratischer Zahlkörper*, Acta Arith. 1 (1935), 83–86.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.Hecke
  NumberField.InfinitePlace Set TauCeti
open scoped ComplexOrder Nat nonZeroDivisors NumberField Real Topology

namespace NumberField.BrauerSiegel

/-! ### Part 1: Elementary Real Bounds on `riemannZeta` and `dedekindZeta` -/

/-- For real `σ > 1`, `riemannZeta σ` is real and positive. -/
theorem riemannZeta_real_pos {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧ 0 < (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (σ : ℂ) =
      (((1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℝ) : ℂ) := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hn, Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ σ) := by
    have h0 := Real.summable_nat_rpow_inv.mpr hσ
    have h1 := h0.comp_injective Nat.succ_injective
    simpa [Function.comp_def, one_div] using h1
  rw [← Complex.ofReal_tsum]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact hsum.tsum_pos (fun n ↦ by positivity) 0 (by norm_num)

/-- Elementary upper bound `ζ(1 + α) ≤ 1 + 1 / α` for real `α > 0`. -/
theorem riemannZeta_real_le {α : ℝ} (hα : 0 < α) :
    (riemannZeta ((1 + α : ℝ) : ℂ)).re ≤ 1 + 1 / α := by
  have hσ : 1 < 1 + α := by linarith
  have hs : 1 < ((1 + α : ℝ) : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ ((1 + α : ℝ) : ℂ) =
      (((1 / ((n : ℝ) + 1) ^ (1 + α) : ℝ) : ℝ) : ℂ) := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hn, Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (1 + α)) := by
    have h0 := Real.summable_nat_rpow_inv.mpr hσ
    simpa [Function.comp_def, one_div] using h0.comp_injective Nat.succ_injective
  refine hsum.tsum_le_of_sum_range_le (fun N ↦ ?_)
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    have hstep : ∀ j : ℕ,
        1 / (((j + 1 : ℕ) : ℝ) + 1) ^ (1 + α) ≤
          (((j : ℝ) + 1) ^ (-α) / α) - (((j : ℝ) + 2) ^ (-α) / α) := fun j ↦ by
      set a : ℝ := (j : ℝ) + 1
      set b : ℝ := (j : ℝ) + 2
      have ha_pos : 0 < a := by positivity
      have hab : a < b := by dsimp [a, b]; linarith
      set g : ℝ → ℝ := fun x ↦ x ^ (-α) / α
      set g' : ℝ → ℝ := fun x ↦ -(x ^ (-(1 + α)))
      have hg_cont : ContinuousOn g (Icc a b) := by
        intro x hx
        have hx0 : x ≠ 0 := (ha_pos.trans_le hx.1).ne'
        exact ((Real.continuousAt_rpow_const x (-α) (Or.inl hx0)).div_const α).continuousWithinAt
      have hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := fun x hx ↦ by
        have hx0 : x ≠ 0 := (ha_pos.trans hx.1).ne'
        have hd := (Real.hasDerivAt_rpow_const (Or.inl hx0) (p := -α)).div_const α
        convert hd using 1
        dsimp [g']
        have hexp : -α - 1 = -(1 + α) := by ring
        rw [hexp]
        field_simp [hα.ne']
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hg_cont hg_deriv
      have hba : b - a = 1 := by dsimp [a, b]; ring
      rw [hba, div_one] at hslope
      have hcb : g a - g b = c ^ (-(1 + α)) := by dsimp [g'] at hslope; linarith
      have hc_pos : 0 < c := ha_pos.trans hc.1
      have hle : b ^ (-(1 + α)) ≤ c ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      rw [← hcb] at hle
      have hb_eq : (((j + 1 : ℕ) : ℝ) + 1) = b := by push_cast [b]; ring
      rw [hb_eq, one_div, ← Real.rpow_neg (by positivity)]
      exact hle
    have htele : ∑ j ∈ Finset.range m,
        ((((j : ℝ) + 1) ^ (-α) / α) - (((j : ℝ) + 2) ^ (-α) / α)) =
        (1 : ℝ) / α - (((m : ℝ) + 1) ^ (-α) / α) := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-α) / α) m
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_add, Nat.cast_one] at h
      convert h using 2 with j
      ring_nf
    have hsum_le : ∑ j ∈ Finset.range m, 1 / (((j + 1 : ℕ) : ℝ) + 1) ^ (1 + α) ≤ 1 / α := by
      calc ∑ j ∈ Finset.range m, 1 / (((j + 1 : ℕ) : ℝ) + 1) ^ (1 + α)
          ≤ ∑ j ∈ Finset.range m,
              ((((j : ℝ) + 1) ^ (-α) / α) - (((j : ℝ) + 2) ^ (-α) / α)) :=
            Finset.sum_le_sum fun j _ ↦ hstep j
        _ = 1 / α - (((m : ℝ) + 1) ^ (-α) / α) := htele
        _ ≤ 1 / α := sub_le_self _ (by positivity)
    linarith

variable {K : Type*} [Field K] [NumberField K]

/-- The unit ideal has absolute norm `1`, so `1 ≤ dedekindZetaCoeff K 1`. -/
private theorem one_le_dedekindZetaCoeff_one : 1 ≤ dedekindZetaCoeff K 1 := by
  rw [← card_normFiber_eq_dedekindZetaCoeff K one_ne_zero, normFiber_one, Finset.card_singleton]

/-- For real `σ > 1`, `dedekindZeta K σ` is real and at least `1`. -/
theorem dedekindZeta_real_ge_one {σ : ℝ} (hσ : 1 < σ) :
    (dedekindZeta K (σ : ℂ)).im = 0 ∧ 1 ≤ (dedekindZeta K (σ : ℂ)).re := by
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  have hsum : LSeriesSummable (fun n ↦ (dedekindZetaCoeff K n : ℂ)) (σ : ℂ) :=
    (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by simpa using hσ)
  have hterm : ∀ n : ℕ,
      LSeries.term (fun k ↦ (dedekindZetaCoeff K k : ℂ)) (σ : ℂ) n =
        (((if n = 0 then (0 : ℝ) else (dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℝ) : ℂ) :=
    fun n ↦ by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hreal_sum : Summable
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ σ) := by
    have hre := Complex.reCLM.summable hsum
    refine hre.congr fun n ↦ ?_
    simp [hterm n]
  have heq : LSeries (fun n ↦ (dedekindZetaCoeff K n : ℂ)) (σ : ℂ) =
      (((∑' n : ℕ, if n = 0 then (0 : ℝ)
        else (dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [heq]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have h1 : (1 : ℝ) ≤ (if (1 : ℕ) = 0 then (0 : ℝ)
      else (dedekindZetaCoeff K 1 : ℝ) / ((1 : ℕ) : ℝ) ^ σ) := by
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Real.one_rpow, div_one]
    exact_mod_cast one_le_dedekindZetaCoeff_one (K := K)
  exact h1.trans (hreal_sum.le_tsum 1 fun n _ ↦ by split_ifs <;> positivity)

/-- **Real Euler-product comparison**: for every number field `K` and real `σ > 1`,
`ζ_K(σ) ≤ ζ(σ)^[K : ℚ]`. -/
theorem dedekindZeta_real_le_riemannZeta_pow {σ : ℝ} (hσ : 1 < σ) :
    (dedekindZeta K (σ : ℂ)).re ≤ (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hζK_prod := dedekindZeta_eulerProduct_hasProd (K := K) hs
  have hζQ_prod := riemannZeta_eulerProduct_hasProd hs
  have hfactor_K : ∀ P : HeightOneSpectrum (𝓞 K),
      (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((((1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹ : ℝ) : ℝ) : ℂ) := fun P ↦ by
    have hN : (0 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := Nat.cast_nonneg _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hN]
    push_cast; rfl
  have hfactor_Q : ∀ p : Nat.Primes,
      (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((((1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ : ℝ) : ℝ) : ℂ) := fun p ↦ by
    have hp : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp]
    push_cast; rfl
  have hterm_Q_ge_one : ∀ p : Nat.Primes, 1 ≤ (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have hp1 : (1 : ℝ) < (p : ℕ) := by linarith
    have hpow_pos : 0 < ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
    have hpow_lt : ((p : ℕ) : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
  -- Partial Euler products of `ζ(σ)` are bounded above by `ζ(σ)`.
  have hQ_partial_le : ∀ S : Finset Nat.Primes,
      ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ ≤ (riemannZeta (σ : ℂ)).re := fun S ↦ by
    have htend : Tendsto (fun T : Finset Nat.Primes ↦ ∏ p ∈ T, (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹)
        atTop (𝓝 (riemannZeta (σ : ℂ)).re) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp hζQ_prod
      refine h.congr fun T ↦ ?_
      simp only [Function.comp_apply, hfactor_Q, ← Complex.ofReal_prod, Complex.ofReal_re]
    refine ge_of_tendsto htend (eventually_atTop.mpr ⟨S, fun T hST ↦ ?_⟩)
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hST
      (fun p _ ↦ le_trans zero_le_one (hterm_Q_ge_one p)) (fun p _ _ ↦ hterm_Q_ge_one p)
  -- Convergence of partial Euler products of `ζ_K(σ)`.
  have htend_K : Tendsto
      (fun F : Finset (HeightOneSpectrum (𝓞 K)) ↦
        ∏ P ∈ F, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (dedekindZeta K (σ : ℂ)).re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hζK_prod
    refine h.congr fun F ↦ ?_
    simp only [Function.comp_apply, hfactor_K, ← Complex.ofReal_prod, Complex.ofReal_re]
  refine le_of_tendsto htend_K (Eventually.of_forall fun F ↦ ?_)
  classical
  let toPrime : HeightOneSpectrum (𝓞 K) → Nat.Primes :=
    fun P ↦ ⟨rationalPrimeBelow P, prime_rationalPrimeBelow P⟩
  let S : Finset Nat.Primes := F.image toPrime
  have hfiber : ∏ P ∈ F, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹ =
      ∏ p ∈ S, ∏ P ∈ F.filter (fun P ↦ toPrime P = p),
        (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹ := by
    symm
    exact Finset.prod_fiberwise_of_maps_to (fun P hP ↦ Finset.mem_image_of_mem toPrime hP) _
  rw [hfiber]
  have hQ_pos : 0 ≤ ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ :=
    Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (hterm_Q_ge_one p)
  calc ∏ p ∈ S, ∏ P ∈ F.filter (fun P ↦ toPrime P = p),
          (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹
      ≤ ∏ p ∈ S, ((1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹) ^ Module.finrank ℚ K := by
        refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.prod_nonneg fun P _ ↦ ?_) (fun p _ ↦ ?_)
        · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
            have hp2 := (prime_rationalPrimeBelow P).two_le
            have hle : rationalPrimeBelow P ≤ Ideal.absNorm P.asIdeal := by
              rw [absNorm_eq_rationalPrimeBelow_pow P]
              exact Nat.le_self_pow (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne' _
            exact_mod_cast hp2.trans hle
          have hpow_lt : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
          exact inv_nonneg.mpr (by linarith)
        · have hcard : (F.filter (fun P ↦ toPrime P = p)).card ≤ Module.finrank ℚ K := by
            have hfilt : F.filter (fun P ↦ toPrime P = p) =
                F.filter (fun P ↦ rationalPrimeBelow P = (p : ℕ)) := by
              ext P
              simp only [Finset.mem_filter]
              exact and_congr_right fun _ ↦
                ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
            rw [hfilt]
            exact card_filter_rationalPrimeBelow_le_finrank F (p : ℕ)
          have hterm_le : ∀ P ∈ F.filter (fun P ↦ toPrime P = p),
              (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹ ≤ (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ := by
            intro P hP
            have hp_eq : rationalPrimeBelow P = (p : ℕ) :=
              congrArg Subtype.val (Finset.mem_filter.mp hP).2
            have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
            have hle_nat : (p : ℕ) ≤ Ideal.absNorm P.asIdeal := by
              rw [absNorm_eq_rationalPrimeBelow_pow P, hp_eq]
              exact Nat.le_self_pow (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne' _
            have hle_real : ((p : ℕ) : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
              exact_mod_cast hle_nat
            have hpow_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos hp_pos hle_real (by linarith)
            have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
            have hp_lt : ((p : ℕ) : ℝ) ^ (-σ) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
            exact inv_anti₀ (by linarith) (by linarith)
          calc ∏ P ∈ F.filter (fun P ↦ toPrime P = p),
                  (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹
              ≤ ∏ _P ∈ F.filter (fun P ↦ toPrime P = p), (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ :=
                Finset.prod_le_prod₀ (fun P _ ↦ by
                  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
                    have hp2 := (prime_rationalPrimeBelow P).two_le
                    have hle : rationalPrimeBelow P ≤ Ideal.absNorm P.asIdeal := by
                      rw [absNorm_eq_rationalPrimeBelow_pow P]
                      exact Nat.le_self_pow (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne' _
                    exact_mod_cast hp2.trans hle
                  have hpow_lt : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) < 1 :=
                    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
                  exact inv_nonneg.mpr (by linarith)) hterm_le
            _ = ((1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹) ^ (F.filter (fun P ↦ toPrime P = p)).card :=
                Finset.prod_const _
            _ ≤ ((1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹) ^ Module.finrank ℚ K :=
                pow_le_pow_right₀ (hterm_Q_ge_one p) hcard
    _ = (∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹) ^ Module.finrank ℚ K :=
        Finset.prod_pow _ _ _
    _ ≤ (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K :=
        pow_le_pow_left₀ hQ_pos (hQ_partial_le S) _

/-! ### Part 2: Unconditional Residue Upper Bound and Uniform Disk Bound -/

/-- Auxiliary real formula for `Gammaℝ` at positive real arguments. -/
private theorem Gammaℝ_ofReal_eq {x : ℝ} (hx : 0 < x) :
    Gammaℝ (x : ℂ) = ((Real.pi ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
  have _ := hx
  rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
  congr 2 <;> push_cast <;> ring

/-- Auxiliary real formula for `Gammaℂ` at positive real arguments. -/
private theorem Gammaℂ_ofReal_eq {x : ℝ} (hx : 0 < x) :
    Gammaℂ (x : ℂ) = ((2 * (2 * Real.pi) ^ (-x) * Real.Gamma x : ℝ) : ℂ) := by
  have _ := hx
  rw [Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
  push_cast; rfl

/-- Real evaluation of `completedDedekindZeta K σ` for real `σ > 1`. -/
private theorem completedDedekindZeta_real_eq {σ : ℝ} (hσ : 1 < σ) :
    (completedDedekindZeta K (σ : ℂ)).re =
      ((discr K).natAbs : ℝ) ^ (σ / 2) *
        (Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2)) ^ nrRealPlaces K *
        (2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ nrComplexPlaces K *
        (dedekindZeta K (σ : ℂ)).re := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hζ := dedekindZeta_real_ge_one (K := K) hσ
  have hζeq : dedekindZeta K (σ : ℂ) = (((dedekindZeta K (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hζ.1])
  have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ ((σ : ℂ) / 2) =
      ((((discr K).natAbs : ℝ) ^ (σ / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hD_pos.le]; push_cast; rfl
  rw [completedDedekindZeta_eq_of_one_lt_re hs, hDpow, Gammaℝ_ofReal_eq hσ0, Gammaℂ_ofReal_eq hσ0,
    hζeq]
  norm_cast

/-- **Unconditional upper bound on `dedekindZeta_residue K`**: there exists a universal constant
`M₁ ≥ 1` such that for every number field `K` and every `α ∈ (0, 1]`,
`dedekindZeta_residue K ≤ 2 * |d_K|^(α / 2) * (2 * M₁ / α)^[K : ℚ]`. -/
theorem exists_dedekindZeta_residue_le :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧
      ∀ (K : Type*) [Field K] [NumberField K], ∀ {α : ℝ}, 0 < α → α ≤ 1 →
        dedekindZeta_residue K ≤
          2 * ((discr K).natAbs : ℝ) ^ (α / 2) * (2 * M₁ / α) ^ Module.finrank ℚ K := by
  -- Compactness bounds on `Γ_ℝ(x)` and `π * Γ_ℂ(x)` for `x ∈ [1, 2]`.
  have hgamma_cont : ∀ {t : ℝ}, 0 < t → ContinuousAt Real.Gamma t := fun {t} ht ↦ by
    have hC : ContinuousAt (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re) t :=
      Complex.continuous_re.continuousAt.comp
        ((Complex.differentiableAt_Gamma (t : ℂ) fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine hC.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  have hcontR : ContinuousOn (fun x : ℝ ↦ Real.pi ^ (-x / 2) * Real.Gamma (x / 2)) (Icc 1 2) := by
    intro x hx
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.pi ^ (-t / 2)) x :=
      (continuousAt_const.rpow (continuousAt_id.neg.div_const 2) (Or.inl Real.pi_pos.ne'))
    have h2 : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t / 2)) x :=
      (hgamma_cont (by linarith [hx.1])).comp (continuousAt_id.div_const 2)
    exact (h1.mul h2).continuousWithinAt
  have hcontC : ContinuousOn
      (fun x : ℝ ↦ Real.pi * (2 * (2 * Real.pi) ^ (-x) * Real.Gamma x)) (Icc 1 2) := by
    intro x hx
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ContinuousAt (fun t : ℝ ↦ (2 * Real.pi) ^ (-t)) x :=
      continuousAt_const.rpow continuousAt_id.neg (Or.inl h2pi)
    have h2 : ContinuousAt Real.Gamma x := hgamma_cont (by linarith [hx.1])
    exact ((continuousAt_const.mul ((continuousAt_const.mul h1).mul h2))).continuousWithinAt
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontR
  obtain ⟨MC, hMC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontC
  refine ⟨max 1 (max MR MC), le_max_left _ _, ?_⟩
  intro K _ _ α hα hα1
  set M₁ : ℝ := max 1 (max MR MC)
  have hM₁_one : 1 ≤ M₁ := le_max_left _ _
  have hMR_le : MR ≤ M₁ := (le_max_left MR MC).trans (le_max_right 1 _)
  have hMC_le : MC ≤ M₁ := (le_max_right MR MC).trans (le_max_right 1 _)
  have hσ : 1 < 1 + α := by linarith
  have hσ_mem : 1 + α ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  -- From `completedDedekindZeta_eq_add_poles` at `s = 1 + α` and `Λ₀(1 + α) ≥ 0`:
  have hpoles : (2 * zetaKernelConst K) / (α * (1 + α)) ≤
      (completedDedekindZeta K ((1 + α : ℝ) : ℂ)).re := by
    have hadd := congrArg Complex.re (completedDedekindZeta_eq_add_poles (K := K) ((1 + α : ℝ) : ℂ))
    have h0 := (completedDedekindZeta₀_real_nonneg (K := K) (1 + α)).2
    have hdiv1 : ((2 * (zetaKernelConst K : ℂ)) / ((1 + α : ℝ) : ℂ)).re =
        2 * zetaKernelConst K / (1 + α) := by
      have : (2 * (zetaKernelConst K : ℂ)) / ((1 + α : ℝ) : ℂ) =
          (((2 * zetaKernelConst K / (1 + α) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hdiv2 : ((2 * (zetaKernelConst K : ℂ)) / (((1 + α : ℝ) : ℂ) - 1)).re =
        2 * zetaKernelConst K / α := by
      have : (2 * (zetaKernelConst K : ℂ)) / (((1 + α : ℝ) : ℂ) - 1) =
          (((2 * zetaKernelConst K / α : ℝ) : ℝ) : ℂ) := by
        have hsub : ((1 + α : ℝ) : ℂ) - 1 = (α : ℂ) := by push_cast; ring
        rw [hsub]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hdiv1, hdiv2] at hadd
    have halg : 2 * zetaKernelConst K / (α * (1 + α)) =
        -(2 * zetaKernelConst K / (1 + α)) + 2 * zetaKernelConst K / α := by
      field_simp [hα.ne', (show (1 + α : ℝ) ≠ 0 by linarith)]
      ring
    linarith
  -- Multiply by `α * (1 + α) * π^r₂ / √|d_K|`.
  have hres_eq : dedekindZeta_residue K =
      2 * zetaKernelConst K * Real.pi ^ nrComplexPlaces K /
        Real.sqrt ((discr K).natAbs : ℝ) := by
    rw [two_mul_zetaKernelConst_mul_pi_pow]
    have hsq : Real.sqrt ((discr K).natAbs : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    field_simp [hsq]
  have hGR_pos : 0 ≤ Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le
  have hGC_pos : 0 ≤ Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _)) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hGR_le : Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) ≤ M₁ := by
    have hb := hMR (1 + α) hσ_mem
    rw [Real.norm_of_nonneg hGR_pos] at hb
    exact hb.trans hMR_le
  have hGC_le : Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) ≤ M₁ := by
    have hb := hMC (1 + α) hσ_mem
    rw [Real.norm_of_nonneg hGC_pos] at hb
    exact hb.trans hMC_le
  have hζ_le : (dedekindZeta K ((1 + α : ℝ) : ℂ)).re ≤ (2 / α) ^ Module.finrank ℚ K := by
    calc (dedekindZeta K ((1 + α : ℝ) : ℂ)).re
        ≤ (riemannZeta ((1 + α : ℝ) : ℂ)).re ^ Module.finrank ℚ K :=
          dedekindZeta_real_le_riemannZeta_pow hσ
      _ ≤ (1 + 1 / α) ^ Module.finrank ℚ K :=
          pow_le_pow_left₀ (riemannZeta_real_pos hσ).2.le (riemannZeta_real_le hα) _
      _ ≤ (2 / α) ^ Module.finrank ℚ K := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
          linarith [show (2 : ℝ) / α = 1 / α + 1 / α by ring]
  have hD_ratio : ((discr K).natAbs : ℝ) ^ ((1 + α) / 2) /
      Real.sqrt ((discr K).natAbs : ℝ) = ((discr K).natAbs : ℝ) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hD_pos]
    congr 1; ring
  have hrank : nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hscale : 0 < α * (1 + α) * Real.pi ^ nrComplexPlaces K /
      Real.sqrt ((discr K).natAbs : ℝ) := by
    have hsq := Real.sqrt_pos.mpr hD_pos
    positivity
  calc dedekindZeta_residue K
      = (2 * zetaKernelConst K / (α * (1 + α))) *
          (α * (1 + α) * Real.pi ^ nrComplexPlaces K / Real.sqrt ((discr K).natAbs : ℝ)) := by
        rw [hres_eq]
        field_simp [hα.ne', (show (1 + α : ℝ) ≠ 0 by linarith),
          (Real.sqrt_pos.mpr hD_pos).ne']
    _ ≤ (completedDedekindZeta K ((1 + α : ℝ) : ℂ)).re *
          (α * (1 + α) * Real.pi ^ nrComplexPlaces K / Real.sqrt ((discr K).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoles hscale.le
    _ = (α * (1 + α)) * (((discr K).natAbs : ℝ) ^ ((1 + α) / 2) /
          Real.sqrt ((discr K).natAbs : ℝ)) *
          ((Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K *
          (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^ nrComplexPlaces K) *
          (dedekindZeta K ((1 + α : ℝ) : ℂ)).re := by
        rw [completedDedekindZeta_real_eq hσ, mul_pow]
        ring
    _ = (α * (1 + α)) * ((discr K).natAbs : ℝ) ^ (α / 2) *
          ((Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K *
          (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^ nrComplexPlaces K) *
          (dedekindZeta K ((1 + α : ℝ) : ℂ)).re := by rw [hD_ratio]
    _ ≤ 2 * ((discr K).natAbs : ℝ) ^ (α / 2) *
          (M₁ ^ nrRealPlaces K * M₁ ^ nrComplexPlaces K) * (2 / α) ^ Module.finrank ℚ K := by
        have hα2 : α * (1 + α) ≤ 2 := by nlinarith
        have h1 : (Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K ≤
            M₁ ^ nrRealPlaces K := pow_le_pow_left₀ hGR_pos hGR_le _
        have h2 : (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^
            nrComplexPlaces K ≤ M₁ ^ nrComplexPlaces K := pow_le_pow_left₀ hGC_pos hGC_le _
        have h3 : (0 : ℝ) ≤ (dedekindZeta K ((1 + α : ℝ) : ℂ)).re :=
          le_trans zero_le_one (dedekindZeta_real_ge_one (K := K) hσ).2
        gcongr
    _ ≤ 2 * ((discr K).natAbs : ℝ) ^ (α / 2) *
          M₁ ^ Module.finrank ℚ K * (2 / α) ^ Module.finrank ℚ K := by
        rw [← pow_add]
        have hpow : M₁ ^ (nrRealPlaces K + nrComplexPlaces K) ≤ M₁ ^ Module.finrank ℚ K :=
          pow_le_pow_right₀ hM₁_one hrank
        gcongr
    _ = 2 * ((discr K).natAbs : ℝ) ^ (α / 2) * (2 * M₁ / α) ^ Module.finrank ℚ K := by
        rw [mul_assoc (2 * ((discr K).natAbs : ℝ) ^ (α / 2)), ← mul_pow]
        congr 2; ring

/-- Bound on `(completedDedekindZeta K 4).re`, `(completedDedekindZeta₀ K 4).re`, and
`2 * zetaKernelConst K`. -/
private theorem completedDedekindZeta_four_le :
    (completedDedekindZeta K (4 : ℂ)).re ≤
      ((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hreal := completedDedekindZeta_real_eq (K := K) h4
  have h4eq : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  rw [h4eq] at hreal
  rw [hreal]
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD2 : ((discr K).natAbs : ℝ) ^ ((4 : ℝ) / 2) = ((discr K).natAbs : ℝ) ^ 2 := by
    norm_num
  have hGR : Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2) ≤ 1 := by
    have hG2 : Real.Gamma ((4 : ℝ) / 2) = 1 := by norm_num
    rw [hG2, mul_one]
    have : -(4 : ℝ) / 2 = -2 := by norm_num
    rw [this]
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
    have hden : 0 < (2 * Real.pi) ^ (4 : ℕ) := by positivity
    have halg : 2 * ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * 6 = 12 / (2 * Real.pi) ^ (4 : ℕ) := by ring
    rw [halg]
    exact (div_le_one hden).mpr h12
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

/-- **Uniform disk bound for `(s - 1) ζ_K(s)`**: there exists a universal constant `C₁ ≥ 58` such
that for every number field `K` and every `s ∈ closedBall (2 : ℂ) (3 / 2)`,
`‖dedekindZetaMulSubOne K s‖ ≤ C₁^[K : ℚ] * |d_K|²`. -/
theorem exists_norm_dedekindZetaMulSubOne_le :
    ∃ C₁ : ℝ, 58 ≤ C₁ ∧
      ∀ (K : Type*) [Field K] [NumberField K], ∀ s ∈ closedBall (2 : ℂ) (3 / 2),
        ‖dedekindZetaMulSubOne K s‖ ≤
          C₁ ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
  have hre_pos : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), (1 / 2 : ℝ) ≤ s.re := fun s hs ↦ by
    have hnorm : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
    have habs : |2 - s.re| ≤ 3 / 2 := by
      calc |2 - s.re| = |(s - 2).re| := by
            rw [Complex.sub_re, Complex.re_ofNat]; exact abs_sub_comm _ _
        _ ≤ ‖s - 2‖ := Complex.abs_re_le_norm _
        _ ≤ 3 / 2 := hnorm
    linarith [(abs_le.mp habs).2]
  have hre_le : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), s.re ≤ 7 / 2 := fun s hs ↦ by
    have hnorm : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
    have habs : |s.re - 2| ≤ 3 / 2 := by
      calc |s.re - 2| = |(s - 2).re| := by simp
        _ ≤ ‖s - 2‖ := Complex.abs_re_le_norm _
        _ ≤ 3 / 2 := hnorm
    linarith [(abs_le.mp habs).2]
  have hcontR : ContinuousOn (fun s : ℂ ↦ (Gammaℝ s)⁻¹) (closedBall (2 : ℂ) (3 / 2)) := by
    intro s hs
    have hs0 : 0 < s.re := by linarith [hre_pos s hs]
    have hG : ContinuousAt Gammaℝ s := by
      have hfun : Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
        funext z; exact Gammaℝ_def z
      rw [hfun]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      refine ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)).continuousAt.mul ?_
      exact ((Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re] at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith).comp s (differentiableAt_id.div_const 2)).continuousAt
    exact (hG.inv₀ (Complex.Gammaℝ_ne_zero_of_re_pos hs0)).continuousWithinAt
  have hcontC : ContinuousOn (fun s : ℂ ↦ (Gammaℂ s)⁻¹) (closedBall (2 : ℂ) (3 / 2)) := by
    intro s hs
    have hs0 : 0 < s.re := by linarith [hre_pos s hs]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hG : ContinuousAt Gammaℂ s := by
      have hfun : Gammaℂ = fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
        funext z; exact Gammaℂ_def z
      rw [hfun]
      refine ((differentiableAt_id.neg.const_cpow (Or.inl h2pi)).const_mul 2).continuousAt.mul ?_
      exact (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith).continuousAt
    have hne : Gammaℂ s ≠ 0 := by
      rw [Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)))
        (Complex.Gamma_ne_zero_of_re_pos hs0)
    exact (hG.inv₀ hne).continuousWithinAt
  obtain ⟨MR, hMR⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn hcontR
  obtain ⟨MC, hMC⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn hcontC
  set MΓ : ℝ := max 1 (max MR MC)
  have hMΓ_one : 1 ≤ MΓ := le_max_left _ _
  refine ⟨max 58 (58 * MΓ), le_max_left _ _, ?_⟩
  intro K _ _ s hs
  have hs_lo := hre_pos s hs
  have hs_hi := hre_le s hs
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD_ge_one : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  -- Relate `Λ₀(4)` and `2 * zetaKernelConst K` to `Λ(4)`.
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
        have : (4 : ℂ) - 1 = ((3 : ℝ) : ℂ) := by norm_num
        rw [this]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hdiv1, hdiv2] at h
    linarith
  have hΛ0_4_nonneg : 0 ≤ (completedDedekindZeta₀ K (4 : ℂ)).re := by
    have h := (completedDedekindZeta₀_real_nonneg (K := K) 4).2
    norm_num at h
    exact h
  have hc_pos : 0 < zetaKernelConst K := zetaKernelConst_pos (K := K)
  have hΛ0_4_le : (completedDedekindZeta₀ K (4 : ℂ)).re ≤ (completedDedekindZeta K (4 : ℂ)).re := by
    linarith
  have hc_le : 2 * zetaKernelConst K ≤ 12 * (completedDedekindZeta K (4 : ℂ)).re := by linarith
  -- Bound the bracket `(s - 1) * Λ₀(s) + 2c / s`.
  have hsm1 : ‖s - 1‖ ≤ 5 / 2 := by
    have hnorm : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
    calc ‖s - 1‖ = ‖(s - 2) + 1‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 1 := by simp [hnorm]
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
  -- Bound the prefactors `|d_K|^(-s/2)`, `(Γ_ℝ s)⁻¹^r₁`, `(Γ_ℂ s)⁻¹^r₂`.
  have hDpow : ‖(((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos]
    have hre : (-s / 2).re ≤ 0 := by rw [Complex.div_ofNat_re, Complex.neg_re]; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hD_ge_one hre
  have hR_le : ‖(Gammaℝ s)⁻¹‖ ≤ MΓ :=
    (hMR s hs).trans ((le_max_left MR MC).trans (le_max_right 1 _))
  have hC_le : ‖(Gammaℂ s)⁻¹‖ ≤ MΓ :=
    (hMC s hs).trans ((le_max_right MR MC).trans (le_max_right 1 _))
  have hrank : nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hn_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h29_pow : (29 : ℝ) ≤ (29 : ℝ) ^ Module.finrank ℚ K := by
    conv_lhs => rw [← pow_one (29 : ℝ)]
    exact pow_le_pow_right₀ (by norm_num) hn_pos
  rw [dedekindZetaMulSubOne_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖(((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ *
          ‖(Gammaℝ s)⁻¹‖ ^ nrRealPlaces K * ‖(Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K *
          ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖
      ≤ 1 * MΓ ^ nrRealPlaces K * MΓ ^ nrComplexPlaces K *
          (29 * (((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K)) := by
        have h1 : ‖(Gammaℝ s)⁻¹‖ ^ nrRealPlaces K ≤ MΓ ^ nrRealPlaces K :=
          pow_le_pow_left₀ (norm_nonneg _) hR_le _
        have h2 : ‖(Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K ≤ MΓ ^ nrComplexPlaces K :=
          pow_le_pow_left₀ (norm_nonneg _) hC_le _
        have h3 : ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖ ≤
            29 * (((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K) :=
          hbrack.trans (by linarith [completedDedekindZeta_four_le (K := K)])
        gcongr
    _ = MΓ ^ (nrRealPlaces K + nrComplexPlaces K) * 29 * (2 : ℝ) ^ Module.finrank ℚ K *
          ((discr K).natAbs : ℝ) ^ 2 := by rw [pow_add]; ring
    _ ≤ MΓ ^ Module.finrank ℚ K * (29 : ℝ) ^ Module.finrank ℚ K * (2 : ℝ) ^ Module.finrank ℚ K *
          ((discr K).natAbs : ℝ) ^ 2 := by
        have hMpow := pow_le_pow_right₀ hMΓ_one hrank
        gcongr
    _ = (58 * MΓ) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        rw [← mul_pow, ← mul_pow]; congr 2; ring
    _ ≤ (max 58 (58 * MΓ)) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        gcongr
        exact le_max_right _ _

/-! ### Part 3: The Siegel–Lang Key Lemma -/

/-- Iterated derivative of `w ↦ (1 - w)⁻¹` away from `1`. -/
private theorem iteratedDeriv_inv_one_sub (n : ℕ) :
    ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv n (fun w : ℂ ↦ (1 - w)⁻¹) z =
        (n.factorial : ℂ) * (1 - z) ^ (-(n + 1 : ℤ)) := by
  induction n with
  | zero =>
    intro z _
    simp
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hnhds : ({(1 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
    have heq : iteratedDeriv n (fun w : ℂ ↦ (1 - w)⁻¹) =ᶠ[𝓝 z]
        fun w ↦ (n.factorial : ℂ) * (1 - w) ^ (-(n + 1 : ℤ)) := by
      filter_upwards [hnhds] with w hw
      exact ih w hw
    rw [heq.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub (1 : ℂ)
    have hd2 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (-(n + 1 : ℤ)))
        (((-(n + 1 : ℤ) : ℤ) : ℂ) * (1 - z) ^ (-(n + 1 : ℤ) - 1) * (-1)) z :=
      (hasDerivAt_zpow (-(n + 1 : ℤ)) (1 - z) (Or.inl hne)).comp z hd1
    rw [(hd2.const_mul (n.factorial : ℂ)).deriv]
    have hexp : -(n + 1 : ℤ) - 1 = -((n + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp, Nat.factorial_succ]
    push_cast
    ring

/-- **Siegel–Lang Key Lemma (explicit disk-bound form)**: if `‖(s - 1) ζ_K(s)‖ ≤ B` on
`closedBall 2 (3 / 2)` (with `B ≥ 1`) and `ζ_K(β) ≤ 0` for some real `β ∈ [3 / 4, 1)`, then
`((1 - β) / (2 * e)) * (48 * B)^(-6 * (1 - β)) ≤ κ_K`. -/
theorem siegel_lang_residue_lower_bound_of_bound {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖dedekindZetaMulSubOne K s‖ ≤ B)
    {β : ℝ} (hβ_lo : 3 / 4 ≤ β) (hβ_hi : β < 1)
    (hζβ : (dedekindZetaCont K (β : ℂ)).re ≤ 0) :
    ((1 - β) / (2 * Real.exp 1)) * (48 * B) ^ (-6 * (1 - β)) ≤ dedekindZeta_residue K := by
  set f : ℂ → ℂ := dedekindZetaMulSubOne K
  set g : ℂ → ℂ := dslope f 1
  set G : ℂ → ℂ := fun z ↦ g (2 - z)
  set κ : ℝ := dedekindZeta_residue K
  have hopen_pos : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff : DifferentiableOn ℂ f {s : ℂ | 0 < s.re} := differentiableOn_dedekindZetaMulSubOne
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 0 < s.re} :=
    (Complex.differentiableOn_dslope
      (hopen_pos.mem_nhds (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}))).mpr hf_diff
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | z.re < 2} := by
    intro z hz
    have h2z : 2 - z ∈ {s : ℂ | 0 < s.re} := by
      change 0 < (2 - z).re
      have : z.re < 2 := hz
      simp; linarith
    have h1 : DifferentiableAt ℂ g (2 - z) :=
      (hg_diff (2 - z) h2z).differentiableAt (hopen_pos.mem_nhds h2z)
    exact (h1.comp z
      ((differentiableAt_const (2 : ℂ)).sub differentiableAt_id)).differentiableWithinAt
  have hball_sub : closedBall (0 : ℂ) (3 / 2) ⊆ {z : ℂ | z.re < 2} := fun z hz ↦ by
    have hnorm : ‖z‖ ≤ 3 / 2 := by simpa [mem_closedBall] using hz
    have hre : z.re ≤ 3 / 2 := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hnorm)
    change z.re < 2
    linarith
  have hG_diff_ball : DifferentiableOn ℂ G (ball (0 : ℂ) (3 / 2)) :=
    hG_diff.mono (ball_subset_closedBall.trans hball_sub)
  have hG_diffCont : DiffContOnCl ℂ G (ball (0 : ℂ) (3 / 2)) := by
    refine ⟨hG_diff_ball, ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num)]
    exact (hG_diff.mono hball_sub).continuousOn
  -- Step 1: Bound `‖G z‖ ≤ 4 * B` on `sphere 0 (3 / 2)`.
  have hG_sphere : ∀ z ∈ sphere (0 : ℂ) (3 / 2), ‖G z‖ ≤ 4 * B := fun z hz ↦ by
    have hz_norm : ‖z‖ = 3 / 2 := by simpa [mem_sphere] using hz
    have h2z_mem : 2 - z ∈ closedBall (2 : ℂ) (3 / 2) := by
      simp [mem_closedBall, hz_norm]
    have h1_mem : (1 : ℂ) ∈ closedBall (2 : ℂ) (3 / 2) := by
      simp [mem_closedBall, dist_eq_norm]
      norm_num
    have hsub_ge : (1 / 2 : ℝ) ≤ ‖(2 - z) - 1‖ := by
      have htri := norm_sub_norm_le z (1 : ℂ)
      rw [hz_norm, norm_one] at htri
      have heq : ‖(2 - z) - 1‖ = ‖z - 1‖ := by
        rw [show (2 - z) - 1 = -(z - 1) by ring, norm_neg]
      rw [heq]; linarith
    have h2z_ne1 : 2 - z ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at hsub_ge; linarith
    have hG_eq : G z = (f (2 - z) - f 1) / ((2 - z) - 1) := by
      dsimp [G, g]
      rw [dslope_of_ne f h2z_ne1, slope_def_field]
    rw [hG_eq, norm_div]
    calc ‖f (2 - z) - f 1‖ / ‖(2 - z) - 1‖
        ≤ (‖f (2 - z)‖ + ‖f 1‖) / (1 / 2) :=
          div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hsub_ge
      _ ≤ (B + B) / (1 / 2) := by
          gcongr
          · exact hB (2 - z) h2z_mem
          · exact hB 1 h1_mem
      _ = 4 * B := by ring
  -- Step 2: Cauchy bound on Taylor coefficients `b m := (m! : ℂ)⁻¹ * iteratedDeriv m G 0`.
  set b : ℕ → ℂ := fun m ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0)
  have hb_norm : ∀ m : ℕ, ‖b m‖ ≤ 4 * B / (3 / 2 : ℝ) ^ m := fun m ↦ by
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0 : ℝ) < 3 / 2) hG_diffCont hG_sphere
    dsimp [b]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m G 0‖
        ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * (4 * B) / (3 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hcauchy (by positivity)
      _ = 4 * B / (3 / 2 : ℝ) ^ m := by field_simp [hfac.ne']
  -- Step 3: Identify `b m = c m - κ` with `c m ≥ 0` and `c 0 ≥ 1`.
  set a : ℕ → ℂ := fun n ↦ (dedekindZetaCoeff K n : ℂ)
  have hG_eq_near0 : G =ᶠ[𝓝 (0 : ℂ)] fun z ↦ LSeries a (2 - z) - (κ : ℂ) * (1 - z)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with z hz
    have hzn : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have hre_gt1 : 1 < (2 - z).re := by
      have hre : z.re < 1 := (le_abs_self z.re).trans_lt ((Complex.abs_re_le_norm z).trans_lt hzn)
      simp; linarith
    have h2z_ne0 : 2 - z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre_gt1; linarith
    have h2z_ne1 : 2 - z ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre_gt1; linarith
    dsimp [G, g]
    rw [dslope_of_ne f h2z_ne1, slope_def_field]
    have hf2z : f (2 - z) = ((2 - z) - 1) * LSeries a (2 - z) := by
      dsimp [f]
      rw [dedekindZetaMulSubOne_eq_mul h2z_ne0 h2z_ne1,
        dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hre_gt1,
        dedekindZeta_eq_LSeries_dedekindZetaCoeff]
    have hf1 : f 1 = (κ : ℂ) := dedekindZetaMulSubOne_one
    have hsub : (2 - z) - 1 = 1 - z := by ring
    have h1z : 1 - z ≠ 0 := by rw [← hsub]; exact sub_ne_zero.mpr h2z_ne1
    rw [hf2z, hf1, hsub]
    field_simp [h1z]
  have hb_re_lower : ∀ m : ℕ, -κ ≤ (b m).re := fun m ↦ by
    have hiter_eq : iteratedDeriv m G 0 =
        iteratedDeriv m (fun z ↦ LSeries a (2 - z) - (κ : ℂ) * (1 - z)⁻¹) 0 :=
      hG_eq_near0.iteratedDeriv_eq m
    have hopen_gt1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_diff : DifferentiableOn ℂ (LSeries a) {s : ℂ | 1 < s.re} := by
      intro s hs
      have h1 := analyticOnNhd_dedekindZeta K s hs
      have heq : dedekindZeta K = LSeries a := funext (dedekindZeta_eq_LSeries_dedekindZetaCoeff K)
      rw [heq] at h1
      exact h1.differentiableAt.differentiableWithinAt
    have hL_comp_diff : ContDiffAt ℂ ⊤ (fun z ↦ LSeries a (2 - z)) 0 := by
      have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
      have h2sub : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) - z) 0 :=
        analyticAt_const.sub analyticAt_id
      have hL2 : AnalyticAt ℂ (LSeries a) ((2 : ℂ) - 0) := by
        simpa using hL_diff.analyticOnNhd hopen_gt1 2 h2
      have han : AnalyticAt ℂ (fun z ↦ LSeries a (2 - z)) 0 :=
        AnalyticAt.comp hL2 h2sub
      exact han.contDiffAt.of_le le_top
    have hinv_diff : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (κ : ℂ) * (1 - z)⁻¹) 0 := by
      have h1sub : AnalyticAt ℂ (fun z : ℂ ↦ (1 : ℂ) - z) 0 :=
        analyticAt_const.sub analyticAt_id
      have han : AnalyticAt ℂ (fun z : ℂ ↦ (κ : ℂ) * (1 - z)⁻¹) 0 :=
        analyticAt_const.mul (h1sub.inv (by norm_num))
      exact han.contDiffAt.of_le le_top
    have hsub_iter : iteratedDeriv m (fun z ↦ LSeries a (2 - z) - (κ : ℂ) * (1 - z)⁻¹) 0 =
        iteratedDeriv m (fun z ↦ LSeries a (2 - z)) 0 -
          iteratedDeriv m (fun z ↦ (κ : ℂ) * (1 - z)⁻¹) 0 :=
      iteratedDeriv_sub (hL_comp_diff.of_le (by exact_mod_cast le_top))
        (hinv_diff.of_le (by exact_mod_cast le_top))
    have hterm1 : iteratedDeriv m (fun z ↦ LSeries a (2 - z)) 0 =
        (-1) ^ m * iteratedDeriv m (LSeries a) 2 := by
      simpa using congrFun (iteratedDeriv_comp_const_sub (f := LSeries a) (n := m) (s := (2 : ℂ))) 0
    have hterm2 : iteratedDeriv m (fun z : ℂ ↦ (κ : ℂ) * (1 - z)⁻¹) 0 =
        (κ : ℂ) * (m.factorial : ℂ) := by
      rw [iteratedDeriv_const_mul_field (κ : ℂ) (fun z : ℂ ↦ (1 - z)⁻¹),
        iteratedDeriv_inv_one_sub m 0 zero_ne_one]
      simp
    have hbm : b m =
        (m.factorial : ℂ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2) - (κ : ℂ) := by
      dsimp [b]
      rw [hiter_eq, hsub_iter, hterm1, hterm2, mul_sub]
      congr 1
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hfac]
    have ha_nonneg : (0 : ℕ → ℂ) ≤ a := fun n ↦ by
      change (0 : ℂ) ≤ (dedekindZetaCoeff K n : ℂ)
      rw [Complex.le_def]
      simp
    have habs : LSeries.abscissaOfAbsConv a < (2 : ℝ) := by
      dsimp [a]
      rw [abscissaOfAbsConv_dedekindZetaCoeff K]
      norm_cast
    have halt : 0 ≤ (-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) :=
      LSeries.iteratedDeriv_alternating ha_nonneg habs m
    have halt_re : 0 ≤ ((-1) ^ m * iteratedDeriv m (LSeries a) 2).re := by
      have h := (Complex.le_def.mp halt).1
      simpa using h
    rw [hbm, Complex.sub_re, Complex.ofReal_re]
    have hfac_real : ((m.factorial : ℂ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2)).re =
        (m.factorial : ℝ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2).re := by
      rw [show (m.factorial : ℂ)⁻¹ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hfac_real]
    have hpos : 0 ≤ (m.factorial : ℝ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2).re :=
      mul_nonneg (by positivity) halt_re
    linarith
  have hb0_lower : 1 - κ ≤ (b 0).re := by
    have hb0 : b 0 = G 0 := by dsimp [b]; simp
    have hG0 : G 0 = dedekindZeta K 2 - (κ : ℂ) := by
      have h := hG_eq_near0.eq_of_nhds
      simpa [dedekindZeta_eq_LSeries_dedekindZetaCoeff] using h
    rw [hb0, hG0, Complex.sub_re, Complex.ofReal_re]
    have h2 : 1 ≤ (dedekindZeta K ((2 : ℝ) : ℂ)).re :=
      (dedekindZeta_real_ge_one (K := K) (by norm_num)).2
    have h2eq : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [h2eq] at h2
    linarith
  -- Step 4: Evaluate Taylor series at `z₀ = 2 - β ∈ (1, 5 / 4] ⊂ ball 0 (3 / 2)`.
  set z₀ : ℝ := 2 - β
  have hz0_gt1 : 1 < z₀ := by dsimp [z₀]; linarith
  have hz0_le : z₀ ≤ 5 / 4 := by dsimp [z₀]; linarith
  have hz0_nonneg : 0 ≤ z₀ := by linarith
  have hz0_mem : (z₀ : ℂ) ∈ ball (0 : ℂ) (3 / 2) := by
    simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz0_nonneg]
    linarith
  have htaylor : HasSum (fun m : ℕ ↦ b m * (z₀ : ℂ) ^ m) (G (z₀ : ℂ)) := by
    have h := Complex.hasSum_taylorSeries_on_ball hG_diff_ball hz0_mem
    refine h.congr_fun fun m ↦ ?_
    dsimp [b]
    simp only [sub_zero]
    ring
  have htaylor_re : HasSum (fun m : ℕ ↦ (b m).re * z₀ ^ m) (G (z₀ : ℂ)).re := by
    have h := (Complex.reCLM.hasSum htaylor)
    refine h.congr_fun fun m ↦ ?_
    change (b m).re * z₀ ^ m = (b m * (z₀ : ℂ) ^ m).re
    symm
    rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hGz0_le : (G (z₀ : ℂ)).re ≤ κ / (1 - β) := by
    have h2z0 : (2 : ℂ) - (z₀ : ℂ) = (β : ℂ) := by dsimp [z₀]; push_cast; ring
    have hβ_ne0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hβ_ne1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_hi.ne
    have hGβ : G (z₀ : ℂ) = dedekindZetaCont K (β : ℂ) + (κ : ℂ) / (1 - (β : ℂ)) := by
      dsimp [G, g]
      rw [h2z0, dslope_of_ne f hβ_ne1, slope_def_field]
      dsimp [f]
      rw [dedekindZetaMulSubOne_eq_mul hβ_ne0 hβ_ne1, dedekindZetaMulSubOne_one]
      have h1 : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hβ_ne1
      have h2 : 1 - (β : ℂ) ≠ 0 := sub_ne_zero.mpr hβ_ne1.symm
      field_simp [h1, h2]
      ring
    rw [hGβ, Complex.add_re]
    have hdiv_re : ((κ : ℂ) / (1 - (β : ℂ))).re = κ / (1 - β) := by
      have : (κ : ℂ) / (1 - (β : ℂ)) = (((κ / (1 - β) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hdiv_re]
    linarith
  -- Step 5: Split the Taylor series at `M = ⌊6 * log(48 * B)⌋₊ + 1`.
  set M : ℕ := ⌊6 * Real.log (48 * B)⌋₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hsplit : (G (z₀ : ℂ)).re =
      (∑ m ∈ Finset.range M, (b m).re * z₀ ^ m) +
        ∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M) := by
    rw [← htaylor_re.tsum_eq]
    exact (htaylor_re.summable.sum_add_tsum_nat_add M).symm
  -- Head lower bound:
  have hhead : 1 + κ / (1 - β) - κ * z₀ ^ M / (1 - β) ≤
      ∑ m ∈ Finset.range M, (b m).re * z₀ ^ m := by
    have hgeom : (∑ m ∈ Finset.range M, z₀ ^ m) = (z₀ ^ M - 1) / (1 - β) := by
      have h := geom_sum_eq (ne_of_gt hz0_gt1) M
      have hz1 : z₀ - 1 = 1 - β := by dsimp [z₀]; ring
      rwa [hz1] at h
    have hsum_ge : 1 - κ * ∑ m ∈ Finset.range M, z₀ ^ m ≤
        ∑ m ∈ Finset.range M, (b m).re * z₀ ^ m := by
      obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
      rw [hM', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have hrest : ∑ x ∈ Finset.range M', (-κ) * z₀ ^ (x + 1) ≤
          ∑ x ∈ Finset.range M', (b (x + 1)).re * z₀ ^ (x + 1) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right (hb_re_lower (x + 1)) (pow_nonneg hz0_nonneg _)
      rw [← Finset.mul_sum] at hrest
      linarith
    rw [hgeom] at hsum_ge
    have h1β : 1 - β ≠ 0 := by linarith
    have halg : 1 - κ * ((z₀ ^ M - 1) / (1 - β)) = 1 + κ / (1 - β) - κ * z₀ ^ M / (1 - β) := by
      field_simp [h1β]; ring
    linarith
  -- Tail upper bound: `|Tail| ≤ 1 / 2`.
  have htail_le : |∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)| ≤ 1 / 2 := by
    have hterm_le : ∀ m : ℕ, ‖(b (m + M)).re * z₀ ^ (m + M)‖ ≤
        4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m := fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz0_nonneg _)]
      calc |(b (m + M)).re| * z₀ ^ (m + M)
          ≤ ‖b (m + M)‖ * z₀ ^ (m + M) :=
            mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hz0_nonneg _)
        _ ≤ (4 * B / (3 / 2 : ℝ) ^ (m + M)) * (5 / 4 : ℝ) ^ (m + M) :=
            mul_le_mul (hb_norm (m + M)) (pow_le_pow_left₀ hz0_nonneg hz0_le _)
              (pow_nonneg hz0_nonneg _) (by positivity)
        _ = 4 * B * ((5 / 4 : ℝ) ^ (m + M) / (3 / 2 : ℝ) ^ (m + M)) := by ring
        _ = 4 * B * ((5 / 4 : ℝ) / (3 / 2 : ℝ)) ^ (m + M) := by rw [← div_pow]
        _ = 4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m := by
            have h56 : (5 / 4 : ℝ) / (3 / 2 : ℝ) = 5 / 6 := by norm_num
            rw [h56, pow_add]; ring
    have hgeom_sum : Summable (fun m : ℕ ↦ 4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_sum : Summable (fun m : ℕ ↦ (b (m + M)).re * z₀ ^ (m + M)) :=
      (htaylor_re.summable.comp_injective (add_left_injective M))
    have htsum_bound : ‖∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)‖ ≤
        24 * B * (5 / 6 : ℝ) ^ M := by
      calc ‖∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)‖
          ≤ ∑' m : ℕ, ‖(b (m + M)).re * z₀ ^ (m + M)‖ := norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ ∑' m : ℕ, 4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m :=
            htail_sum.norm.tsum_le_tsum hterm_le hgeom_sum
        _ = 4 * B * (5 / 6 : ℝ) ^ M * ∑' m : ℕ, (5 / 6 : ℝ) ^ m := tsum_mul_left
        _ = 4 * B * (5 / 6 : ℝ) ^ M * (1 - 5 / 6 : ℝ)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 24 * B * (5 / 6 : ℝ) ^ M := by norm_num; ring
    have h56_le : (5 / 6 : ℝ) ^ M ≤ (48 * B)⁻¹ := by
      have hexp1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      have hlog_pos : 0 < Real.log (48 * B) := Real.log_pos (by linarith)
      have hM_gt : 6 * Real.log (48 * B) < (M : ℝ) := by
        dsimp [M]
        push_cast
        exact Nat.lt_floor_add_one _
      calc (5 / 6 : ℝ) ^ M
          ≤ (Real.exp (-(1 / 6 : ℝ))) ^ M := pow_le_pow_left₀ (by norm_num) hexp1 M
        _ = Real.exp (-(M : ℝ) / 6) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (48 * B)) := Real.exp_le_exp.mpr (by linarith)
        _ = (48 * B)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
    rw [Real.norm_eq_abs] at htsum_bound
    calc |∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)|
        ≤ 24 * B * (5 / 6 : ℝ) ^ M := htsum_bound
      _ ≤ 24 * B * (48 * B)⁻¹ := mul_le_mul_of_nonneg_left h56_le (by positivity)
      _ = 1 / 2 := by field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
  -- Combine head, tail, and upper bound `G(z₀) ≤ κ / (1 - β)`.
  have hhalf : 1 / 2 ≤ κ * z₀ ^ M / (1 - β) := by
    have ht : -(1 / 2 : ℝ) ≤ ∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M) := (abs_le.mp htail_le).1
    linarith
  -- Upper bound `z₀ ^ M ≤ exp 1 * (48 * B) ^ (6 * (1 - β))`.
  have hz0_pow_le : z₀ ^ M ≤ Real.exp 1 * (48 * B) ^ (6 * (1 - β)) := by
    have hz0_exp : z₀ ≤ Real.exp (1 - β) := by
      have : z₀ = (1 - β) + 1 := by dsimp [z₀]; ring
      rw [this]
      exact Real.add_one_le_exp (1 - β)
    have hlog_nonneg : 0 ≤ 6 * Real.log (48 * B) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < 48 * B)
      linarith
    have hM_le : (M : ℝ) ≤ 6 * Real.log (48 * B) + 1 := by
      dsimp [M]
      push_cast
      linarith [Nat.floor_le hlog_nonneg]
    have h1β_pos : 0 < 1 - β := by linarith
    have h1β_le1 : 1 - β ≤ 1 := by linarith
    calc z₀ ^ M
        ≤ (Real.exp (1 - β)) ^ M := pow_le_pow_left₀ hz0_nonneg hz0_exp M
      _ = Real.exp ((M : ℝ) * (1 - β)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 + 6 * (1 - β) * Real.log (48 * B)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
      _ = Real.exp 1 * Real.exp (Real.log (48 * B) * (6 * (1 - β))) := by
          rw [Real.exp_add]; congr 2; ring
      _ = Real.exp 1 * (48 * B) ^ (6 * (1 - β)) := by
          rw [Real.rpow_def_of_pos (by linarith)]
  have h1β_pos : 0 < 1 - β := by linarith
  have h48_pos : 0 < (48 * B) ^ (6 * (1 - β)) := Real.rpow_pos_of_pos (by linarith) _
  have hmul : (1 - β) / 2 ≤ κ * z₀ ^ M := by
    have := (le_div_iff₀ h1β_pos).mp hhalf
    linarith
  have hmul2 : (1 - β) / 2 ≤ κ * (Real.exp 1 * (48 * B) ^ (6 * (1 - β))) := by
    have hκ_pos : 0 < κ := dedekindZeta_residue_pos K
    exact hmul.trans (mul_le_mul_of_nonneg_left hz0_pow_le hκ_pos.le)
  have hexp_eq : -6 * (1 - β) = -(6 * (1 - β)) := by ring
  rw [hexp_eq, Real.rpow_neg (by linarith)]
  calc ((1 - β) / (2 * Real.exp 1)) * ((48 * B) ^ (6 * (1 - β)))⁻¹
      = ((1 - β) / 2) / (Real.exp 1 * (48 * B) ^ (6 * (1 - β))) := by ring
    _ ≤ κ := (div_le_iff₀ (by positivity)).mpr hmul2

/-- **Siegel–Lang Key Lemma (uniform form)**: there exists a universal constant `C₂ ≥ 1` such that
for every number field `K` and every real `β ∈ [3 / 4, 1)` with `(dedekindZetaCont K β).re ≤ 0`,
`((1 - β) / (2 * e)) * (C₂^[K : ℚ] * |d_K|²)^(-6 * (1 - β)) ≤ dedekindZeta_residue K`. -/
theorem siegel_lang_residue_lower_bound :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ (K : Type*) [Field K] [NumberField K], ∀ {β : ℝ}, 3 / 4 ≤ β → β < 1 →
        (dedekindZetaCont K (β : ℂ)).re ≤ 0 →
        ((1 - β) / (2 * Real.exp 1)) *
            (C₂ ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2) ^ (-6 * (1 - β)) ≤
          dedekindZeta_residue K := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_norm_dedekindZetaMulSubOne_le
  refine ⟨48 * C₁, by linarith, ?_⟩
  intro K _ _ β hβ_lo hβ_hi hζβ
  set B : ℝ := C₁ ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2
  have hn_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hD_ge1 : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hD_ge1)
  have hmain := siegel_lang_residue_lower_bound_of_bound hB1 (hbound K) hβ_lo hβ_hi hζβ
  have h48B_le : 48 * B ≤ (48 * C₁) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
    dsimp [B]
    have h48_pow : (48 : ℝ) ≤ (48 : ℝ) ^ Module.finrank ℚ K := by
      conv_lhs => rw [← pow_one (48 : ℝ)]
      exact pow_le_pow_right₀ (by norm_num) hn_pos
    calc 48 * (C₁ ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2)
        ≤ (48 : ℝ) ^ Module.finrank ℚ K *
            (C₁ ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2) := by gcongr
      _ = (48 * C₁) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
          rw [mul_pow]; ring
  have hrpow : ((48 * C₁) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2) ^ (-6 * (1 - β)) ≤
      (48 * B) ^ (-6 * (1 - β)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h48B_le (by linarith)
  exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans hmain

end NumberField.BrauerSiegel
