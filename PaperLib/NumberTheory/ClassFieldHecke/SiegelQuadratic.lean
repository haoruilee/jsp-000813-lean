module

public import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
public import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
public import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
public import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
public import TauCeti.NumberTheory.Multiquadratic.Degree
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.Galois.Group
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
public import TauCeti.NumberTheory.NumberField.Discriminant.Relative
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt

/-!
# Siegel's Ineffective Lower Bound for Real Zeros of Quadratic Dedekind Zeta Functions

This module proves Siegel's ineffective lower bound for real zeros of quadratic Dedekind zeta
functions (`NumberField.BrauerSiegel.siegel_quadratic_zero_lower_bound`): for every `η > 0`,
there exists a constant `C > 0` such that every quadratic number field `F` and every real zero
`β ∈ (0, 1)` of `dedekindZetaCont F` satisfies `C * |d_F|^(-η) ≤ 1 - β`.

## Proof architecture

1. **Tower discriminant divisibility**: `natAbs_discr_le_of_algebra` deduces `|d_E| ≤ |d_L|` for
   any tower `E ⊆ L` of number fields from `TauCeti.relDiscr_tower`.
2. **Derivative bound for Dirichlet `L`-functions**: splitting the partial-summation integral
   `DirichletCharacter.LFunction_eq_mul_integral` at the level `N` yields `‖L(z, χ)‖ ≤ 8 * (1 +
   log N)` on a disk of radius `1 / (4 * (1 + log N))` around any `σ ∈ [1 - 1 / (4 * (1 + log N)),
   1]`, and Cauchy's derivative bound gives `‖deriv χ.LFunction σ‖ ≤ 32 * (1 + log N)^2`.
3. **Biquadratic compositum**: for two quadratic fields `F₀, F` with `discr F₀ ≠ discr F`, we
   construct `L = ℚ(√d₀, √d) ⊂ ℂ` of degree `4`, bound `|d_L| ≤ 256 * |d_{F₀}|^2 * |d_F|^2` via
   the diagonal trace matrix of `{1, √d₀, √d, √d₀ √d}`, and factor `ζ_L` via the Takagi–Artin
   factorization (`PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta`) and
   `TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction` to obtain
   `dedekindZeta_residue L = dedekindZeta_residue F₀ * dedekindZeta_residue F *
   dedekindZeta_residue K₂` and `dedekindZetaCont L β₀ = 0`.
4. **Estermann–Siegel dichotomy**: applying `siegel_lang_residue_lower_bound` to `L` at a fixed
   exceptional pair `(F₀, β₀)` yields `dedekindZeta_residue F ≥ c * |d_F|^(-η / 2)`, whence the
   mean value theorem with the derivative bound gives `1 - β ≥ C * |d_F|^(-η)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric NumberField NumberField.Hecke Polynomial Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.Multiquadratic
open scoped NumberField Real Topology

namespace NumberField.BrauerSiegel

/-! ### Part 1: Discriminant Tower Inequality and Logarithmic Power Bounds -/

/-- In any extension `E ⊆ L` of number fields, `|d_E| ≤ |d_L|`. -/
theorem natAbs_discr_le_of_algebra (E L : Type*) [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] :
    (NumberField.discr E).natAbs ≤ (NumberField.discr L).natAbs := by
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 E) (C := 𝓞 L)
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers E,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers L] at htower
  have hle : Ideal.span {NumberField.discr L} ≤
      Ideal.span {NumberField.discr E} ^ Module.finrank (𝓞 E) (𝓞 L) := by
    rw [htower]
    exact Ideal.mul_le_left
  have hpos : 0 < Module.finrank (𝓞 E) (𝓞 L) := by
    rw [← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L]
    exact Module.finrank_pos
  have hle1 : Ideal.span {NumberField.discr L} ≤ Ideal.span {NumberField.discr E} :=
    hle.trans (Ideal.pow_le_self hpos.ne')
  have hdvd : NumberField.discr E ∣ NumberField.discr L :=
    Ideal.span_singleton_le_span_singleton.mp hle1
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
    (Int.natAbs_dvd_natAbs.mpr hdvd)

/-- Elementary logarithmic bound: for `0 < a` and `1 ≤ x`, `Real.log x ≤ x ^ a / a`. -/
theorem log_le_rpow_div {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ a / a := by
  have hx_pos : 0 < x := by linarith
  have h1 : a * Real.log x ≤ Real.exp (a * Real.log x) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have h2 : Real.exp (a * Real.log x) = x ^ a := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [le_div_iff₀ ha, mul_comm]
  linarith

/-- Elementary bound `1 + Real.log x ≤ (1 + 1 / a) * x ^ a` for `0 < a` and `1 ≤ x`. -/
theorem one_add_log_le_mul_rpow {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / a) * x ^ a := by
  have h1 : (1 : ℝ) ≤ x ^ a := Real.one_le_rpow hx ha.le
  have h2 : Real.log x ≤ x ^ a / a := log_le_rpow_div ha hx
  have h3 : (1 + 1 / a) * x ^ a = x ^ a + x ^ a / a := by ring
  linarith

/-! ### Part 2: Derivative Bound for Nonprincipal Dirichlet `L`-Functions -/

private theorem norm_LFunction_le_of_re_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {z : ℂ}
    (hre : 1 - 1 / (2 * (1 + Real.log N)) ≤ z.re) (hnorm : ‖z‖ ≤ 2) :
    ‖χ.LFunction z‖ ≤ 8 * (1 + Real.log N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  set L : ℝ := 1 + Real.log N
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hre_half : 1 / 2 ≤ z.re := by
    have h1 : 1 / (2 * L) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hz_pos : 0 < z.re := by linarith
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, χ k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨N, Eventually.of_forall fun n ↦ ?_⟩
    simpa using χ.norm_sum_Icc_le_level hχ n
  have hint : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) :=
    TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (fun n ↦ χ n) hO hz_pos
  have hsplit : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N : ℝ) ∪ Ioi (N : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hN1).symm
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) (Ioc (1 : ℝ) N) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) (Ioi (N : ℝ)) :=
    hint.mono_set (Set.Ioi_subset_Ioi hN1)
  have hN_pow : (N : ℝ) ^ (1 - z.re) ≤ 2 := by
    have hexp_le : (1 - z.re) * Real.log N ≤ 1 / 2 := by
      have h1 : 1 - z.re ≤ 1 / (2 * L) := by linarith
      have h2 : (1 - z.re) * Real.log N ≤ (1 / (2 * L)) * Real.log N :=
        mul_le_mul_of_nonneg_right h1 hlogN_nonneg
      have h3 : (1 / (2 * L)) * Real.log N ≤ 1 / 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        dsimp [L]
        linarith
      exact h2.trans h3
    calc (N : ℝ) ^ (1 - z.re) = Real.exp (Real.log N * (1 - z.re)) :=
          Real.rpow_def_of_pos hN_pos _
      _ = Real.exp ((1 - z.re) * Real.log N) := by ring_nf
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            norm_num
            have := Real.exp_one_lt_d9
            linarith
          nlinarith [Real.exp_pos (1 / 2)]
  -- Bound on `Ioc 1 N`.
  have hbound1 :
      ‖∫ t in Ioc (1 : ℝ) N, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
        2 * Real.log N := by
    have hinv_int : IntegrableOn (fun t : ℝ ↦ 2 * t⁻¹) (Ioc (1 : ℝ) N) :=
      ((continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hN1] at hx
        exact (by linarith [hx.1] : x ≠ 0)).intervalIntegrable).1.const_mul 2
    have hle1 : ‖∫ t in Ioc (1 : ℝ) N,
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Ioc (1 : ℝ) N, 2 * t⁻¹ := by
      refine norm_integral_le_of_norm_le hinv_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ ≤ t := by
        calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖
            ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ χ.norm_le_one k
          _ = (⌊t⌋₊ : ℝ) := by simp
          _ ≤ t := Nat.floor_le ht_pos.le
      have hcpow : ‖(t : ℂ) ^ (-(z + 1))‖ = t ^ (-(z.re + 1)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp
      have ht_pow : t * t ^ (-(z.re + 1)) = t ^ (1 - z.re) * t⁻¹ := by
        calc t * t ^ (-(z.re + 1))
            = t ^ (1 : ℝ) * t ^ (-(z.re + 1)) := by rw [Real.rpow_one]
          _ = t ^ (1 + -(z.re + 1)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ ((1 - z.re) + (-1 : ℝ)) := by congr 1; ring
          _ = t ^ (1 - z.re) * t ^ (-1 : ℝ) := Real.rpow_add ht_pos _ _
          _ = t ^ (1 - z.re) * t⁻¹ := by rw [Real.rpow_neg_one]
      have ht_pow_le : t ^ (1 - z.re) ≤ 2 := by
        by_cases h1z : 0 ≤ 1 - z.re
        · exact (Real.rpow_le_rpow ht_pos.le ht.2 h1z).trans hN_pow
        · push Not at h1z
          have hle1' : t ^ (1 - z.re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos ht.1.le h1z.le
          linarith
      rw [norm_mul, hcpow]
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ * t ^ (-(z.re + 1))
          ≤ t * t ^ (-(z.re + 1)) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ (1 - z.re) * t⁻¹ := ht_pow
        _ ≤ 2 * t⁻¹ := mul_le_mul_of_nonneg_right ht_pow_le (inv_nonneg.mpr ht_pos.le)
    have heval1 : ∫ t in Ioc (1 : ℝ) N, 2 * t⁻¹ = 2 * Real.log N := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hN1,
        integral_inv_of_pos zero_lt_one hN_pos, div_one]
    exact hle1.trans_eq heval1
  -- Bound on `Ioi N`.
  have hbound2 :
      ‖∫ t in Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤ 4 := by
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ (N : ℝ) * t ^ (-(z.re + 1))) (Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) hN_pos).const_mul _
    have hle2 : ‖∫ t in Ioi (N : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Ioi (N : ℝ), (N : ℝ) * t ^ (-(z.re + 1)) := by
      refine norm_integral_le_of_norm_le hrpow_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hN_pos.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (χ.norm_sum_Icc_le_level hχ _)
        (Real.rpow_nonneg ht_pos.le _)
    have heval2 : ∫ t in Ioi (N : ℝ), (N : ℝ) * t ^ (-(z.re + 1)) =
        (N : ℝ) ^ (1 - z.re) / z.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) hN_pos]
      have hexp : -(z.re + 1) + 1 = -z.re := by ring
      rw [hexp, mul_div_assoc', mul_neg, neg_div_neg_eq]
      congr 1
      calc (N : ℝ) * (N : ℝ) ^ (-z.re)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-z.re) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + -z.re) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (1 - z.re) := by rw [sub_eq_add_neg]
    have hdiv_le : (N : ℝ) ^ (1 - z.re) / z.re ≤ 4 := by
      rw [div_le_iff₀ hz_pos]
      linarith
    exact (hle2.trans_eq heval2).trans hdiv_le
  -- Combine via `LFunction_eq_mul_integral`.
  rw [χ.LFunction_eq_mul_integral hχ hz_pos, hsplit,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2, norm_mul]
  have hsum_norm : ‖(∫ t in Ioc (1 : ℝ) N,
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) +
      ∫ t in Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
      2 * Real.log N + 4 :=
    (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
  calc ‖z‖ * ‖(∫ t in Ioc (1 : ℝ) N,
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) +
        ∫ t in Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖
      ≤ 2 * (2 * Real.log N + 4) :=
        mul_le_mul hnorm hsum_norm (norm_nonneg _) (by norm_num)
    _ ≤ 8 * (1 + Real.log N) := by linarith

/-- **Uniform derivative bound for nonprincipal Dirichlet `L`-functions near `s = 1`**: for any
level `N ≥ 2`, nonprincipal `χ : DirichletCharacter ℂ N`, and real
`σ ∈ [1 - 1 / (4 * (1 + log N)), 1]`, we have `‖deriv χ.LFunction σ‖ ≤ 32 * (1 + log N)^2`. -/
theorem norm_deriv_LFunction_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {σ : ℝ}
    (hσ_lo : 1 - 1 / (4 * (1 + Real.log N)) ≤ σ) (hσ_hi : σ ≤ 1) :
    ‖deriv χ.LFunction (σ : ℂ)‖ ≤ 32 * (1 + Real.log N) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set L : ℝ := 1 + Real.log N
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  set r : ℝ := 1 / (4 * L)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 / 4 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hdiff : DiffContOnCl ℂ χ.LFunction (ball (σ : ℂ) r) :=
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
  have hsph : ∀ z ∈ sphere (σ : ℂ) r, ‖χ.LFunction z‖ ≤ 8 * L := by
    intro z hz
    have hzn : ‖z - (σ : ℂ)‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    have hre : 1 - 1 / (2 * L) ≤ z.re := by
      have h1 : |(z - (σ : ℂ)).re| ≤ r := hzn ▸ Complex.abs_re_le_norm (z - (σ : ℂ))
      have h2 := neg_le_of_abs_le h1
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      have h3 : 2 * r = 1 / (2 * L) := by dsimp [r]; field_simp; ring
      linarith
    have hnorm : ‖z‖ ≤ 2 := by
      have hσ_norm : ‖(σ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact hσ_hi
      calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by rw [hzn]; linarith
        _ ≤ 2 := by linarith
    exact norm_LFunction_le_of_re_ge hN hχ hre hnorm
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hsph
  have hcalc : 8 * L / r = 32 * L ^ 2 := by
    dsimp [r]
    field_simp [show L ≠ 0 by linarith]
    ring
  rwa [hcalc] at hbound

private theorem fundamentalDiscriminantCharCast_eq_ringHomComp
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    fundamentalDiscriminantCharCast ℂ D hD =
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) := by
  ext a
  simp [fundamentalDiscriminantCharCast_apply]

private theorem fundamentalDiscriminantCharCast_discr_ne_one
    {F : Type*} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2) :
    fundamentalDiscriminantCharCast ℂ (discr F) (isFundamentalDiscr_discr hF) ≠ 1 := by
  rw [fundamentalDiscriminantCharCast_eq_ringHomComp]
  exact TauCeti.Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hF

private theorem fundamentalDiscriminantCharCast_LFunction_congr
    {D₁ D₂ : ℤ} (hD₁ : Int.IsFundamentalDiscr D₁) (hD₂ : Int.IsFundamentalDiscr D₂)
    [i₁ : NeZero D₁.natAbs] [i₂ : NeZero D₂.natAbs]
    (h : D₁ = D₂) (s : ℂ) :
    (fundamentalDiscriminantCharCast ℂ D₁ hD₁).LFunction s =
      (fundamentalDiscriminantCharCast ℂ D₂ hD₂).LFunction s := by
  subst h
  rw [Subsingleton.elim i₁ i₂]

/-- Analytic continuation of the quadratic Dedekind zeta factorization to `Re(s) > 0`:
`dedekindZetaMulSubOne F s = dedekindZetaMulSubOne ℚ s * L(s, χ_{d_F})`. -/
theorem dedekindZetaMulSubOne_eq_mul_LFunction_of_finrank_eq_two
    {F : Type*} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2)
    {s : ℂ} (hs : 0 < s.re) :
    dedekindZetaMulSubOne F s =
      dedekindZetaMulSubOne ℚ s *
        (fundamentalDiscriminantCharCast ℂ (discr F)
          (isFundamentalDiscr_discr hF)).LFunction s := by
  let χ : DirichletCharacter ℂ (discr F).natAbs :=
    fundamentalDiscriminantCharCast ℂ (discr F) (isFundamentalDiscr_discr hF)
  have hχ_ne : χ ≠ 1 := fundamentalDiscriminantCharCast_discr_ne_one hF
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLHS : AnalyticOnNhd ℂ (dedekindZetaMulSubOne F) {z : ℂ | 0 < z.re} :=
    (differentiableOn_dedekindZetaMulSubOne (K := F)).analyticOnNhd hopen
  have hRHS : AnalyticOnNhd ℂ (fun z ↦ dedekindZetaMulSubOne ℚ z * χ.LFunction z)
      {z : ℂ | 0 < z.re} :=
    ((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).mul
      (DirichletCharacter.differentiable_LFunction hχ_ne).differentiableOn).analyticOnNhd hopen
  have hagree : dedekindZetaMulSubOne F =ᶠ[𝓝 (2 : ℂ)]
      fun z ↦ dedekindZetaMulSubOne ℚ z * χ.LFunction z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hrat : dedekindZeta ℚ z = riemannZeta z := by
      rw [← dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
        dedekindZetaCont_rat_eq_riemannZeta (by linarith) hz1]
    rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaMulSubOne_eq_mul hz0 hz1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz, hrat,
      TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hF hz, mul_assoc,
      ← fundamentalDiscriminantCharCast_eq_ringHomComp (isFundamentalDiscr_discr hF)]
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree hs

/-- For a quadratic number field `F`, `dedekindZetaCont F β = 0` (`β ∈ (0, 1)`) implies
`L(β, χ_{d_F}) = 0`. -/
theorem LFunction_eq_zero_of_dedekindZetaCont_eq_zero
    {F : Type*} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hζ : dedekindZetaCont F (β : ℂ) = 0) :
    (fundamentalDiscriminantCharCast ℂ (discr F) (isFundamentalDiscr_discr hF)).LFunction
      (β : ℂ) = 0 := by
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ₀
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀.ne'
  have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have heq := dedekindZetaMulSubOne_eq_mul_LFunction_of_finrank_eq_two hF hβ_re
  rw [dedekindZetaMulSubOne_eq_mul hβ0 hβ1, dedekindZetaMulSubOne_eq_mul hβ0 hβ1,
    hζ, mul_zero] at heq
  have hne : ((β : ℂ) - 1) * dedekindZetaCont ℚ (β : ℂ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hβ1) (dedekindZetaCont_rat_ne_zero_of_Ioo hβ₀ hβ₁)
  exact (mul_eq_zero.mp heq.symm).resolve_left hne

/-- If a quadratic number field `F` has a real zero `β ∈ [1 - 1 / (4 * (1 + log |d_F|)), 1)` of
`dedekindZetaCont F`, then `dedekindZeta_residue F ≤ 32 * (1 + log |d_F|)^2 * (1 - β)`. -/
theorem dedekindZeta_residue_le_of_zero_of_finrank_eq_two
    {F : Type*} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2)
    {β : ℝ} (hβ_lo : 1 - 1 / (4 * (1 + Real.log ((discr F).natAbs : ℝ))) ≤ β) (hβ_hi : β < 1)
    (hζ : dedekindZetaCont F (β : ℂ) = 0) :
    dedekindZeta_residue F ≤
      32 * (1 + Real.log ((discr F).natAbs : ℝ)) ^ 2 * (1 - β) := by
  let hfund := isFundamentalDiscr_discr hF
  let _ : NeZero (discr F).natAbs := hfund.neZero_natAbs
  let χ : DirichletCharacter ℂ (discr F).natAbs :=
    fundamentalDiscriminantCharCast ℂ (discr F) hfund
  have hχ_ne : χ ≠ 1 := fundamentalDiscriminantCharCast_discr_ne_one hF
  have hD_ge2 : 2 ≤ (discr F).natAbs := by
    by_contra hlt
    push Not at hlt
    have hD_pos : 0 < (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
    have hD1 : (discr F).natAbs = 1 := by omega
    have hcases := Int.natAbs_eq (discr F)
    rw [hD1] at hcases
    rcases hcases with h1 | hm1
    · exact hχ_ne ((fundamentalDiscriminantCharCast_eq_one_iff hfund).mpr h1)
    · have hmod := hfund.emod_four_eq_zero_or_one
      rw [hm1] at hmod
      omega
  have hβ_pos : 0 < β := by
    have h1 : (1 : ℝ) ≤ (discr F).natAbs := by exact_mod_cast (by omega : 1 ≤ (discr F).natAbs)
    have h2 : 1 / (4 * (1 + Real.log ((discr F).natAbs : ℝ))) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith [Real.log_nonneg h1]) (by norm_num)]
      linarith [Real.log_nonneg h1]
    linarith
  have hLβ : χ.LFunction (β : ℂ) = 0 :=
    LFunction_eq_zero_of_dedekindZetaCont_eq_zero hF hβ_pos hβ_hi hζ
  have hL1 : χ.LFunction (1 : ℂ) = (dedekindZeta_residue F : ℂ) := by
    dsimp [χ]
    rw [fundamentalDiscriminantCharCast_eq_ringHomComp hfund]
    exact (TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hF).symm
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ ↦ χ.LFunction (x : ℂ))
    (f' := fun x : ℝ ↦ deriv χ.LFunction (x : ℂ))
    (C := 32 * (1 + Real.log ((discr F).natAbs : ℝ)) ^ 2)
    (fun x _ ↦ ((DirichletCharacter.differentiable_LFunction hχ_ne (x : ℂ)).hasDerivAt.comp_ofReal
      ).hasDerivWithinAt)
    (fun x hx ↦ norm_deriv_LFunction_le hD_ge2 hχ_ne (hβ_lo.trans hx.1) hx.2.le)
    1 (right_mem_Icc.mpr hβ_hi.le)
  rw [Complex.ofReal_one, hL1, hLβ, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg (dedekindZeta_residue_pos F).le] at hmvt
  exact hmvt

/-! ### Part 3: Squarefree Radicands and Biquadratic Compositum -/

/-- Two distinct squarefree integers cannot have a rational-square product. -/
private theorem not_isSquare_mul_of_squarefree_ne {a b : ℤ}
    (ha : Squarefree a) (hb : Squarefree b) (hne : a ≠ b) :
    ¬ IsSquare ((a : ℚ) * (b : ℚ)) := by
  rintro ⟨q, hq⟩
  have hq_sq : (a : ℚ) * (b : ℚ) = q ^ 2 := by rw [sq, hq]
  have hab_nonneg : 0 ≤ a * b := by
    have : (0 : ℚ) ≤ (a * b : ℤ) := by
      rw [Int.cast_mul, hq_sq]
      exact sq_nonneg q
    exact_mod_cast this
  have hprod_eq : (a * b : ℤ) * (q.den : ℤ) ^ 2 = (q.num : ℤ) ^ 2 := by
    have hq_rat : (a * b : ℤ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
      calc ((a * b : ℤ) : ℚ) * (q.den : ℚ) ^ 2
          = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [Int.cast_mul, hq_sq]
        _ = (q * q.den) ^ 2 := by ring
        _ = (q.num : ℚ) ^ 2 := by rw [Rat.mul_den_eq_num]
    exact_mod_cast hq_rat
  have hnat_sq : IsSquare (a.natAbs * b.natAbs) := by
    have h1 : (a.natAbs * b.natAbs) * q.den ^ 2 = q.num.natAbs ^ 2 := by
      have := congrArg Int.natAbs hprod_eq
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hden_pos : 0 < q.den := q.pos
    have hdvd : q.den ∣ q.num.natAbs := by
      have hd2 : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨a.natAbs * b.natAbs, by linarith⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd2
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    have h2 : a.natAbs * b.natAbs * q.den ^ 2 = (m * m) * q.den ^ 2 := by
      calc a.natAbs * b.natAbs * q.den ^ 2 = q.num.natAbs ^ 2 := h1
        _ = (q.den * m) ^ 2 := by rw [hm]
        _ = (m * m) * q.den ^ 2 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hden_pos.ne') h2
  have ha_nat : Squarefree a.natAbs := Int.squarefree_natAbs.mpr ha
  have hb_nat : Squarefree b.natAbs := Int.squarefree_natAbs.mpr hb
  have hnat_eq : a.natAbs = b.natAbs := by
    set g := Nat.gcd a.natAbs b.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha.ne_zero)
    obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a.natAbs b.natAbs
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a.natAbs b.natAbs
    have hcop : Nat.Coprime u v := by
      have hgcd : Nat.gcd (g * u) (g * v) = g := by rw [← hu, ← hv]
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd)
    have huv_sq : IsSquare (u * v) := by
      obtain ⟨k, hk⟩ := hnat_sq
      have hgk : g ∣ k := by
        have h2 : g ^ 2 ∣ k ^ 2 := ⟨u * v, by
          calc k ^ 2 = k * k := sq k
            _ = a.natAbs * b.natAbs := hk.symm
            _ = (g * u) * (g * v) := congrArg₂ (· * ·) hu hv
            _ = g ^ 2 * (u * v) := by ring⟩
        exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2
      obtain ⟨r, rfl⟩ := hgk
      refine ⟨r, ?_⟩
      have h3 : (g * g) * (u * v) = (g * g) * (r * r) := by
        calc (g * g) * (u * v) = (g * u) * (g * v) := by ring
          _ = a.natAbs * b.natAbs := by rw [← hu, ← hv]
          _ = (g * r) * (g * r) := hk
          _ = (g * g) * (r * r) := by ring
      exact mul_left_cancel₀ (mul_ne_zero hg_pos.ne' hg_pos.ne') h3
    have hfactor_eq_one : ∀ {x y : ℕ}, Squarefree x → Nat.Coprime x y → IsSquare (x * y) →
        x = 1 := by
      intro x y hx hxy ⟨r, hr⟩
      by_contra hx1
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
      have hpr : p ∣ r := hp.dvd_mul.mp (hr ▸ hpx.mul_right y) |> fun h ↦ h.elim id id
      have hp2xy : p * p ∣ x * y := hr ▸ mul_dvd_mul hpr hpr
      have hcop_py : Nat.Coprime p y :=
        (hp.coprime_iff_not_dvd).mpr fun hpy ↦ hp.not_isUnit
          (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (hxy ▸ Nat.dvd_gcd hpx hpy)))
      have hp2x : p * p ∣ x := (hcop_py.mul_left hcop_py).dvd_of_dvd_mul_right hp2xy
      exact hp.not_isUnit (hx p hp2x)
    have hu1 : u = 1 := hfactor_eq_one (ha_nat.squarefree_of_dvd ⟨g, by rw [hu, mul_comm]⟩)
      hcop huv_sq
    have hv1 : v = 1 := hfactor_eq_one (hb_nat.squarefree_of_dvd ⟨g, by rw [hv, mul_comm]⟩)
      hcop.symm (by rwa [mul_comm])
    calc a.natAbs = g * u := hu
      _ = g * 1 := by rw [hu1]
      _ = g * v := by rw [hv1]
      _ = b.natAbs := hv.symm
  have hab_eq : a = b ∨ a = -b := Int.natAbs_eq_natAbs_iff.mp hnat_eq
  rcases hab_eq with rfl | rfl
  · exact hne rfl
  · have hb0 : b ≠ 0 := hb.ne_zero
    have hneg : -b * b < 0 := by nlinarith [sq_pos_of_ne_zero hb0]
    linarith

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl ((ZMod.val_eq_zero x).mp h)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one])

private theorem zmod2_neg_one_pow_add (x y : ZMod 2) :
    (-1 : ℂˣ) ^ (x + y).val = (-1 : ℂˣ) ^ x.val * (-1 : ℂˣ) ^ y.val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [hv0, hv1, h11]

private theorem trace_eq_zero_of_exists_aut_neg {L : Type*} [Field L] [NumberField L]
    [IsGalois ℚ L] {x : L} (σ : L ≃ₐ[ℚ] L) (hσ : σ x = -x) :
    Algebra.trace ℚ L x = 0 := by
  have hsum : algebraMap ℚ L (Algebra.trace ℚ L x) = ∑ τ : L ≃ₐ[ℚ] L, τ x :=
    _root_.trace_eq_sum_automorphisms (K := ℚ) (L := L) x
  have hshift : ∑ τ : L ≃ₐ[ℚ] L, τ x = ∑ τ : L ≃ₐ[ℚ] L, (τ * σ) x :=
    (Equiv.sum_comp (Equiv.mulRight σ) (fun τ : L ≃ₐ[ℚ] L ↦ τ x)).symm
  have hneg : ∑ τ : L ≃ₐ[ℚ] L, (τ * σ) x = -(∑ τ : L ≃ₐ[ℚ] L, τ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [AlgEquiv.mul_apply, hσ, map_neg]
  have h2 : (2 : L) * algebraMap ℚ L (Algebra.trace ℚ L x) = 0 := by
    rw [hsum]
    have h0 : ∑ τ : L ≃ₐ[ℚ] L, τ x = -(∑ τ : L ≃ₐ[ℚ] L, τ x) := hshift.trans hneg
    calc (2 : L) * ∑ τ : L ≃ₐ[ℚ] L, τ x
        = (∑ τ : L ≃ₐ[ℚ] L, τ x) + ∑ τ : L ≃ₐ[ℚ] L, τ x := two_mul _
      _ = (∑ τ : L ≃ₐ[ℚ] L, τ x) + -(∑ τ : L ≃ₐ[ℚ] L, τ x) := by rw [← h0]
      _ = 0 := add_neg_cancel _
  have hmap0 : algebraMap ℚ L (Algebra.trace ℚ L x) = 0 :=
    (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact (algebraMap ℚ L).injective (by simpa using hmap0)

/-- Identification of the continued Artin–Hecke `L`-function of a nontrivial quadratic character of
an abelian Galois extension `L / ℚ` with the classical Dirichlet `L`-function of the fixed field
`E = L^{ker χ}`. -/
private theorem continuedLFunction_primitiveArtinChar_eq_LFunction_fixedField
    {L : Type} [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    {χ : Gal(L/ℚ) →* ℂˣ} (hχ : χ ≠ 1)
    (hE2 : Module.finrank ℚ (IntermediateField.fixedField χ.ker) = 2)
    {s : ℂ} (hs : 0 < s.re) :
    continuedLFunctionOfWeight
      (primitiveArtinCharacter ℚ L χ).character.toUnitaryIdealWeight s =
      (fundamentalDiscriminantCharCast ℂ (discr (IntermediateField.fixedField χ.ker))
        (isFundamentalDiscr_discr hE2)).LFunction s := by
  classical
  open scoped IsMulCommutative in
  let E := IntermediateField.fixedField χ.ker
  let _ : IsAbelianGalois ℚ E := IsAbelianGalois.tower_bot ℚ E L
  let ψ : Gal(E/ℚ) →* ℂˣ := descendToFixedFieldKer χ
  have hgalE : Nat.card Gal(E/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank ℚ E, hE2]
  have hψ_ne : ψ ≠ 1 := by
    intro h1
    apply hχ
    ext σ
    have hcomp := descendToFixedFieldKer_restrictNormalHom_apply χ σ
    rw [← hcomp]
    change (ψ (AlgEquiv.restrictNormalHom E σ) : ℂ) = (1 : ℂˣ)
    rw [h1]
    simp
  have hcard_chars : Fintype.card (Gal(E/ℚ) →* ℂˣ) = 2 := by
    let cg : CommGroup Gal(E/ℚ) :=
      { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
    let _ : NeZero (Monoid.exponent Gal(E/ℚ)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(E/ℚ)) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
    rw [← Nat.card_eq_fintype_card,
      @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(E/ℚ) ℂ cg inferInstance _ _, hgalE]
  have herase : (Finset.univ : Finset (Gal(E/ℚ) →* ℂˣ)).erase 1 = {ψ} := by
    have hcard_er : ((Finset.univ : Finset (Gal(E/ℚ) →* ℂˣ)).erase 1).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard_chars]
    have hmem : ψ ∈ (Finset.univ : Finset (Gal(E/ℚ) →* ℂˣ)).erase 1 :=
      Finset.mem_erase.mpr ⟨hψ_ne, Finset.mem_univ _⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun φ hφ ↦ by
      have hle : ({φ, ψ} : Finset _).card ≤ 1 := by
        rw [← hcard_er]
        exact Finset.card_le_card (Finset.insert_subset hφ (Finset.singleton_subset_iff.mpr hmem))
      by_contra hne
      rw [Finset.card_pair hne] at hle
      omega⟩
  let χE : DirichletCharacter ℂ (discr E).natAbs :=
    fundamentalDiscriminantCharCast ℂ (discr E) (isFundamentalDiscr_discr hE2)
  have hχE_ne : χE ≠ 1 := fundamentalDiscriminantCharCast_discr_ne_one hE2
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUeq : {z : ℂ | 1 - 1 / (Module.finrank ℚ ℚ : ℝ) < z.re} = {z : ℂ | 0 < z.re} := by
    ext z; simp
  have hLHS : AnalyticOnNhd ℂ
      (continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ L χ).character.toUnitaryIdealWeight) {z : ℂ | 0 < z.re} := by
    have hd := differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ
    rw [hUeq] at hd
    exact hd.analyticOnNhd hopen
  have hRHS : AnalyticOnNhd ℂ χE.LFunction {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχE_ne).differentiableOn.analyticOnNhd hopen
  have hagree : continuedLFunctionOfWeight
      (primitiveArtinCharacter ℚ L χ).character.toUnitaryIdealWeight =ᶠ[𝓝 (2 : ℂ)]
        χE.LFunction := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hrat : dedekindZeta ℚ z = riemannZeta z := by
      rw [← dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
        dedekindZetaCont_rat_eq_riemannZeta (by linarith) hz1]
    have h1 := dedekindZeta_eq_dedekindZeta_mul_prod_continuedLFunctionOfWeight ℚ E hz
    rw [herase, Finset.prod_singleton,
      primitiveArtinCharacter_descendToFixedFieldKer χ] at h1
    have h2 := TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hE2 hz
    rw [← hrat, ← fundamentalDiscriminantCharCast_eq_ringHomComp (isFundamentalDiscr_discr hE2)]
      at h2
    exact mul_left_cancel₀ (dedekindZeta_ne_zero_of_one_lt_re hz) (h1.symm.trans h2)
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree hs

private theorem discr_eq_fundamentalDiscriminant_of_sq
    {E : Type*} [Field E] [NumberField E] (hE : Module.finrank ℚ E = 2)
    {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) {y : E} (hy : y ^ 2 = algebraMap ℤ E d) :
    discr E = fundamentalDiscriminant d := by
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) := by
    simpa using not_isSquare_mul_of_squarefree_ne hsf squarefree_one hd1
  let θ' : 𝓞 E := NumberField.integralSqrt hy
  have hmin' : minpoly ℤ θ' = X ^ 2 - C d := NumberField.minpoly_integralSqrt hy hnsq
  have hgen' : Algebra.adjoin ℚ {(θ' : E)} = ⊤ := by
    have hcoe : (θ' : E) = y := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
    rw [hcoe]
    have hy_int : IsIntegral ℚ y := IsIntegral.of_pow (n := 2) (by norm_num)
      (by rw [hy, IsScalarTower.algebraMap_apply ℤ ℚ E]; exact isIntegral_algebraMap)
    have hdeg2 : (minpoly ℚ y).natDegree = 2 := by
      have hdvd : minpoly ℚ y ∣ X ^ 2 - C (d : ℚ) :=
        minpoly.dvd ℚ y (by simp [hy])
      have hne0 : (X ^ 2 - C (d : ℚ) : Polynomial ℚ) ≠ 0 :=
        (Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num)).ne_zero
      have hdeg_le : (minpoly ℚ y).natDegree ≤ 2 :=
        (Polynomial.natDegree_le_of_dvd hdvd hne0).trans (by compute_degree!)
      have hdeg_pos : 0 < (minpoly ℚ y).natDegree := minpoly.natDegree_pos hy_int
      have hdeg_ne1 : (minpoly ℚ y).natDegree ≠ 1 := by
        intro h1
        have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
        have hlc : (minpoly ℚ y).coeff 1 = 1 := by
          rw [← h1]; exact (minpoly.monic hy_int).leadingCoeff
        have heval := congrArg (Polynomial.aeval y) hlin
        rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.aeval_C, hlc, map_one, one_mul] at heval
        have hyq : y = algebraMap ℚ E (-(minpoly ℚ y).coeff 0) := by
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left heval.symm
        apply hnsq
        refine ⟨-(minpoly ℚ y).coeff 0, ?_⟩
        apply (algebraMap ℚ E).injective
        rw [map_mul, ← hyq, ← sq, hy, IsScalarTower.algebraMap_apply ℤ ℚ E,
          eq_intCast (algebraMap ℤ ℚ) d]
      omega
    have hadj_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({y} : Set E)) = 2 := by
      rw [IntermediateField.adjoin.finrank hy_int, hdeg2]
    have htop_if : IntermediateField.adjoin ℚ ({y} : Set E) = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq le_top
        (by rw [hadj_fin, IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hE])
    have hsub := congrArg IntermediateField.toSubalgebra htop_if
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)] at hsub
    exact hsub
  exact discr_eq_fundamentalDiscriminant hmin' hgen' hsf

/-- **Biquadratic compositum for two quadratic fields with distinct discriminants**: constructs a
degree-`4` number field `L` and a third quadratic field `K₂` such that
`|d_L| ≤ 256 * |d_{F₀}|^2 * |d_F|^2`, `|d_{K₂}| ≤ |d_L|`,
`dedekindZeta_residue L = dedekindZeta_residue F₀ * dedekindZeta_residue F *
dedekindZeta_residue K₂`, and every real zero of `dedekindZetaCont F₀` in `(0, 1)` is also a zero
of `dedekindZetaCont L`. -/
theorem exists_biquadratic_field_of_discr_ne
    (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
    (hF₀ : Module.finrank ℚ F₀ = 2) (hF : Module.finrank ℚ F = 2)
    (hne : discr F₀ ≠ discr F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = 4 ∧
      (discr L).natAbs ≤ 256 * (discr F₀).natAbs ^ 2 * (discr F).natAbs ^ 2 ∧
      (∀ β : ℝ, 0 < β → β < 1 → dedekindZetaCont F₀ (β : ℂ) = 0 →
        dedekindZetaCont L (β : ℂ) = 0) ∧
      ∃ (K₂ : Type) (_ : Field K₂) (_ : NumberField K₂),
        Module.finrank ℚ K₂ = 2 ∧
        (discr K₂).natAbs ≤ (discr L).natAbs ∧
        dedekindZeta_residue L =
          dedekindZeta_residue F₀ * dedekindZeta_residue F * dedekindZeta_residue K₂ := by
  classical
  -- Step 1: Extract squarefree radicands `d₀, d` with `discr F₀ = fundamentalDiscriminant d₀`, etc.
  obtain ⟨θ₀, d₀, hmin₀, hgen₀, hsf₀⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hF₀
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hF
  have hD₀ : discr F₀ = fundamentalDiscriminant d₀ :=
    discr_eq_fundamentalDiscriminant hmin₀ hgen₀ hsf₀
  have hD : discr F = fundamentalDiscriminant d :=
    discr_eq_fundamentalDiscriminant hmin hgen hsf
  have hd₀_ne1 : d₀ ≠ 1 := by
    intro h1
    have hD₀1 : discr F₀ = 1 := by rw [hD₀, h1, fundamentalDiscriminant_def]; decide
    exact (fundamentalDiscriminantCharCast_discr_ne_one hF₀)
      ((fundamentalDiscriminantCharCast_eq_one_iff (isFundamentalDiscr_discr hF₀)).mpr hD₀1)
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have hD1 : discr F = 1 := by rw [hD, h1, fundamentalDiscriminant_def]; decide
    exact (fundamentalDiscriminantCharCast_discr_ne_one hF)
      ((fundamentalDiscriminantCharCast_eq_one_iff (isFundamentalDiscr_discr hF)).mpr hD1)
  have hd_ne : d₀ ≠ d := fun h ↦ hne (by rw [hD₀, hD, h])
  have hd₀_le : d₀.natAbs ≤ (discr F₀).natAbs := by
    rw [hD₀, fundamentalDiscriminant_def]
    split_ifs
    · exact le_rfl
    · rw [Int.natAbs_mul]
      change d₀.natAbs ≤ 4 * d₀.natAbs
      omega
  have hd_le : d.natAbs ≤ (discr F).natAbs := by
    rw [hD, fundamentalDiscriminant_def]
    split_ifs
    · exact le_rfl
    · rw [Int.natAbs_mul]
      change d.natAbs ≤ 4 * d.natAbs
      omega
  -- Step 2: Construct `L = ℚ(α₀, α) ⊂ ℂ` with `α₀^2 = d₀`, `α^2 = d`.
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_pow_nat_eq (d₀ : ℂ) (by norm_num : 0 < 2)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (by norm_num : 0 < 2)
  let rad : Fin 2 → ℚ := ![(d₀ : ℚ), (d : ℚ)]
  let root : Fin 2 → ℂ := ![α₀, α]
  have hroot : ∀ i : Fin 2, root i ^ 2 = algebraMap ℚ ℂ (rad i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa [root, rad] using hα₀
    · simpa [root, rad] using hα
  have hindep : ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, rad i) := by
    intro S hSne
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_pair (by decide)]
      simpa [rad] using not_isSquare_mul_of_squarefree_ne hsf₀ hsf hd_ne
    · have hS : S = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_singleton]
      simpa [rad] using not_isSquare_mul_of_squarefree_ne hsf₀ squarefree_one hd₀_ne1
    · have hS : S = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_singleton]
      simpa [rad] using not_isSquare_mul_of_squarefree_ne hsf squarefree_one hd_ne1
    · exfalso
      obtain ⟨i, hi⟩ := hSne
      fin_cases i
      · exact h0 hi
      · exact h1 hi
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range root)
  let _ : FiniteDimensional ℚ L := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot
  let _ : NumberField L := { to_finiteDimensional := inferInstance }
  let _ : IsAbelianGalois ℚ L := TauCeti.Multiquadratic.isAbelianGalois hroot
  have hfinL : Module.finrank ℚ L = 4 := by
    simpa using TauCeti.Multiquadratic.finrank_adjoin_range hroot hindep
  let eGal : Gal(L/ℚ) ≃* Multiplicative (Fin 2 → ZMod 2) :=
    TauCeti.Multiquadratic.galoisGroupEquiv hroot hindep
  -- Step 3: Discriminant bound via the integral basis `{1, g₀, g₁, g₀ * g₁}`.
  let g₀ : L := gen (K := ℚ) root 0
  let g₁ : L := gen (K := ℚ) root 1
  have hg₀_sq : g₀ ^ 2 = algebraMap ℚ L (d₀ : ℚ) := TauCeti.Multiquadratic.gen_sq hroot 0
  have hg₁_sq : g₁ ^ 2 = algebraMap ℚ L (d : ℚ) := TauCeti.Multiquadratic.gen_sq hroot 1
  let σ₀ : Gal(L/ℚ) := eGal.symm (Multiplicative.ofAdd ![1, 0])
  let σ₁ : Gal(L/ℚ) := eGal.symm (Multiplicative.ofAdd ![0, 1])
  have hsign₀ : signPattern root σ₀ = ![1, 0] := by
    have h := eGal.apply_symm_apply (Multiplicative.ofAdd (![1, 0] : Fin 2 → ZMod 2))
    rw [galoisGroupEquiv_apply] at h
    exact Multiplicative.ofAdd.injective h
  have hsign₁ : signPattern root σ₁ = ![0, 1] := by
    have h := eGal.apply_symm_apply (Multiplicative.ofAdd (![0, 1] : Fin 2 → ZMod 2))
    rw [galoisGroupEquiv_apply] at h
    exact Multiplicative.ofAdd.injective h
  have hσ₀_g₀ : σ₀ g₀ = -g₀ := by
    have h := aut_gen_eq_signPattern hroot σ₀ 0
    rw [hsign₀] at h
    simpa [g₀, ZMod.val_one] using h
  have hσ₀_g₁ : σ₀ g₁ = g₁ := by
    have h := aut_gen_eq_signPattern hroot σ₀ 1
    rw [hsign₀] at h
    simpa [g₁] using h
  have hσ₁_g₀ : σ₁ g₀ = g₀ := by
    have h := aut_gen_eq_signPattern hroot σ₁ 0
    rw [hsign₁] at h
    simpa [g₀] using h
  have hσ₁_g₁ : σ₁ g₁ = -g₁ := by
    have h := aut_gen_eq_signPattern hroot σ₁ 1
    rw [hsign₁] at h
    simpa [g₁, ZMod.val_one] using h
  have htr_g₀ : Algebra.trace ℚ L g₀ = 0 := trace_eq_zero_of_exists_aut_neg σ₀ hσ₀_g₀
  have htr_g₁ : Algebra.trace ℚ L g₁ = 0 := trace_eq_zero_of_exists_aut_neg σ₁ hσ₁_g₁
  have htr_g₀₁ : Algebra.trace ℚ L (g₀ * g₁) = 0 :=
    trace_eq_zero_of_exists_aut_neg σ₀ (by rw [map_mul, hσ₀_g₀, hσ₀_g₁, neg_mul])
  have htr_alg : ∀ q : ℚ, Algebra.trace ℚ L (algebraMap ℚ L q) = 4 * q := fun q ↦ by
    rw [Algebra.trace_algebraMap, hfinL]; norm_num
  have htr_smul : ∀ (q : ℚ) (x : L), Algebra.trace ℚ L (algebraMap ℚ L q * x) =
      q * Algebra.trace ℚ L x := fun q x ↦ by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let b : Fin 4 → L := ![1, g₀, g₁, g₀ * g₁]
  let diag : Fin 4 → ℚ := ![4, 4 * (d₀ : ℚ), 4 * (d : ℚ), 4 * (d₀ : ℚ) * (d : ℚ)]
  have htrM : Algebra.traceMatrix ℚ b = Matrix.diagonal diag := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    fin_cases i <;> fin_cases j
    · simpa [b, diag] using htr_alg 1
    · simpa [b, diag] using htr_g₀
    · simpa [b, diag] using htr_g₁
    · simpa [b, diag] using htr_g₀₁
    · simpa [b, diag] using htr_g₀
    · simpa [b, diag, ← sq, hg₀_sq] using htr_alg (d₀ : ℚ)
    · simpa [b, diag] using htr_g₀₁
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.diagonal_apply_ne, b, Matrix.cons_val_one, Matrix.cons_val]
      rw [show g₀ * (g₀ * g₁) = g₀ ^ 2 * g₁ by ring, hg₀_sq, htr_smul, htr_g₁, mul_zero]
    · simpa [b, diag] using htr_g₁
    · simpa [b, diag, mul_comm] using htr_g₀₁
    · simpa [b, diag, ← sq, hg₁_sq] using htr_alg (d : ℚ)
    · simp only [Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.diagonal_apply_ne, b, Matrix.cons_val]
      rw [show g₁ * (g₀ * g₁) = g₁ ^ 2 * g₀ by ring, hg₁_sq, htr_smul, htr_g₀, mul_zero]
    · simpa [b, diag] using htr_g₀₁
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.mk_one, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.diagonal_apply_ne, b, Matrix.cons_val, Matrix.cons_val_one]
      rw [show g₀ * g₁ * g₀ = g₀ ^ 2 * g₁ by ring, hg₀_sq, htr_smul, htr_g₁, mul_zero]
    · simp only [Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.diagonal_apply_ne, b, Matrix.cons_val]
      rw [show g₀ * g₁ * g₁ = g₁ ^ 2 * g₀ by ring, hg₁_sq, htr_smul, htr_g₀, mul_zero]
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.diagonal_apply_eq, b, diag, Matrix.cons_val]
      rw [show g₀ * g₁ * (g₀ * g₁) = g₀ ^ 2 * g₁ ^ 2 by ring, hg₀_sq, hg₁_sq, ← map_mul,
        htr_alg]
      ring
  have hdiag_ne : ∀ i : Fin 4, diag i ≠ 0 := by
    have hd₀_ne0 : (d₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsf₀.ne_zero
    have hd_ne0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsf.ne_zero
    intro i
    fin_cases i <;> simp [diag, hd₀_ne0, hd_ne0]
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : Algebra.trace ℚ L ((∑ j : Fin 4, c j • b j) * b i) = 0 := by
      rw [hc, zero_mul, map_zero]
    rw [Finset.sum_mul, map_sum] at h0
    have hsum_eq : ∑ j : Fin 4, Algebra.trace ℚ L (c j • b j * b i) = c i * diag i := by
      rw [Finset.sum_eq_single i]
      · rw [smul_mul_assoc, map_smul, smul_eq_mul]
        have he := congrFun (congrFun htrM i) i
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.diagonal_apply_eq] at he
        rw [he]
      · intro j _ hji
        rw [smul_mul_assoc, map_smul, smul_eq_mul]
        have he := congrFun (congrFun htrM j) i
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          Matrix.diagonal_apply_ne _ hji] at he
        rw [he, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hdiag_ne i)
  let B : Module.Basis (Fin 4) ℚ L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfinL])
  have hg₀_int : IsIntegral ℤ g₀ := by
    refine ⟨X ^ 2 - C d₀, Polynomial.monic_X_pow_sub_C d₀ (by norm_num), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hg₀_sq, IsScalarTower.algebraMap_apply ℤ ℚ L,
      eq_intCast (algebraMap ℤ ℚ) d₀, sub_self]
  have hg₁_int : IsIntegral ℤ g₁ := by
    refine ⟨X ^ 2 - C d, Polynomial.monic_X_pow_sub_C d (by norm_num), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hg₁_sq, IsScalarTower.algebraMap_apply ℤ ℚ L,
      eq_intCast (algebraMap ℤ ℚ) d, sub_self]
  have hB_int : ∀ i : Fin 4, IsIntegral ℤ (B i) := by
    intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i
    · exact isIntegral_one
    · exact hg₀_int
    · exact hg₁_int
    · exact hg₀_int.mul hg₁_int
  have hdisc_B : Algebra.discr ℚ (B : Fin 4 → L) = ((256 * d₀ ^ 2 * d ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.discr_def, coe_basisOfLinearIndependentOfCardEqFinrank, htrM, Matrix.det_diagonal,
      Fin.prod_univ_four]
    simp [diag]
    ring
  have hdiscrL_le : (discr L).natAbs ≤ 256 * (discr F₀).natAbs ^ 2 * (discr F).natAbs ^ 2 := by
    have h1 := NumberField.natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int B hB_int hdisc_B
    have h2 : (256 * d₀ ^ 2 * d ^ 2 : ℤ).natAbs = 256 * d₀.natAbs ^ 2 * d.natAbs ^ 2 := by
      simp [Int.natAbs_mul, Int.natAbs_pow]
    rw [h2] at h1
    exact h1.trans (by gcongr)
  -- Step 4: Enumerate the 3 nontrivial characters of `Gal(L/ℚ)` and identify their fixed fields.
  let charOfVec : (Fin 2 → ZMod 2) → (Gal(L/ℚ) →* ℂˣ) := fun v ↦
    { toFun := fun σ ↦ (-1 : ℂˣ) ^ (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1).val
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        simp only [signPattern_mul hroot, Pi.add_apply, mul_add]
        have hr : v 0 * signPattern root σ 0 + v 0 * signPattern root τ 0 +
            (v 1 * signPattern root σ 1 + v 1 * signPattern root τ 1) =
            (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1) +
            (v 0 * signPattern root τ 0 + v 1 * signPattern root τ 1) := by ring
        rw [hr, zmod2_neg_one_pow_add] }
  let χ₀ : Gal(L/ℚ) →* ℂˣ := charOfVec ![1, 0]
  let χ₁ : Gal(L/ℚ) →* ℂˣ := charOfVec ![0, 1]
  let χ₂ : Gal(L/ℚ) →* ℂˣ := charOfVec ![1, 1]
  have hχ₀_σ₀ : χ₀ σ₀ = -1 := by simp [χ₀, charOfVec, hsign₀, ZMod.val_one]
  have hχ₀_σ₁ : χ₀ σ₁ = 1 := by simp [χ₀, charOfVec, hsign₁]
  have hχ₁_σ₀ : χ₁ σ₀ = 1 := by simp [χ₁, charOfVec, hsign₀]
  have hχ₁_σ₁ : χ₁ σ₁ = -1 := by simp [χ₁, charOfVec, hsign₁, ZMod.val_one]
  have hχ₂_σ₀ : χ₂ σ₀ = -1 := by simp [χ₂, charOfVec, hsign₀, ZMod.val_one]
  have hχ₂_σ₁ : χ₂ σ₁ = -1 := by simp [χ₂, charOfVec, hsign₁, ZMod.val_one]
  have hneg1_ne1 : (-1 : ℂˣ) ≠ 1 := by
    intro h; have := congrArg Units.val h; norm_num at this
  have hχ₀_ne1 : χ₀ ≠ 1 := fun h ↦ hneg1_ne1 (by simpa [h] using hχ₀_σ₀.symm)
  have hχ₁_ne1 : χ₁ ≠ 1 := fun h ↦ hneg1_ne1 (by simpa [h] using hχ₁_σ₁.symm)
  have hχ₂_ne1 : χ₂ ≠ 1 := fun h ↦ hneg1_ne1 (by simpa [h] using hχ₂_σ₀.symm)
  have hχ₀₁_ne : χ₀ ≠ χ₁ := fun h ↦ hneg1_ne1 (by rw [← hχ₀_σ₀, h, hχ₁_σ₀])
  have hχ₀₂_ne : χ₀ ≠ χ₂ := fun h ↦ hneg1_ne1 (by rw [← hχ₂_σ₁, ← h, hχ₀_σ₁])
  have hχ₁₂_ne : χ₁ ≠ χ₂ := fun h ↦ hneg1_ne1 (by rw [← hχ₂_σ₀, ← h, hχ₁_σ₀])
  have hcard_chars : Fintype.card (Gal(L/ℚ) →* ℂˣ) = 4 := by
    open scoped IsMulCommutative in
    let cg : CommGroup Gal(L/ℚ) :=
      { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
    let _ : NeZero (Monoid.exponent Gal(L/ℚ)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(L/ℚ)) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
    rw [← Nat.card_eq_fintype_card,
      @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/ℚ) ℂ cg inferInstance _ _,
      IsGalois.card_aut_eq_finrank ℚ L, hfinL]
  have herase : (Finset.univ : Finset (Gal(L/ℚ) →* ℂˣ)).erase 1 = {χ₀, χ₁, χ₂} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro χ hχ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hχ₀_ne1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hχ₁_ne1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hχ₂_ne1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard_chars,
        Finset.card_insert_of_notMem (by simp [hχ₀₁_ne, hχ₀₂_ne]),
        Finset.card_insert_of_notMem (by simp [hχ₁₂_ne]), Finset.card_singleton]
  have hfin_fixed : ∀ {χ : Gal(L/ℚ) →* ℂˣ}, χ ≠ 1 → (∀ σ, χ σ = 1 ∨ χ σ = -1) →
      Module.finrank ℚ (IntermediateField.fixedField χ.ker) = 2 := by
    intro χ hχ_ne hpm
    have hcard_range : Nat.card χ.range = 2 := by
      have hsub : (χ.range : Set ℂˣ) = {1, -1} := by
        ext u
        simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨σ, rfl⟩; exact hpm σ
        · rintro (rfl | rfl)
          · exact ⟨1, map_one χ⟩
          · by_contra hno
            apply hχ_ne
            ext σ
            rcases hpm σ with h1 | hm1
            · exact congrArg Units.val h1
            · exact (hno ⟨σ, hm1⟩).elim
      change Nat.card (χ.range : Set ℂˣ) = 2
      rw [Nat.card_coe_set_eq, hsub, Set.ncard_pair hneg1_ne1.symm]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup χ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv, hcard_range,
      IsGalois.card_aut_eq_finrank ℚ L, hfinL] at hmul
    have hker : Nat.card χ.ker = 2 := by omega
    have htop := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField χ.ker) L
    rw [hfinL, IntermediateField.finrank_fixedField_eq_card, hker] at htop
    omega
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hpm_char : ∀ (v : Fin 2 → ZMod 2) (σ : Gal(L/ℚ)),
      charOfVec v σ = 1 ∨ charOfVec v σ = -1 := by
    intro v σ
    dsimp [charOfVec]
    rcases zmod2_eq_zero_or_one (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1) with
      h | h <;> rw [h]
    · exact Or.inl (by simp [hv0])
    · exact Or.inr (by simp [hv1])
  let E₀ := IntermediateField.fixedField χ₀.ker
  let E₁ := IntermediateField.fixedField χ₁.ker
  let E₂ := IntermediateField.fixedField χ₂.ker
  have hE₀_fin : Module.finrank ℚ E₀ = 2 := hfin_fixed hχ₀_ne1 (hpm_char ![1, 0])
  have hE₁_fin : Module.finrank ℚ E₁ = 2 := hfin_fixed hχ₁_ne1 (hpm_char ![0, 1])
  have hE₂_fin : Module.finrank ℚ E₂ = 2 := hfin_fixed hχ₂_ne1 (hpm_char ![1, 1])
  -- Identify `discr E₀ = discr F₀` and `discr E₁ = discr F`.
  have hdiscr_E₀ : discr E₀ = discr F₀ := by
    have hg₀_mem : g₀ ∈ E₀ := by
      intro ⟨σ, hσ⟩
      have h0 : signPattern root σ 0 = 0 := by
        have hker : (-1 : ℂˣ) ^ (signPattern root σ 0).val = 1 := by
          simpa [χ₀, charOfVec] using hσ
        rcases zmod2_eq_zero_or_one (signPattern root σ 0) with h | h
        · exact h
        · rw [h, hv1, pow_one] at hker; exact (hneg1_ne1 hker).elim
      exact (signPattern_eq_zero_iff σ 0).mp h0
    let y₀ : E₀ := ⟨g₀, hg₀_mem⟩
    have hy₀_sq : y₀ ^ 2 = algebraMap ℤ E₀ d₀ := by
      apply Subtype.ext
      change g₀ ^ 2 = algebraMap ℤ L d₀
      rw [hg₀_sq, IsScalarTower.algebraMap_apply ℤ ℚ L, eq_intCast (algebraMap ℤ ℚ) d₀]
    rw [discr_eq_fundamentalDiscriminant_of_sq hE₀_fin hsf₀ hd₀_ne1 hy₀_sq, ← hD₀]
  have hdiscr_E₁ : discr E₁ = discr F := by
    have hg₁_mem : g₁ ∈ E₁ := by
      intro ⟨σ, hσ⟩
      have h0 : signPattern root σ 1 = 0 := by
        have hker : (-1 : ℂˣ) ^ (signPattern root σ 1).val = 1 := by
          simpa [χ₁, charOfVec] using hσ
        rcases zmod2_eq_zero_or_one (signPattern root σ 1) with h | h
        · exact h
        · rw [h, hv1, pow_one] at hker; exact (hneg1_ne1 hker).elim
      exact (signPattern_eq_zero_iff σ 1).mp h0
    let y₁ : E₁ := ⟨g₁, hg₁_mem⟩
    have hy₁_sq : y₁ ^ 2 = algebraMap ℤ E₁ d := by
      apply Subtype.ext
      change g₁ ^ 2 = algebraMap ℤ L d
      rw [hg₁_sq, IsScalarTower.algebraMap_apply ℤ ℚ L, eq_intCast (algebraMap ℤ ℚ) d]
    rw [discr_eq_fundamentalDiscriminant_of_sq hE₁_fin hsf hd_ne1 hy₁_sq, ← hD]
  -- Step 5: Global factorization on `Re(s) > 0`, residue product, and zero inheritance.
  let L_F₀ : ℂ → ℂ :=
    (fundamentalDiscriminantCharCast ℂ (discr F₀) (isFundamentalDiscr_discr hF₀)).LFunction
  let L_F : ℂ → ℂ :=
    (fundamentalDiscriminantCharCast ℂ (discr F) (isFundamentalDiscr_discr hF)).LFunction
  let L_E₂ : ℂ → ℂ :=
    (fundamentalDiscriminantCharCast ℂ (discr E₂) (isFundamentalDiscr_discr hE₂_fin)).LFunction
  have hLF₀_eq : ∀ s : ℂ,
      (fundamentalDiscriminantCharCast ℂ (discr E₀)
        (isFundamentalDiscr_discr hE₀_fin)).LFunction s = L_F₀ s :=
    fun s ↦ fundamentalDiscriminantCharCast_LFunction_congr
      (isFundamentalDiscr_discr hE₀_fin) (isFundamentalDiscr_discr hF₀) hdiscr_E₀ s
  have hLF_eq : ∀ s : ℂ,
      (fundamentalDiscriminantCharCast ℂ (discr E₁)
        (isFundamentalDiscr_discr hE₁_fin)).LFunction s = L_F s :=
    fun s ↦ fundamentalDiscriminantCharCast_LFunction_congr
      (isFundamentalDiscr_discr hE₁_fin) (isFundamentalDiscr_discr hF) hdiscr_E₁ s
  have hfac_pos : ∀ {s : ℂ}, 0 < s.re →
      dedekindZetaMulSubOne L s = dedekindZetaMulSubOne ℚ s * L_F₀ s * L_F s * L_E₂ s := by
    intro s hs
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hLHS : AnalyticOnNhd ℂ (dedekindZetaMulSubOne L) {z : ℂ | 0 < z.re} :=
      (differentiableOn_dedekindZetaMulSubOne (K := L)).analyticOnNhd hopen
    have hRHS : AnalyticOnNhd ℂ
        (fun z ↦ dedekindZetaMulSubOne ℚ z * L_F₀ z * L_F z * L_E₂ z) {z : ℂ | 0 < z.re} := by
      have hd0 : Differentiable ℂ L_F₀ :=
        DirichletCharacter.differentiable_LFunction
          (fundamentalDiscriminantCharCast_discr_ne_one hF₀)
      have hd1 : Differentiable ℂ L_F :=
        DirichletCharacter.differentiable_LFunction
          (fundamentalDiscriminantCharCast_discr_ne_one hF)
      have hd2 : Differentiable ℂ L_E₂ :=
        DirichletCharacter.differentiable_LFunction
          (fundamentalDiscriminantCharCast_discr_ne_one hE₂_fin)
      exact ((((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).mul hd0.differentiableOn).mul
        hd1.differentiableOn).mul hd2.differentiableOn).analyticOnNhd hopen
    have hagree : dedekindZetaMulSubOne L =ᶠ[𝓝 (2 : ℂ)]
        fun z ↦ dedekindZetaMulSubOne ℚ z * L_F₀ z * L_F z * L_E₂ z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
      have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
      have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
      have hz_pos : 0 < z.re := by linarith
      rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaMulSubOne_eq_mul hz0 hz1,
        dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
        dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
        dedekindZeta_eq_dedekindZeta_mul_prod_continuedLFunctionOfWeight ℚ L hz, herase,
        Finset.prod_insert (by simp [hχ₀₁_ne, hχ₀₂_ne]),
        Finset.prod_insert (by simp [hχ₁₂_ne]), Finset.prod_singleton,
        continuedLFunction_primitiveArtinChar_eq_LFunction_fixedField hχ₀_ne1 hE₀_fin hz_pos,
        continuedLFunction_primitiveArtinChar_eq_LFunction_fixedField hχ₁_ne1 hE₁_fin hz_pos,
        continuedLFunction_primitiveArtinChar_eq_LFunction_fixedField hχ₂_ne1 hE₂_fin hz_pos,
        hLF₀_eq z, hLF_eq z]
      ring
    exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree hs
  have hres_eq : dedekindZeta_residue L =
      dedekindZeta_residue F₀ * dedekindZeta_residue F * dedekindZeta_residue E₂ := by
    have hrat_res : dedekindZeta_residue ℚ = 1 := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hlim1 : Tendsto (dedekindZetaMulSubOne ℚ) (𝓝[≠] (1 : ℂ))
          (𝓝 (dedekindZeta_residue ℚ : ℂ)) := by
        rw [← dedekindZetaMulSubOne_one (K := ℚ)]
        exact ((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).continuousOn.continuousAt
          (hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}))).tendsto.mono_left
            nhdsWithin_le_nhds
      have hlim2 : Tendsto (dedekindZetaMulSubOne ℚ) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
        refine riemannZeta_residue_one.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}))]
          with z hz1 hz_pos
        have hz0 : z ≠ 0 := by intro h; rw [h] at hz_pos; norm_num at hz_pos
        rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaCont_rat_eq_riemannZeta hz_pos hz1]
      exact_mod_cast tendsto_nhds_unique hlim1 hlim2
    have h1 := hfac_pos (s := 1) (by norm_num)
    rw [dedekindZetaMulSubOne_one, dedekindZetaMulSubOne_one, hrat_res,
      Complex.ofReal_one, one_mul] at h1
    have hLF₀_1 : L_F₀ 1 = (dedekindZeta_residue F₀ : ℂ) := by
      dsimp [L_F₀]
      rw [fundamentalDiscriminantCharCast_eq_ringHomComp (isFundamentalDiscr_discr hF₀)]
      exact (TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hF₀).symm
    have hLF_1 : L_F 1 = (dedekindZeta_residue F : ℂ) := by
      dsimp [L_F]
      rw [fundamentalDiscriminantCharCast_eq_ringHomComp (isFundamentalDiscr_discr hF)]
      exact (TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hF).symm
    have hLE₂_1 : L_E₂ 1 = (dedekindZeta_residue E₂ : ℂ) := by
      dsimp [L_E₂]
      rw [fundamentalDiscriminantCharCast_eq_ringHomComp (isFundamentalDiscr_discr hE₂_fin)]
      exact (TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hE₂_fin).symm
    rw [hLF₀_1, hLF_1, hLE₂_1] at h1
    exact_mod_cast h1
  have hzero_inh : ∀ β : ℝ, 0 < β → β < 1 → dedekindZetaCont F₀ (β : ℂ) = 0 →
      dedekindZetaCont L (β : ℂ) = 0 := by
    intro β hβ₀ hβ₁ hζ
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀.ne'
    have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
    have hL0 : L_F₀ (β : ℂ) = 0 :=
      LFunction_eq_zero_of_dedekindZetaCont_eq_zero hF₀ hβ₀ hβ₁ hζ
    have h1 := hfac_pos (s := (β : ℂ)) (by simpa using hβ₀)
    rw [dedekindZetaMulSubOne_eq_mul hβ0 hβ1, hL0, mul_zero, zero_mul, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hβ1)
  exact ⟨L, inferInstance, inferInstance, hfinL, hdiscrL_le, hzero_inh,
    E₂, inferInstance, inferInstance, hE₂_fin, natAbs_discr_le_of_algebra E₂ L, hres_eq⟩

/-! ### Part 4: Siegel's Ineffective Lower Bound for Quadratic Real Zeros -/

/-- **Siegel's ineffective lower bound for real zeros of quadratic Dedekind zeta functions**:
for every `η > 0`, there exists `C > 0` such that every quadratic number field `F` and every real
zero `β ∈ (0, 1)` of `dedekindZetaCont F` satisfies `C * |d_F|^(-η) ≤ 1 - β`. -/
theorem siegel_quadratic_zero_lower_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type) [Field F] [NumberField F],
        Module.finrank ℚ F = 2 →
        ∀ {β : ℝ}, 0 < β → β < 1 →
        dedekindZetaCont F (β : ℂ) = 0 →
        C * ((discr F).natAbs : ℝ) ^ (-η) ≤ 1 - β := by
  set η' : ℝ := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have hη'_le1 : η' ≤ 1 := min_le_right η 1
  have hη'_le : η' ≤ η := min_le_left η 1
  set δ₀ : ℝ := η' / 60
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hδ₀_lt : δ₀ < 1 / 4 := by dsimp [δ₀]; linarith
  by_cases hex : ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀),
      Module.finrank ℚ F₀ = 2 ∧
      ∃ β₀ : ℝ, 1 - δ₀ < β₀ ∧ β₀ < 1 ∧ dedekindZetaCont F₀ (β₀ : ℂ) = 0
  · -- Case 2: Fix an exceptional quadratic pair `(F₀, β₀)` with `β₀ > 1 - η' / 60`.
    obtain ⟨F₀, _, _, hF₀, β₀, hβ₀_lo, hβ₀_hi, hζ₀⟩ := hex
    have hβ₀_ge : 3 / 4 ≤ β₀ := by linarith
    have hβ₀_pos : 0 < β₀ := by linarith
    have h1β₀_pos : 0 < 1 - β₀ := by linarith
    have h1β₀_lt : 1 - β₀ < η' / 60 := by dsimp [δ₀] at hβ₀_lo; linarith
    obtain ⟨C₂, hC₂_ge1, hSL⟩ := siegel_lang_residue_lower_bound
    obtain ⟨C_res, hCres_ge1, hres_ub⟩ := exists_dedekindZeta_residue_le
    obtain ⟨c₀, hc₀_pos, _, hstark⟩ := exists_atMostOne_real_zero_dedekindZeta
    set D₀ : ℝ := ((discr F₀).natAbs : ℝ)
    have hD₀_ge1 : 1 ≤ D₀ := by
      dsimp [D₀]; exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F₀)
    -- Step A: Lower bound for any `F` with `discr F = discr F₀`.
    set r₀ : ℝ := c₀ / (2 + Real.log D₀ + 1)
    have hr₀_pos : 0 < r₀ := by
      dsimp [r₀]; have := Real.log_nonneg hD₀_ge1; positivity
    have hsame : ∃ c_same : ℝ, 0 < c_same ∧
        ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 2 →
          discr F = discr F₀ → ∀ {β : ℝ}, 0 < β → β < 1 →
          dedekindZetaCont F (β : ℂ) = 0 → c_same ≤ 1 - β := by
      have huniq := (hstark F₀).1
      rw [hF₀] at huniq
      have hsame_zeta : ∀ (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2),
          discr F = discr F₀ → ∀ {β : ℝ}, 0 < β → β < 1 →
          dedekindZetaCont F (β : ℂ) = 0 → dedekindZetaCont F₀ (β : ℂ) = 0 := by
        intro F _ _ hF hDeq β hβ₀' hβ₁' hζF
        have hL := LFunction_eq_zero_of_dedekindZetaCont_eq_zero hF hβ₀' hβ₁' hζF
        have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀'.ne'
        have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁'.ne
        have heq := dedekindZetaMulSubOne_eq_mul_LFunction_of_finrank_eq_two hF₀
          (s := (β : ℂ)) (by simpa using hβ₀')
        have hL0 : (fundamentalDiscriminantCharCast ℂ (discr F₀)
            (isFundamentalDiscr_discr hF₀)).LFunction (β : ℂ) = 0 := by
          rw [← fundamentalDiscriminantCharCast_LFunction_congr
            (isFundamentalDiscr_discr hF) (isFundamentalDiscr_discr hF₀) hDeq (β : ℂ)]
          exact hL
        rw [dedekindZetaMulSubOne_eq_mul hβ0 hβ1, hL0, mul_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hβ1)
      by_cases h1 : ∃ β₁ : ℝ, 1 - r₀ ≤ β₁ ∧ β₁ < 1 ∧ dedekindZetaCont F₀ (β₁ : ℂ) = 0
      · obtain ⟨β₁, h1lo, h1hi, hζ1⟩ := h1
        refine ⟨min r₀ (1 - β₁), lt_min hr₀_pos (by linarith), fun F _ _ hF hDeq β hβ0 hβ1 hζF ↦ ?_⟩
        have hζF₀ := hsame_zeta F hF hDeq hβ0 hβ1 hζF
        by_cases hge : 1 - r₀ ≤ β
        · have heqβ : β = β₁ := huniq β β₁ (by simpa [r₀, D₀] using hge) hβ1
            (by simpa [r₀, D₀] using h1lo) h1hi hζF₀ hζ1
          rw [heqβ]
          exact min_le_right _ _
        · push Not at hge
          exact (min_le_left _ _).trans (by linarith)
      · push Not at h1
        refine ⟨r₀, hr₀_pos, fun F _ _ hF hDeq β hβ0 hβ1 hζF ↦ ?_⟩
        have hζF₀ := hsame_zeta F hF hDeq hβ0 hβ1 hζF
        by_contra hlt
        push Not at hlt
        exact h1 β (by linarith) hβ1 hζF₀
    obtain ⟨c_same, hc_same_pos, hc_same⟩ := hsame
    -- Step B: Constants for the `discr F ≠ discr F₀` case.
    set A₀ : ℝ := C₂ ^ 4 * (256 * D₀ ^ 2) ^ 2
    have hA₀_ge1 : 1 ≤ A₀ := by
      dsimp [A₀]
      have h1 : (1 : ℝ) ≤ C₂ ^ 4 := one_le_pow₀ hC₂_ge1
      have h2 : (1 : ℝ) ≤ (256 * D₀ ^ 2) ^ 2 := by nlinarith [one_le_pow₀ hD₀_ge1 (n := 2)]
      nlinarith
    set c_L : ℝ := ((1 - β₀) / (2 * Real.exp 1)) * A₀ ^ (-6 * (1 - β₀))
    have hc_L_pos : 0 < c_L := by dsimp [c_L]; positivity
    set C_K2 : ℝ := 2 * (256 * D₀ ^ 2) ^ (η' / 20) * (2 * C_res / (η' / 10)) ^ 2
    have hC_K2_pos : 0 < C_K2 := by dsimp [C_K2]; positivity
    set c_res : ℝ := c_L / (dedekindZeta_residue F₀ * C_K2)
    have hc_res_pos : 0 < c_res := by
      dsimp [c_res]; exact div_pos hc_L_pos (mul_pos (dedekindZeta_residue_pos F₀) hC_K2_pos)
    set C_der : ℝ := 32 * (1 + 4 / η') ^ 2
    have hC_der_pos : 0 < C_der := by dsimp [C_der]; positivity
    set c_far : ℝ := 1 / (4 * (1 + 1 / η'))
    have hc_far_pos : 0 < c_far := by dsimp [c_far]; positivity
    set C : ℝ := min (min c_same c_far) (c_res / C_der)
    have hC_pos : 0 < C := lt_min (lt_min hc_same_pos hc_far_pos) (div_pos hc_res_pos hC_der_pos)
    refine ⟨C, hC_pos, ?_⟩
    intro F _ _ hF β hβ₀' hβ₁' hζF
    set D : ℝ := ((discr F).natAbs : ℝ)
    have hD_ge1 : 1 ≤ D := by dsimp [D]; exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F)
    have hD_pos : 0 < D := by linarith
    have hrpow_mono : D ^ (-η) ≤ D ^ (-η') :=
      Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
    have hD_neg_le1 : D ^ (-η') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD_ge1 (by linarith)
    suffices hgoal : C * D ^ (-η') ≤ 1 - β by
      exact (mul_le_mul_of_nonneg_left hrpow_mono hC_pos.le).trans hgoal
    by_cases hDeq : discr F = discr F₀
    · calc C * D ^ (-η') ≤ c_same * 1 :=
            mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) hD_neg_le1 (by positivity)
              hc_same_pos.le
        _ = c_same := mul_one _
        _ ≤ 1 - β := hc_same F hF hDeq hβ₀' hβ₁' hζF
    · -- `discr F ≠ discr F₀`: check whether `β` is close to `1`.
      by_cases hfar : β < 1 - 1 / (4 * (1 + Real.log D))
      · have hlogD : 1 + Real.log D ≤ (1 + 1 / η') * D ^ η' :=
          one_add_log_le_mul_rpow hη'_pos hD_ge1
        have hinv : c_far * D ^ (-η') ≤ 1 / (4 * (1 + Real.log D)) := by
          dsimp [c_far]
          have h4log_pos : 0 < 4 * (1 + Real.log D) := by linarith [Real.log_nonneg hD_ge1]
          have hden_pos : 0 < 4 * (1 + 1 / η') * D ^ η' := by positivity
          rw [Real.rpow_neg hD_pos.le, ← one_div (D ^ η'), one_div_mul_one_div,
            div_le_div_iff₀ hden_pos h4log_pos]
          nlinarith
        calc C * D ^ (-η') ≤ c_far * D ^ (-η') :=
              mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
                (by positivity)
          _ ≤ 1 / (4 * (1 + Real.log D)) := hinv
          _ ≤ 1 - β := by linarith
      · push Not at hfar
        obtain ⟨L, _, _, hfinL, hdiscrL_le, hzero_inh, K₂, _, _, hfinK₂, hdiscrK₂_le, hres_fac⟩ :=
          exists_biquadratic_field_of_discr_ne F₀ F hF₀ hF (Ne.symm hDeq)
        have hζL : (dedekindZetaCont L (β₀ : ℂ)).re ≤ 0 := by
          rw [hzero_inh β₀ hβ₀_pos hβ₀_hi hζ₀, Complex.zero_re]
        have hSL_L := hSL L hβ₀_ge hβ₀_hi hζL
        rw [hfinL] at hSL_L
        have hDL_le : ((discr L).natAbs : ℝ) ≤ 256 * D₀ ^ 2 * D ^ 2 := by
          dsimp [D₀, D]; exact_mod_cast hdiscrL_le
        have hDL_pos : (0 : ℝ) < ((discr L).natAbs : ℝ) := by
          exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero L)
        have hbase_le : C₂ ^ 4 * ((discr L).natAbs : ℝ) ^ 2 ≤ A₀ * D ^ 4 := by
          dsimp [A₀]
          have hsq : ((discr L).natAbs : ℝ) ^ 2 ≤ (256 * D₀ ^ 2 * D ^ 2) ^ 2 :=
            pow_le_pow_left₀ hDL_pos.le hDL_le 2
          calc C₂ ^ 4 * ((discr L).natAbs : ℝ) ^ 2
              ≤ C₂ ^ 4 * (256 * D₀ ^ 2 * D ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = C₂ ^ 4 * (256 * D₀ ^ 2) ^ 2 * D ^ 4 := by ring
        have hresL_lb : c_L * D ^ (-2 / 5 * η') ≤ dedekindZeta_residue L := by
          have hrpow1 : (A₀ * D ^ 4) ^ (-6 * (1 - β₀)) ≤
              (C₂ ^ 4 * ((discr L).natAbs : ℝ) ^ 2) ^ (-6 * (1 - β₀)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
          have hrpow2 : (A₀ * D ^ 4) ^ (-6 * (1 - β₀)) =
              A₀ ^ (-6 * (1 - β₀)) * D ^ (-24 * (1 - β₀)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast D 4, ← Real.rpow_mul hD_pos.le]
            congr 2; ring
          have hrpow3 : D ^ (-2 / 5 * η') ≤ D ^ (-24 * (1 - β₀)) :=
            Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
          calc c_L * D ^ (-2 / 5 * η')
              = ((1 - β₀) / (2 * Real.exp 1)) * (A₀ ^ (-6 * (1 - β₀)) * D ^ (-2 / 5 * η')) := by
                dsimp [c_L]; ring
            _ ≤ ((1 - β₀) / (2 * Real.exp 1)) *
                  (A₀ ^ (-6 * (1 - β₀)) * D ^ (-24 * (1 - β₀))) := by
                gcongr
            _ = ((1 - β₀) / (2 * Real.exp 1)) * (A₀ * D ^ 4) ^ (-6 * (1 - β₀)) := by
                rw [hrpow2]
            _ ≤ ((1 - β₀) / (2 * Real.exp 1)) *
                  (C₂ ^ 4 * ((discr L).natAbs : ℝ) ^ 2) ^ (-6 * (1 - β₀)) :=
                mul_le_mul_of_nonneg_left hrpow1 (by positivity)
            _ ≤ dedekindZeta_residue L := hSL_L
        -- Upper bound `dedekindZeta_residue K₂`.
        have hresK₂_ub : dedekindZeta_residue K₂ ≤ C_K2 * D ^ (η' / 10) := by
          have h1 := hres_ub K₂ (α := η' / 10) (by positivity) (by linarith)
          rw [hfinK₂] at h1
          have hDK₂_pos : (0 : ℝ) < ((discr K₂).natAbs : ℝ) := by
            exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K₂)
          have hDK₂_le : ((discr K₂).natAbs : ℝ) ≤ 256 * D₀ ^ 2 * D ^ 2 :=
            (show ((discr K₂).natAbs : ℝ) ≤ ((discr L).natAbs : ℝ) by
              exact_mod_cast hdiscrK₂_le).trans hDL_le
          have hpow_le : ((discr K₂).natAbs : ℝ) ^ (η' / 10 / 2) ≤
              (256 * D₀ ^ 2) ^ (η' / 20) * D ^ (η' / 10) := by
            calc ((discr K₂).natAbs : ℝ) ^ (η' / 10 / 2)
                = ((discr K₂).natAbs : ℝ) ^ (η' / 20) := by congr 1; ring
              _ ≤ (256 * D₀ ^ 2 * D ^ 2) ^ (η' / 20) :=
                  Real.rpow_le_rpow hDK₂_pos.le hDK₂_le (by positivity)
              _ = (256 * D₀ ^ 2) ^ (η' / 20) * (D ^ 2) ^ (η' / 20) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ = (256 * D₀ ^ 2) ^ (η' / 20) * D ^ (η' / 10) := by
                  rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le]
                  congr 2; ring
          calc dedekindZeta_residue K₂
              ≤ 2 * ((discr K₂).natAbs : ℝ) ^ (η' / 10 / 2) *
                  (2 * C_res / (η' / 10)) ^ 2 := h1
            _ ≤ 2 * ((256 * D₀ ^ 2) ^ (η' / 20) * D ^ (η' / 10)) *
                  (2 * C_res / (η' / 10)) ^ 2 := by gcongr
            _ = C_K2 * D ^ (η' / 10) := by dsimp [C_K2]; ring
        -- Combine to lower bound `dedekindZeta_residue F`.
        have hresF_lb : c_res * D ^ (-η' / 2) ≤ dedekindZeta_residue F := by
          have hden_pos : 0 < dedekindZeta_residue F₀ * C_K2 * D ^ (η' / 10) :=
            mul_pos (mul_pos (dedekindZeta_residue_pos F₀) hC_K2_pos) (by positivity)
          have hprod_le : dedekindZeta_residue L ≤
              dedekindZeta_residue F * (dedekindZeta_residue F₀ * C_K2 * D ^ (η' / 10)) := by
            rw [hres_fac]
            have h1 := mul_le_mul_of_nonneg_left hresK₂_ub
              (mul_pos (dedekindZeta_residue_pos F₀) (dedekindZeta_residue_pos F)).le
            linarith
          have h1 : c_L * D ^ (-2 / 5 * η') / (dedekindZeta_residue F₀ * C_K2 * D ^ (η' / 10)) ≤
              dedekindZeta_residue F :=
            (div_le_iff₀ hden_pos).mpr (hresL_lb.trans hprod_le)
          have heq : c_L * D ^ (-2 / 5 * η') / (dedekindZeta_residue F₀ * C_K2 * D ^ (η' / 10)) =
              c_res * D ^ (-η' / 2) := by
            dsimp [c_res]
            have hmuldiv :
                c_L * D ^ (-2 / 5 * η') / (dedekindZeta_residue F₀ * C_K2 * D ^ (η' / 10)) =
                  (c_L / (dedekindZeta_residue F₀ * C_K2)) *
                    (D ^ (-2 / 5 * η') / D ^ (η' / 10)) := by
              rw [mul_div_mul_comm]
            rw [hmuldiv, ← Real.rpow_sub hD_pos]
            congr 2; ring
          rwa [heq] at h1
        -- MVT upper bound on `dedekindZeta_residue F` from the zero `β`.
        have hresF_ub : dedekindZeta_residue F ≤ C_der * D ^ (η' / 2) * (1 - β) := by
          have hmvt := dedekindZeta_residue_le_of_zero_of_finrank_eq_two hF hfar hβ₁' hζF
          have hlogD : 1 + Real.log D ≤ (1 + 4 / η') * D ^ (η' / 4) := by
            simpa [one_div_div] using
              one_add_log_le_mul_rpow (a := η' / 4) (by positivity) hD_ge1
          have hsq : (1 + Real.log D) ^ 2 ≤ (1 + 4 / η') ^ 2 * D ^ (η' / 2) := by
            calc (1 + Real.log D) ^ 2 ≤ ((1 + 4 / η') * D ^ (η' / 4)) ^ 2 :=
                  pow_le_pow_left₀ (by linarith [Real.log_nonneg hD_ge1]) hlogD 2
              _ = (1 + 4 / η') ^ 2 * (D ^ (η' / 4)) ^ 2 := by ring
              _ = (1 + 4 / η') ^ 2 * D ^ (η' / 2) := by
                  rw [← Real.rpow_natCast (D ^ (η' / 4)) 2, ← Real.rpow_mul hD_pos.le]
                  congr 2; ring
          calc dedekindZeta_residue F
              ≤ 32 * (1 + Real.log D) ^ 2 * (1 - β) := hmvt
            _ ≤ 32 * ((1 + 4 / η') ^ 2 * D ^ (η' / 2)) * (1 - β) := by
                have h1β : 0 ≤ 1 - β := by linarith
                gcongr
            _ = C_der * D ^ (η' / 2) * (1 - β) := by dsimp [C_der]; ring
        have hfinal : (c_res / C_der) * D ^ (-η') ≤ 1 - β := by
          have h1 : c_res * D ^ (-η' / 2) / (C_der * D ^ (η' / 2)) ≤ 1 - β :=
            (div_le_iff₀ (by positivity)).mpr (by
              have := hresF_lb.trans hresF_ub
              linarith)
          have heq : c_res * D ^ (-η' / 2) / (C_der * D ^ (η' / 2)) =
              (c_res / C_der) * D ^ (-η') := by
            rw [mul_div_mul_comm, ← Real.rpow_sub hD_pos]
            congr 2; ring
          rwa [heq] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hfinal
  · -- Case 1: No quadratic field has a real zero in `(1 - δ₀, 1)`.
    push Not at hex
    refine ⟨δ₀, hδ₀_pos, fun F _ _ hF β hβ₀ hβ₁ hζF ↦ ?_⟩
    have hD_ge1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F)
    have hle1 : ((discr F).natAbs : ℝ) ^ (-η) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hD_ge1 (by linarith)
    have hβ_le : β ≤ 1 - δ₀ := by
      by_contra hgt
      push Not at hgt
      exact hex F _ _ hF β hgt hβ₁ hζF
    calc δ₀ * ((discr F).natAbs : ℝ) ^ (-η) ≤ δ₀ * 1 :=
          mul_le_mul_of_nonneg_left hle1 hδ₀_pos.le
      _ = δ₀ := mul_one _
      _ ≤ 1 - β := by linarith

end NumberField.BrauerSiegel

end
