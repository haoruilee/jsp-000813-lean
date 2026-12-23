module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tensor-Power Root-Modulus Amplification and Logarithmic-Derivative Bounds

This module develops the complete tensor-power and logarithmic-derivative root-modulus
amplification theory over `ℂ` (A. Weil, *Sur les courbes algébriques et les variétés qui s'en
déduisent*, Actualités Sci. Ind. 1041, Hermann, 1948, E. Bombieri, *Astérisque* 18, 1974,
234–249, W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Springer LNM 536,
1976, Chapter II, Lemma 2A and Theorem 2B, and H. Iwaniec and E. Kowalski, *Analytic Number
Theory*, AMS Colloq. Publ. 53, 2004, Lemma 11.14 and §11.7) under standard Lean axioms:

1. **Weighted, multiset, and tuple power sums** (`weightedPowerSum`, `reciprocalRootPowerSum`,
   `tuplePowerSum`): linearity, zero-support invariance, multiplicity grouping, and triangle
   inequality bounds.
2. **Formal rationality and analytic Cauchy-product amplification** (`eval_mul_tsum_eq_eval`,
   `norm_le_of_weightedPowerSum_bound`, `norm_mem_le_of_powerSum_bound`,
   `norm_sum_le_card_mul_of_powerSum_bound`): clearing denominators of $\sum_{n \ge 1} s_n X^n$ in
   `PowerSeries ℂ` and evaluating convergent Cauchy products at $\alpha^{-1}$ eliminates arbitrary
   constants $C \ge 0$ from $|s_n| \le C B^n$.
3. **Reciprocal-root factorization and Vieta binomial bounds** (`reciprocalRootPoly`,
   `reciprocalRoots`, `eq_reciprocalRootPoly_reciprocalRoots`,
   `reciprocalRoots_reciprocalRootPoly`, `norm_coeff_reciprocalRootPoly_le_choose_mul_pow`).
4. **Logarithmic derivatives, Newton–Girard identities, and amplification bridges**
   (`newton_girard_antidiagonal`, `newton_girard_range`,
   `norm_coeff_one_le_of_logDeriv_trace_bound`,
   `norm_mem_reciprocalRoots_le_of_coprime_rational_logDeriv_bound`).
5. **Concrete Weil-polynomial producers and sharpness counterexamples** (`hasseWeilPoly`,
   `abs_le_two_mul_sqrt_of_hasseWeilPoly`, `exists_extremal_poly_coeff_one_eq`,
   `exists_logDeriv_first_trace_bound_gt_sharp`, `exists_finite_prefix_powerSum_bound_gt`,
   `exists_weightedPowerSum_zero_of_zero_weight`).
-/

@[expose] public section

namespace MultiplicativeShiftSum

/-! ### 1. Weighted, multiset, and finite-tuple reciprocal-root power sums -/

/-- Weighted power sum over `S : Finset ℂ` with complex weights `c : ℂ → ℂ`, normalized to `0` at
`n = 0` so `PowerSeries.mk (weightedPowerSum S c)` has zero constant term. -/
def weightedPowerSum (S : Finset ℂ) (c : ℂ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ α ∈ S, c α * α ^ n

/-- Definitional unfolding of `weightedPowerSum`. -/
theorem weightedPowerSum_def (S : Finset ℂ) (c : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum S c n = if n = 0 then 0 else ∑ α ∈ S, c α * α ^ n := rfl

/-- At `n = 0`, `weightedPowerSum S c 0` vanishes by normalization. -/
@[simp] theorem weightedPowerSum_zero (S : Finset ℂ) (c : ℂ → ℂ) :
    weightedPowerSum S c 0 = 0 := rfl

/-- For `n ≠ 0`, `weightedPowerSum S c n` unfolds to `∑ α ∈ S, c α * α ^ n`. -/
theorem weightedPowerSum_of_ne_zero (S : Finset ℂ) (c : ℂ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    weightedPowerSum S c n = ∑ α ∈ S, c α * α ^ n := by simp [weightedPowerSum_def, hn]

/-- At `n + 1`, `weightedPowerSum S c (n + 1)` equals `∑ α ∈ S, c α * α ^ (n + 1)`. -/
theorem weightedPowerSum_succ (S : Finset ℂ) (c : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum S c (n + 1) = ∑ α ∈ S, c α * α ^ (n + 1) := by simp [weightedPowerSum_def]

/-- Over the empty node set, `weightedPowerSum ∅ c n` vanishes for all `n`. -/
@[simp] theorem weightedPowerSum_empty (c : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum ∅ c n = 0 := by simp [weightedPowerSum_def]

/-- Over a singleton `{α}`, `weightedPowerSum {α} c n` equals `c α * α ^ n` for `n ≠ 0`. -/
theorem weightedPowerSum_singleton (α : ℂ) (c : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum {α} c n = if n = 0 then 0 else c α * α ^ n := by simp [weightedPowerSum_def]

/-- Weight additivity of `weightedPowerSum` at a fixed node set `S`. -/
theorem weightedPowerSum_add (S : Finset ℂ) (c₁ c₂ : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum S (fun α ↦ c₁ α + c₂ α) n =
      weightedPowerSum S c₁ n + weightedPowerSum S c₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [weightedPowerSum_of_ne_zero _ _ hn, add_mul, Finset.sum_add_distrib]

/-- Weight subtraction linearity of `weightedPowerSum` at a fixed node set `S`. -/
theorem weightedPowerSum_sub (S : Finset ℂ) (c₁ c₂ : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum S (fun α ↦ c₁ α - c₂ α) n =
      weightedPowerSum S c₁ n - weightedPowerSum S c₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [weightedPowerSum_of_ne_zero _ _ hn, sub_mul, Finset.sum_sub_distrib]

/-- Removing `0` from `S` leaves `weightedPowerSum S c n` unchanged for all `n`. -/
theorem weightedPowerSum_erase_zero (S : Finset ℂ) (c : ℂ → ℂ) (n : ℕ) :
    weightedPowerSum (S.erase 0) c n = weightedPowerSum S c n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · simp only [weightedPowerSum_of_ne_zero _ _ hn]
    by_cases h0 : (0 : ℂ) ∈ S
    · rw [← Finset.add_sum_erase S (fun α ↦ c α * α ^ n) h0, zero_pow hn, mul_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem h0]

/-- Triangle-inequality bound on `‖weightedPowerSum S c n‖` when `‖α‖ ≤ B` on `S`. -/
theorem norm_weightedPowerSum_le {S : Finset ℂ} {c : ℂ → ℂ} {B : ℝ}
    (hS : ∀ α ∈ S, ‖α‖ ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    ‖weightedPowerSum S c n‖ ≤ (∑ α ∈ S, ‖c α‖) * B ^ n := by
  rw [weightedPowerSum_of_ne_zero S c (Nat.one_le_iff_ne_zero.mp hn), Finset.sum_mul]
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg α) (hS α hα) n) (norm_nonneg _)

/-- Unweighted `n`-th power sum $\sum_{\alpha \in R} \alpha^n$ of a multiset `R : Multiset ℂ` of
complex reciprocal roots, normalized to `0` at `n = 0`. -/
def reciprocalRootPowerSum (R : Multiset ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (R.map fun α ↦ α ^ n).sum

/-- Definitional unfolding of `reciprocalRootPowerSum`. -/
theorem reciprocalRootPowerSum_def (R : Multiset ℂ) (n : ℕ) :
    reciprocalRootPowerSum R n = if n = 0 then 0 else (R.map fun α ↦ α ^ n).sum := rfl

/-- At `n = 0`, `reciprocalRootPowerSum R 0 = 0`. -/
@[simp] theorem reciprocalRootPowerSum_zero (R : Multiset ℂ) :
    reciprocalRootPowerSum R 0 = 0 := rfl

/-- For `n ≠ 0`, `reciprocalRootPowerSum R n` equals `(R.map fun α ↦ α ^ n).sum`. -/
theorem reciprocalRootPowerSum_of_ne_zero (R : Multiset ℂ) {n : ℕ} (hn : n ≠ 0) :
    reciprocalRootPowerSum R n = (R.map fun α ↦ α ^ n).sum := by
  simp [reciprocalRootPowerSum_def, hn]

/-- At `n + 1`, `reciprocalRootPowerSum R (n + 1)` equals `(R.map fun α ↦ α ^ (n + 1)).sum`. -/
theorem reciprocalRootPowerSum_succ (R : Multiset ℂ) (n : ℕ) :
    reciprocalRootPowerSum R (n + 1) = (R.map fun α ↦ α ^ (n + 1)).sum := by
  simp [reciprocalRootPowerSum_def]

/-- On the empty multiset `0`, `reciprocalRootPowerSum 0 n` vanishes for every `n`. -/
@[simp] theorem reciprocalRootPowerSum_empty (n : ℕ) :
    reciprocalRootPowerSum 0 n = 0 := by simp [reciprocalRootPowerSum_def]

/-- At `n = 1`, `reciprocalRootPowerSum R 1` equals the multiset sum `R.sum`. -/
@[simp] theorem reciprocalRootPowerSum_one (R : Multiset ℂ) :
    reciprocalRootPowerSum R 1 = R.sum := by simp [reciprocalRootPowerSum_def]

/-- On `{α}`, `reciprocalRootPowerSum {α} n` equals `α ^ n` for `n ≠ 0`. -/
theorem reciprocalRootPowerSum_singleton (α : ℂ) (n : ℕ) :
    reciprocalRootPowerSum {α} n = if n = 0 then 0 else α ^ n := by
  simp [reciprocalRootPowerSum_def]

/-- Cons-additivity of `reciprocalRootPowerSum`. -/
theorem reciprocalRootPowerSum_cons (α : ℂ) (R : Multiset ℂ) (n : ℕ) :
    reciprocalRootPowerSum (α ::ₘ R) n =
      reciprocalRootPowerSum {α} n + reciprocalRootPowerSum R n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [reciprocalRootPowerSum_of_ne_zero _ hn]

/-- Multiset-sum additivity of `reciprocalRootPowerSum`. -/
theorem reciprocalRootPowerSum_add (R₁ R₂ : Multiset ℂ) (n : ℕ) :
    reciprocalRootPowerSum (R₁ + R₂) n =
      reciprocalRootPowerSum R₁ n + reciprocalRootPowerSum R₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [reciprocalRootPowerSum_of_ne_zero _ hn]

/-- Multiplicity scaling of `reciprocalRootPowerSum` on `Multiset.replicate k α`. -/
theorem reciprocalRootPowerSum_replicate (k : ℕ) (α : ℂ) (n : ℕ) :
    reciprocalRootPowerSum (Multiset.replicate k α) n =
      if n = 0 then 0 else (k : ℂ) * α ^ n := by simp [reciprocalRootPowerSum_def]

/-- Grouping `R` by `R.toFinset` expresses `reciprocalRootPowerSum R` as `weightedPowerSum` with
multiplicity weights `Multiset.count α R`. -/
theorem reciprocalRootPowerSum_eq_weightedPowerSum (R : Multiset ℂ) (n : ℕ) :
    reciprocalRootPowerSum R n =
      weightedPowerSum R.toFinset (fun α ↦ (Multiset.count α R : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · rw [reciprocalRootPowerSum_of_ne_zero R hn, weightedPowerSum_of_ne_zero _ _ hn,
      Finset.sum_multiset_map_count]
    simp

/-- Converse triangle inequality: if every `α ∈ R` satisfies `‖α‖ ≤ B`, then
`‖reciprocalRootPowerSum R n‖ ≤ R.card * B ^ n` for all `1 ≤ n`. -/
theorem norm_reciprocalRootPowerSum_le_of_norm_le {R : Multiset ℂ} {B : ℝ}
    (hR : ∀ α ∈ R, ‖α‖ ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    ‖reciprocalRootPowerSum R n‖ ≤ (R.card : ℝ) * B ^ n := by
  rw [reciprocalRootPowerSum_of_ne_zero R (Nat.one_le_iff_ne_zero.mp hn)]
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons α R ih =>
    have hα : ‖α‖ ≤ B := hR α (Multiset.mem_cons_self α R)
    have hR' : ∀ β ∈ R, ‖β‖ ≤ B := fun β hβ ↦ hR β (Multiset.mem_cons_of_mem hβ)
    have hpow : ‖α ^ n‖ ≤ B ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg α) hα n
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_comm (R.card : ℝ) 1, one_add_mul]
    exact (norm_add_le _ _).trans (add_le_add hpow (ih hR'))

/-- Indexed-tuple `n`-th power sum $\sum_{i \in \mathrm{Fin}\,m} \alpha(i)^n$ (zero at `n = 0`). -/
def tuplePowerSum {m : ℕ} (α : Fin m → ℂ) (n : ℕ) : ℂ :=
  reciprocalRootPowerSum (Finset.univ.val.map α) n

/-- Definitional unfolding of `tuplePowerSum`. -/
theorem tuplePowerSum_def {m : ℕ} (α : Fin m → ℂ) (n : ℕ) :
    tuplePowerSum α n = reciprocalRootPowerSum (Finset.univ.val.map α) n := rfl

/-- At `n = 0`, `tuplePowerSum α 0 = 0`. -/
@[simp] theorem tuplePowerSum_zero {m : ℕ} (α : Fin m → ℂ) : tuplePowerSum α 0 = 0 := rfl

/-- For `n ≠ 0`, `tuplePowerSum α n` equals `∑ i : Fin m, α i ^ n`. -/
theorem tuplePowerSum_of_ne_zero {m : ℕ} (α : Fin m → ℂ) {n : ℕ} (hn : n ≠ 0) :
    tuplePowerSum α n = ∑ i : Fin m, α i ^ n := by
  rw [tuplePowerSum_def, reciprocalRootPowerSum_of_ne_zero _ hn, Multiset.map_map]
  rfl

/-- At `n = 1`, `tuplePowerSum α 1` equals `∑ i : Fin m, α i`. -/
@[simp] theorem tuplePowerSum_one {m : ℕ} (α : Fin m → ℂ) :
    tuplePowerSum α 1 = ∑ i : Fin m, α i := by simp [tuplePowerSum_of_ne_zero α one_ne_zero]

/-- Pointwise modulus bounds imply `‖tuplePowerSum α n‖ ≤ m * B ^ n` for all `1 ≤ n`. -/
theorem norm_tuplePowerSum_le_of_norm_le {m : ℕ} {α : Fin m → ℂ} {B : ℝ}
    (hα : ∀ i : Fin m, ‖α i‖ ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    ‖tuplePowerSum α n‖ ≤ (m : ℝ) * B ^ n := by
  have hmem : ∀ z ∈ Finset.univ.val.map α, ‖z‖ ≤ B := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact hα i
  simpa [tuplePowerSum_def] using norm_reciprocalRootPowerSum_le_of_norm_le hmem hn

/-! ### 2. Formal rationality, Cauchy-product evaluation, and root-modulus amplification -/

private def singlePowerSeq (α : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else α ^ n

private lemma one_sub_mul_singlePowerSeq (α : ℂ) :
    (((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)) *
        PowerSeries.mk (singlePowerSeq α) =
      ((Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, sub_mul, one_mul, mul_assoc, map_sub,
    PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp [singlePowerSeq]
  · simp [singlePowerSeq, PowerSeries.coeff_succ_X_mul]
  · simp [singlePowerSeq, PowerSeries.coeff_succ_X_mul, pow_succ']

private noncomputable def weightedDenom (S : Finset ℂ) : Polynomial ℂ :=
  ∏ α ∈ S, (1 - Polynomial.C α * Polynomial.X)

private noncomputable def weightedNumer (S : Finset ℂ) (c : ℂ → ℂ) : Polynomial ℂ :=
  ∑ α ∈ S, Polynomial.C (c α) * (Polynomial.C α * Polynomial.X) *
    ∏ β ∈ S.erase α, (1 - Polynomial.C β * Polynomial.X)

private lemma coe_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    ((∑ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) = ∑ i ∈ s, (f i : PowerSeries ℂ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) f s

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

private lemma mk_weightedPowerSum_eq_sum (S : Finset ℂ) (c : ℂ → ℂ) :
    PowerSeries.mk (weightedPowerSum S c) =
      ∑ α ∈ S, PowerSeries.C (c α) * PowerSeries.mk (singlePowerSeq α) := by
  ext n
  rw [PowerSeries.coeff_mk, map_sum]
  rcases n with _ | n
  · simp [weightedPowerSum, singlePowerSeq]
  · simp [weightedPowerSum, singlePowerSeq]

private lemma weightedDenom_mul_mk_eq (S : Finset ℂ) (c : ℂ → ℂ) :
    ((weightedDenom S : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (weightedPowerSum S c) =
      ((weightedNumer S c : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [mk_weightedPowerSum_eq_sum, Finset.mul_sum, weightedNumer, coe_sum_poly]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  let Q : Polynomial ℂ := ∏ β ∈ S.erase α, (1 - Polynomial.C β * Polynomial.X)
  let L : Polynomial ℂ := 1 - Polynomial.C α * Polynomial.X
  let M : Polynomial ℂ := Polynomial.C α * Polynomial.X
  have hfac : weightedDenom S = Q * L := by
    simpa only [weightedDenom, Q, L] using (Finset.prod_erase_mul _ _ hα).symm
  change ((weightedDenom S : Polynomial ℂ) : PowerSeries ℂ) *
      (PowerSeries.C (c α) * PowerSeries.mk (singlePowerSeq α)) =
    ((Polynomial.C (c α) * M * Q : Polynomial ℂ) : PowerSeries ℂ)
  rw [hfac, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C]
  have hLM : (L : PowerSeries ℂ) * PowerSeries.mk (singlePowerSeq α) = (M : PowerSeries ℂ) :=
    one_sub_mul_singlePowerSeq α
  calc
    ((Q : PowerSeries ℂ) * (L : PowerSeries ℂ)) *
        (PowerSeries.C (c α) * PowerSeries.mk (singlePowerSeq α))
      = PowerSeries.C (c α) * ((L : PowerSeries ℂ) * PowerSeries.mk (singlePowerSeq α)) *
          (Q : PowerSeries ℂ) := by ring
    _ = PowerSeries.C (c α) * (M : PowerSeries ℂ) * (Q : PowerSeries ℂ) := by rw [hLM]

private lemma eval_weightedDenom_inv_eq_zero {S : Finset ℂ} {α : ℂ} (hα : α ∈ S) (hα0 : α ≠ 0) :
    (weightedDenom S).eval α⁻¹ = 0 := by
  rw [weightedDenom, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hα (by simp [mul_inv_cancel₀ hα0])

private lemma eval_weightedNumer_inv_ne_zero {S : Finset ℂ} {c : ℂ → ℂ} {α : ℂ}
    (hα : α ∈ S) (hα0 : α ≠ 0) (hc : c α ≠ 0) :
    (weightedNumer S c).eval α⁻¹ ≠ 0 := by
  rw [weightedNumer, eval_sum_poly]
  have hsum : (∑ β ∈ S,
      (Polynomial.C (c β) * (Polynomial.C β * Polynomial.X) *
        ∏ γ ∈ S.erase β, (1 - Polynomial.C γ * Polynomial.X)).eval α⁻¹) =
      c α * ∏ γ ∈ S.erase α, (1 - γ * α⁻¹) := by
    rw [Finset.sum_eq_single α]
    · simp [Polynomial.eval_prod, mul_inv_cancel₀ hα0]
    · intro β _ hβα
      have hα_mem : α ∈ S.erase β := Finset.mem_erase.mpr ⟨hβα.symm, hα⟩
      have hprod_zero :
          (∏ γ ∈ S.erase β, (1 - Polynomial.C γ * Polynomial.X)).eval α⁻¹ = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hα_mem (by simp [mul_inv_cancel₀ hα0])
      simp [hprod_zero]
    · exact fun hnot ↦ False.elim (hnot hα)
  rw [hsum]
  refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun γ hγ hsub ↦ ?_)
  have heq : γ * α⁻¹ = 1 := by linear_combination -hsub
  exact (Finset.mem_erase.mp hγ).1
    (by simpa [inv_mul_cancel_right₀ hα0] using congr_arg (· * α) heq)

private lemma summable_norm_poly_coeff_mul_pow (Q : Polynomial ℂ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖Q.coeff n * z ^ n‖ := by
  refine summable_of_ne_finset_zero (s := Finset.range (Q.natDegree + 1)) fun n hn ↦ ?_
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt
    (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hn)))]

private lemma tsum_poly_coeff_mul_pow (Q : Polynomial ℂ) (z : ℂ) :
    (∑' n : ℕ, Q.coeff n * z ^ n) = Q.eval z := by
  rw [tsum_eq_sum (s := Finset.range (Q.natDegree + 1)), Polynomial.eval_eq_sum_range]
  intro n hn
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt
    (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hn)))]

/-- Absolute convergence of $\sum_{n \ge 0} s_n z^n$ on $B \|z\| < 1$ when $s_0 = 0$ and
$\|s_n\| \le C B^n$ for all $n \ge 1$ (`0 ≤ C`, `0 < B`). -/
theorem summable_norm_mul_pow_of_bound {s : ℕ → ℂ} {C B : ℝ}
    (hs0 : s 0 = 0) (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖s n‖ ≤ C * B ^ n) {z : ℂ} (hz : B * ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖s n * z ^ n‖ := by
  have hgeom : Summable fun n : ℕ ↦ C * (B * ‖z‖) ^ n :=
    (summable_geometric_of_lt_one (mul_nonneg hB.le (norm_nonneg z)) hz).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rcases n with _ | n
  · simp [hs0, hC]
  · rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound (n + 1) (Nat.succ_pos n))
      (pow_nonneg (norm_nonneg z) _)

/-- **Analytic Cauchy-product evaluation bridge**: if `PowerSeries.mk s` (`s 0 = 0`,
`‖s n‖ ≤ C * B ^ n` for `n ≥ 1`) satisfies `A * mk s = D` in `PowerSeries ℂ` for polynomials
`A, D : Polynomial ℂ`, then `A.eval z * ∑' n, s n * z ^ n = D.eval z` whenever `B * ‖z‖ < 1`. -/
theorem eval_mul_tsum_eq_eval {A D : Polynomial ℂ} {s : ℕ → ℂ} {C B : ℝ}
    (hs0 : s 0 = 0)
    (hAD : ((A : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk s =
      ((D : Polynomial ℂ) : PowerSeries ℂ))
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖s n‖ ≤ C * B ^ n) {z : ℂ} (hz : B * ‖z‖ < 1) :
    A.eval z * (∑' n : ℕ, s n * z ^ n) = D.eval z := by
  rw [← tsum_poly_coeff_mul_pow A z, ← tsum_poly_coeff_mul_pow D z,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_poly_coeff_mul_pow A z)
      (summable_norm_mul_pow_of_bound hs0 hC hB hbound hz)]
  refine tsum_congr fun n ↦ ?_
  have hstep : ∑ kl ∈ Finset.antidiagonal n, (A.coeff kl.1 * z ^ kl.1) * (s kl.2 * z ^ kl.2) =
      (∑ kl ∈ Finset.antidiagonal n, A.coeff kl.1 * s kl.2) * z ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    calc
      (A.coeff kl.1 * z ^ kl.1) * (s kl.2 * z ^ kl.2)
        = (A.coeff kl.1 * s kl.2) * (z ^ kl.1 * z ^ kl.2) := by ring
      _ = (A.coeff kl.1 * s kl.2) * z ^ n := by rw [← pow_add, Finset.mem_antidiagonal.mp hkl]
  have hcoeff := congr_arg (PowerSeries.coeff n) hAD
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hcoeff
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at hcoeff
  rw [hstep, hcoeff]

/-- **Pole-obstruction vanishing principle**: if `A * mk s = D` in `PowerSeries ℂ` with
`‖s n‖ ≤ C * B ^ n` (`n ≥ 1`), then any root `z` of `A` with `B * ‖z‖ < 1` is a root of `D`. -/
theorem eval_eq_zero_of_powerSeries_mul_eq_of_norm_lt {A D : Polynomial ℂ} {s : ℕ → ℂ} {C B : ℝ}
    (hs0 : s 0 = 0)
    (hAD : ((A : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk s =
      ((D : Polynomial ℂ) : PowerSeries ℂ))
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖s n‖ ≤ C * B ^ n) {z : ℂ} (hz : B * ‖z‖ < 1)
    (hAz : A.eval z = 0) :
    D.eval z = 0 := by
  have heq := eval_mul_tsum_eq_eval hs0 hAD hC hB hbound hz
  rw [hAz, zero_mul] at heq
  exact heq.symm

/-- **Schmidt's Lemma 2A / Iwaniec–Kowalski Lemma 11.14 (Weighted Power-Sum Amplification)**:
if `‖weightedPowerSum S c n‖ ≤ C * B ^ n` for all `n ≥ 1` (`0 ≤ C`, `0 < B`), then every node
`α ∈ S` with nonzero weight `c α ≠ 0` satisfies the constant-free bound `‖α‖ ≤ B`. -/
theorem norm_le_of_weightedPowerSum_bound {S : Finset ℂ} {c : ℂ → ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖weightedPowerSum S c n‖ ≤ C * B ^ n)
    {α : ℂ} (hα : α ∈ S) (hc : c α ≠ 0) :
    ‖α‖ ≤ B := by
  by_contra! hgt
  have hα_pos : 0 < ‖α‖ := lt_trans hB hgt
  have hα0 : α ≠ 0 := norm_pos_iff.mp hα_pos
  have hz : B * ‖α⁻¹‖ < 1 := by
    rw [norm_inv, ← div_eq_mul_inv]
    exact (div_lt_one hα_pos).mpr hgt
  exact eval_weightedNumer_inv_ne_zero hα hα0 hc
    (eval_eq_zero_of_powerSeries_mul_eq_of_norm_lt (weightedPowerSum_zero S c)
      (weightedDenom_mul_mk_eq S c) hC hB hbound hz (eval_weightedDenom_inv_eq_zero hα hα0))

/-- **Multiset Power-Sum Root-Modulus Amplification** (Weil, Bombieri, Schmidt, Iwaniec–Kowalski):
if `R : Multiset ℂ` satisfies `‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n` for all `1 ≤ n` with
`0 ≤ C` and `0 < B`, then every `α ∈ R` satisfies `‖α‖ ≤ B`, completely eliminating `C`. -/
theorem norm_mem_le_of_powerSum_bound {R : Multiset ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n)
    {α : ℂ} (hα : α ∈ R) :
    ‖α‖ ≤ B := by
  have hbound' : ∀ n : ℕ, 1 ≤ n →
      ‖weightedPowerSum R.toFinset (fun β ↦ (Multiset.count β R : ℂ)) n‖ ≤ C * B ^ n := by
    intro n hn
    rw [← reciprocalRootPowerSum_eq_weightedPowerSum R n]
    exact hbound n hn
  exact norm_le_of_weightedPowerSum_bound hC hB hbound' (Multiset.mem_toFinset.mpr hα)
    (Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hα).ne')

/-- **Constant-free multiset sum bound**: `‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n` (`n ≥ 1`,
`0 ≤ C`, `0 < B`) implies `‖R.sum‖ ≤ R.card * B`. -/
theorem norm_sum_le_card_mul_of_powerSum_bound {R : Multiset ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n) :
    ‖R.sum‖ ≤ (R.card : ℝ) * B := by
  have hall : ∀ α ∈ R, ‖α‖ ≤ B := fun α hα ↦ norm_mem_le_of_powerSum_bound hC hB hbound hα
  simpa using norm_reciprocalRootPowerSum_le_of_norm_le hall le_rfl

/-- **Bootstrap amplification of all power sums**: `‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n`
(`n ≥ 1`) sharpens `C` automatically to `R.card` for every `n ≥ 1`. -/
theorem norm_reciprocalRootPowerSum_le_card_mul_pow_of_powerSum_bound {R : Multiset ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖reciprocalRootPowerSum R n‖ ≤ (R.card : ℝ) * B ^ n :=
  norm_reciprocalRootPowerSum_le_of_norm_le
    (fun _ hα ↦ norm_mem_le_of_powerSum_bound hC hB hbound hα) hn

/-- Pointwise root-modulus amplification for `α : Fin m → ℂ` from `tuplePowerSum` bounds. -/
theorem norm_apply_le_of_tuplePowerSum_bound {m : ℕ} {α : Fin m → ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖tuplePowerSum α n‖ ≤ C * B ^ n) (i : Fin m) :
    ‖α i‖ ≤ B :=
  norm_mem_le_of_powerSum_bound hC hB hbound
    (Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp (Finset.mem_univ i), rfl⟩)

/-- Sharp first-moment bound `‖∑ i, α i‖ ≤ m * B` for `α : Fin m → ℂ` from `tuplePowerSum`
bounds. -/
theorem norm_sum_le_of_tuplePowerSum_bound {m : ℕ} {α : Fin m → ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖tuplePowerSum α n‖ ≤ C * B ^ n) :
    ‖∑ i : Fin m, α i‖ ≤ (m : ℝ) * B := by
  have h := norm_sum_le_card_mul_of_powerSum_bound hC hB hbound
  rwa [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_eq_multiset_sum] at h

/-! ### 3. Reciprocal-root factorization and Vieta binomial coefficient bounds -/

/-- Local Euler-factor / Weil polynomial $\prod_{\alpha \in R} (1 - \alpha X) \in \mathbb{C}[X]$
associated to a multiset `R : Multiset ℂ` of reciprocal roots. -/
noncomputable def reciprocalRootPoly (R : Multiset ℂ) : Polynomial ℂ :=
  (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod

/-- Definitional unfolding of `reciprocalRootPoly`. -/
theorem reciprocalRootPoly_def (R : Multiset ℂ) :
    reciprocalRootPoly R = (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := rfl

/-- Over the empty multiset `0`, `reciprocalRootPoly 0 = 1`. -/
@[simp] theorem reciprocalRootPoly_zero : reciprocalRootPoly 0 = 1 := rfl

/-- Over a singleton `{α}`, `reciprocalRootPoly {α} = 1 - C α * X`. -/
theorem reciprocalRootPoly_singleton (α : ℂ) :
    reciprocalRootPoly {α} = 1 - Polynomial.C α * Polynomial.X := by simp [reciprocalRootPoly_def]

/-- Cons-multiplicativity of `reciprocalRootPoly`. -/
@[simp] theorem reciprocalRootPoly_cons (α : ℂ) (R : Multiset ℂ) :
    reciprocalRootPoly (α ::ₘ R) =
      (1 - Polynomial.C α * Polynomial.X) * reciprocalRootPoly R := by
  simp [reciprocalRootPoly_def]

/-- Multiset-sum multiplicativity of `reciprocalRootPoly`. -/
theorem reciprocalRootPoly_add (R₁ R₂ : Multiset ℂ) :
    reciprocalRootPoly (R₁ + R₂) = reciprocalRootPoly R₁ * reciprocalRootPoly R₂ := by
  simp [reciprocalRootPoly_def]

/-- On `Multiset.replicate d α`, `reciprocalRootPoly` equals `(1 - C α * X) ^ d`. -/
theorem reciprocalRootPoly_replicate (d : ℕ) (α : ℂ) :
    reciprocalRootPoly (Multiset.replicate d α) = (1 - Polynomial.C α * Polynomial.X) ^ d := by
  simp [reciprocalRootPoly_def]

/-- Evaluation of `reciprocalRootPoly R` at `z : ℂ`. -/
theorem eval_reciprocalRootPoly (R : Multiset ℂ) (z : ℂ) :
    (reciprocalRootPoly R).eval z = (R.map fun α ↦ 1 - α * z).prod := by
  rw [reciprocalRootPoly_def, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp

/-- Constant coefficient `(reciprocalRootPoly R).coeff 0 = 1` for every multiset `R`. -/
theorem coeff_zero_reciprocalRootPoly (R : Multiset ℂ) :
    (reciprocalRootPoly R).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_reciprocalRootPoly]
  simp

/-- Nonvanishing of `reciprocalRootPoly R` in `Polynomial ℂ`. -/
theorem reciprocalRootPoly_ne_zero (R : Multiset ℂ) : reciprocalRootPoly R ≠ 0 := by
  intro h
  have h0 := coeff_zero_reciprocalRootPoly R
  rw [h, Polynomial.coeff_zero] at h0
  exact zero_ne_one h0

/-- First Vieta relation `(reciprocalRootPoly R).coeff 1 = - R.sum`. -/
theorem coeff_one_reciprocalRootPoly (R : Multiset ℂ) :
    (reciprocalRootPoly R).coeff 1 = -R.sum := by
  induction R using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @cons α R ih =>
    rw [reciprocalRootPoly_cons, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_zero_reciprocalRootPoly, mul_one, ih,
      Multiset.sum_cons]
    ring

/-- Degree upper bound `(reciprocalRootPoly R).natDegree ≤ R.card`. -/
theorem natDegree_reciprocalRootPoly_le (R : Multiset ℂ) :
    (reciprocalRootPoly R).natDegree ≤ R.card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons α R ih =>
    rw [reciprocalRootPoly_cons, Multiset.card_cons]
    have hdegCX : (Polynomial.C α * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C])
    have hdeg1 : (1 - Polynomial.C α * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hdegCX)
    exact Polynomial.natDegree_mul_le.trans (by omega)

/-- **Vieta binomial coefficient bound**: if every `α ∈ R` satisfies `‖α‖ ≤ B` (`0 ≤ B`), then
`‖(reciprocalRootPoly R).coeff k‖ ≤ (R.card).choose k * B ^ k` for every `k : ℕ`. -/
theorem norm_coeff_reciprocalRootPoly_le_choose_mul_pow {R : Multiset ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hR : ∀ α ∈ R, ‖α‖ ≤ B) (k : ℕ) :
    ‖(reciprocalRootPoly R).coeff k‖ ≤ (Nat.choose R.card k : ℝ) * B ^ k := by
  induction R using Multiset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp
    · simp [Polynomial.coeff_one]
  | @cons α R ih =>
    have hα : ‖α‖ ≤ B := hR α (Multiset.mem_cons_self α R)
    have hR' : ∀ β ∈ R, ‖β‖ ≤ B := fun β hβ ↦ hR β (Multiset.mem_cons_of_mem hβ)
    rw [reciprocalRootPoly_cons, Multiset.card_cons]
    rcases k with _ | k
    · simp [coeff_zero_reciprocalRootPoly]
    · have hcoeff : ((1 - Polynomial.C α * Polynomial.X) * reciprocalRootPoly R).coeff (k + 1) =
          (reciprocalRootPoly R).coeff (k + 1) - α * (reciprocalRootPoly R).coeff k := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hcoeff, Nat.choose_succ_succ']
      push_cast
      calc
        ‖(reciprocalRootPoly R).coeff (k + 1) - α * (reciprocalRootPoly R).coeff k‖
          ≤ ‖(reciprocalRootPoly R).coeff (k + 1)‖ + ‖α‖ * ‖(reciprocalRootPoly R).coeff k‖ := by
            rw [← norm_mul]
            exact norm_sub_le _ _
        _ ≤ (Nat.choose R.card (k + 1) : ℝ) * B ^ (k + 1) +
              B * ((Nat.choose R.card k : ℝ) * B ^ k) :=
            add_le_add (ih hR' (k + 1)) (mul_le_mul hα (ih hR' k) (norm_nonneg _) hB)
        _ = ((Nat.choose R.card k : ℝ) + (Nat.choose R.card (k + 1) : ℝ)) * B ^ (k + 1) := by
            rw [pow_succ']
            ring

/-- Canonical multiset of complex reciprocal roots `r⁻¹` (`r ∈ P.roots`) of `P : Polynomial ℂ`. -/
noncomputable def reciprocalRoots (P : Polynomial ℂ) : Multiset ℂ := P.roots.map Inv.inv

/-- Definitional unfolding of `reciprocalRoots`. -/
theorem reciprocalRoots_def (P : Polynomial ℂ) : reciprocalRoots P = P.roots.map Inv.inv := rfl

/-- At `P = 0`, `reciprocalRoots 0 = 0`. -/
@[simp] theorem reciprocalRoots_zero : reciprocalRoots 0 = 0 := by simp [reciprocalRoots_def]

/-- At `P = 1`, `reciprocalRoots 1 = 0`. -/
@[simp] theorem reciprocalRoots_one : reciprocalRoots 1 = 0 := by simp [reciprocalRoots_def]

/-- Over `ℂ`, `(reciprocalRoots P).card = P.natDegree` holds unconditionally for all `P`. -/
theorem card_reciprocalRoots (P : Polynomial ℂ) : (reciprocalRoots P).card = P.natDegree := by
  rw [reciprocalRoots_def, Multiset.card_map, (IsAlgClosed.splits P).natDegree_eq_card_roots]

/-- If `P.coeff 0 ≠ 0`, then `0` does not belong to `reciprocalRoots P`. -/
theorem zero_notMem_reciprocalRoots {P : Polynomial ℂ} (hP0 : P.coeff 0 ≠ 0) :
    (0 : ℂ) ∉ reciprocalRoots P := by
  intro h0
  rw [reciprocalRoots_def] at h0
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0
  have hr_eq : r = 0 := inv_eq_zero.mp hr0
  subst hr_eq
  have hev : P.eval 0 = 0 := (Polynomial.mem_roots (fun hP ↦ hP0 (by simp [hP]))).mp hr
  rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
  exact hP0 hev

/-- When `P.coeff 0 ≠ 0`, `α ∈ reciprocalRoots P` iff `α ≠ 0` and `P.eval α⁻¹ = 0`. -/
theorem mem_reciprocalRoots_iff {P : Polynomial ℂ} (hP0 : P.coeff 0 ≠ 0) {α : ℂ} :
    α ∈ reciprocalRoots P ↔ α ≠ 0 ∧ P.eval α⁻¹ = 0 := by
  have hP_ne : P ≠ 0 := fun hP ↦ hP0 (by simp [hP])
  constructor
  · intro hα
    have hα0 : α ≠ 0 := fun h ↦ zero_notMem_reciprocalRoots hP0 (h ▸ hα)
    rw [reciprocalRoots_def] at hα
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hα
    rw [inv_inv]
    exact ⟨hα0, (Polynomial.mem_roots hP_ne).mp hr⟩
  · rintro ⟨_, hev⟩
    rw [reciprocalRoots_def]
    exact Multiset.mem_map.mpr ⟨α⁻¹, (Polynomial.mem_roots hP_ne).mpr hev, inv_inv α⟩

/-- **Canonical reciprocal-root factorization** over `ℂ`: every `P : Polynomial ℂ` with
`P.coeff 0 = 1` factors identically as `P = reciprocalRootPoly (reciprocalRoots P)`. -/
theorem eq_reciprocalRootPoly_reciprocalRoots {P : Polynomial ℂ} (hP0 : P.coeff 0 = 1) :
    P = reciprocalRootPoly (reciprocalRoots P) := by
  have hprod := (IsAlgClosed.splits P).eq_prod_roots
  have heval0 : P.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hP0]
  have hlead_prod : P.leadingCoeff * (P.roots.map fun r ↦ -r).prod = 1 := by
    have h0 := congr_arg (Polynomial.eval 0) hprod
    rw [heval0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at h0
    simpa using h0.symm
  have hr_ne : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr rfl
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨0, hr, neg_zero⟩), mul_zero] at hlead_prod
    exact zero_ne_one hlead_prod
  have hinv_prod : (P.roots.map fun r ↦ (-r)⁻¹).prod = P.leadingCoeff := by
    have hne : (P.roots.map fun r ↦ -r).prod ≠ 0 := right_ne_zero_of_mul_eq_one hlead_prod
    rw [Multiset.prod_map_inv]
    exact mul_right_cancel₀ hne ((inv_mul_cancel₀ hne).trans hlead_prod.symm)
  have hmap : (P.roots.map fun r ↦ (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial ℂ)) =
      P.roots.map fun r ↦ Polynomial.C ((-r)⁻¹) * (Polynomial.X - Polynomial.C r) := by
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    rw [inv_neg, map_neg, neg_mul, mul_sub, ← map_mul, inv_mul_cancel₀ (hr_ne r hr), map_one]
    ring
  have hC_prod : (P.roots.map fun r ↦ Polynomial.C ((-r)⁻¹)).prod =
      Polynomial.C P.leadingCoeff := by
    rw [← hinv_prod]
    simpa [Multiset.map_map] using
      (map_multiset_prod Polynomial.C (P.roots.map fun r ↦ (-r)⁻¹)).symm
  rw [reciprocalRootPoly_def, reciprocalRoots_def, Multiset.map_map]
  change P = (P.roots.map fun r ↦ (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial ℂ)).prod
  rw [hmap, Multiset.prod_map_mul, hC_prod]
  exact hprod

private lemma roots_one_sub_C_mul_X {α : ℂ} (hα : α ≠ 0) :
    (1 - Polynomial.C α * Polynomial.X).roots = {α⁻¹} := by
  have hfac : (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) =
      Polynomial.C (-α) * (Polynomial.X - Polynomial.C α⁻¹) := by
    rw [map_neg, neg_mul, mul_sub, ← map_mul, mul_inv_cancel₀ hα, map_one]
    ring
  rw [hfac, Polynomial.roots_C_mul _ (neg_ne_zero.mpr hα), Polynomial.roots_X_sub_C]

/-- **Two-sided reciprocal-root inversion**: if `(0 : ℂ) ∉ R`, then
`reciprocalRoots (reciprocalRootPoly R) = R` with exact multiplicities. -/
theorem reciprocalRoots_reciprocalRootPoly {R : Multiset ℂ} (h0 : (0 : ℂ) ∉ R) :
    reciprocalRoots (reciprocalRootPoly R) = R := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons α R ih =>
    have hα : α ≠ 0 := fun h ↦ h0 (h ▸ Multiset.mem_cons_self α R)
    have hR0 : (0 : ℂ) ∉ R := fun h ↦ h0 (Multiset.mem_cons_of_mem h)
    have hL_ne : (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) ≠ 0 := fun h ↦ by
      simpa using congr_arg (Polynomial.eval 0) h
    have hprod_ne : (1 - Polynomial.C α * Polynomial.X) * reciprocalRootPoly R ≠ 0 :=
      mul_ne_zero hL_ne (reciprocalRootPoly_ne_zero R)
    rw [reciprocalRoots_def, reciprocalRootPoly_cons, Polynomial.roots_mul hprod_ne,
      roots_one_sub_C_mul_X hα, Multiset.map_add, Multiset.map_singleton, inv_inv]
    simpa [reciprocalRoots_def] using congr_arg (α ::ₘ ·) (ih hR0)

/-- When `(0 : ℂ) ∉ R`, `(reciprocalRootPoly R).natDegree = R.card`. -/
theorem natDegree_reciprocalRootPoly_eq_card_of_zero_notMem {R : Multiset ℂ} (h0 : (0 : ℂ) ∉ R) :
    (reciprocalRootPoly R).natDegree = R.card := by
  rw [← card_reciprocalRoots, reciprocalRoots_reciprocalRootPoly h0]

/-- First Vieta formula on `reciprocalRoots P`: `P.coeff 0 = 1` implies
`P.coeff 1 = - (reciprocalRoots P).sum`. -/
theorem coeff_one_eq_neg_sum_reciprocalRoots {P : Polynomial ℂ} (hP0 : P.coeff 0 = 1) :
    P.coeff 1 = -(reciprocalRoots P).sum := by
  conv_lhs => rw [eq_reciprocalRootPoly_reciprocalRoots hP0]
  exact coeff_one_reciprocalRootPoly (reciprocalRoots P)

/-- Multiplicativity of `reciprocalRoots` on nonzero complex polynomials. -/
theorem reciprocalRoots_mul {P Q : Polynomial ℂ} (hPQ : P * Q ≠ 0) :
    reciprocalRoots (P * Q) = reciprocalRoots P + reciprocalRoots Q := by
  rw [reciprocalRoots_def, Polynomial.roots_mul hPQ, Multiset.map_add, ← reciprocalRoots_def,
    ← reciprocalRoots_def]

/-! ### 4. Logarithmic derivatives, Newton–Girard identities, and amplification bridges -/

/-- **Formal logarithmic-derivative identity** for `reciprocalRootPoly R` in `PowerSeries ℂ`. -/
theorem reciprocalRootPoly_mul_powerSeries_eq_neg_X_mul_derivative (R : Multiset ℂ) :
    ((reciprocalRootPoly R : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (reciprocalRootPowerSum R) =
      -PowerSeries.X *
        ((Polynomial.derivative (reciprocalRootPoly R) : Polynomial ℂ) : PowerSeries ℂ) := by
  induction R using Multiset.induction_on with
  | empty =>
    have hmk : PowerSeries.mk (reciprocalRootPowerSum 0) = 0 := by
      ext n
      simp
    simp [hmk]
  | @cons α R ih =>
    let L : Polynomial ℂ := 1 - Polynomial.C α * Polynomial.X
    let Q : Polynomial ℂ := reciprocalRootPoly R
    let M : Polynomial ℂ := Polynomial.C α * Polynomial.X
    have hmk_cons : PowerSeries.mk (reciprocalRootPowerSum (α ::ₘ R)) =
        PowerSeries.mk (singlePowerSeq α) + PowerSeries.mk (reciprocalRootPowerSum R) := by
      ext n
      rcases n with _ | n
      · simp [singlePowerSeq]
      · simp [reciprocalRootPowerSum_succ, singlePowerSeq]
    have hderivL : Polynomial.derivative L = -Polynomial.C α := by simp [L]
    rw [reciprocalRootPoly_cons]
    change ((L * Q : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (reciprocalRootPowerSum (α ::ₘ R)) =
      -PowerSeries.X * ((Polynomial.derivative (L * Q) : Polynomial ℂ) : PowerSeries ℂ)
    rw [hmk_cons, Polynomial.derivative_mul, hderivL, Polynomial.coe_mul, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_C]
    have hL : (L : PowerSeries ℂ) * PowerSeries.mk (singlePowerSeq α) = (M : PowerSeries ℂ) :=
      one_sub_mul_singlePowerSeq α
    have hM : (M : PowerSeries ℂ) = PowerSeries.C α * PowerSeries.X := by
      simp [M, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    let dQ : PowerSeries ℂ := ((Polynomial.derivative Q : Polynomial ℂ) : PowerSeries ℂ)
    change ((L : PowerSeries ℂ) * (Q : PowerSeries ℂ)) *
        (PowerSeries.mk (singlePowerSeq α) + PowerSeries.mk (reciprocalRootPowerSum R)) =
      -PowerSeries.X * (-PowerSeries.C α * (Q : PowerSeries ℂ) + (L : PowerSeries ℂ) * dQ)
    have ih' : (Q : PowerSeries ℂ) * PowerSeries.mk (reciprocalRootPowerSum R) =
        -PowerSeries.X * dQ := ih
    calc
      ((L : PowerSeries ℂ) * (Q : PowerSeries ℂ)) *
          (PowerSeries.mk (singlePowerSeq α) + PowerSeries.mk (reciprocalRootPowerSum R))
        = ((L : PowerSeries ℂ) * PowerSeries.mk (singlePowerSeq α)) * (Q : PowerSeries ℂ) +
            (L : PowerSeries ℂ) *
              ((Q : PowerSeries ℂ) * PowerSeries.mk (reciprocalRootPowerSum R)) := by ring
      _ = (M : PowerSeries ℂ) * (Q : PowerSeries ℂ) +
            (L : PowerSeries ℂ) * (-PowerSeries.X * dQ) := by rw [hL, ih']
      _ = -PowerSeries.X *
            (-PowerSeries.C α * (Q : PowerSeries ℂ) + (L : PowerSeries ℂ) * dQ) := by
            rw [hM]
            ring

/-- Every `P : Polynomial ℂ` with `P.coeff 0 = 1` satisfies
`P * mk (reciprocalRootPowerSum (reciprocalRoots P)) = - X * derivative P` in `PowerSeries ℂ`. -/
theorem mul_powerSeries_reciprocalRoots_eq_neg_X_mul_derivative {P : Polynomial ℂ}
    (hP0 : P.coeff 0 = 1) :
    ((P : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (reciprocalRootPowerSum (reciprocalRoots P)) =
      -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ) := by
  have h := reciprocalRootPoly_mul_powerSeries_eq_neg_X_mul_derivative (reciprocalRoots P)
  rwa [← eq_reciprocalRootPoly_reciprocalRoots hP0] at h

/-- Uniqueness of the logarithmic-derivative trace sequence when `P.coeff 0 = 1` and `t 0 = 0`. -/
theorem eq_reciprocalRootPowerSum_of_logDeriv_eq {P : Polynomial ℂ} (hP0 : P.coeff 0 = 1)
    {t : ℕ → ℂ} (ht0 : t 0 = 0)
    (ht : ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ)) (n : ℕ) :
    t n = reciprocalRootPowerSum (reciprocalRoots P) n := by
  cases n with
  | zero => rw [ht0, reciprocalRootPowerSum_zero]
  | succ n =>
    have hunit : IsUnit ((P : Polynomial ℂ) : PowerSeries ℂ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hP0]
      exact isUnit_one
    have hmk := hunit.mul_left_cancel
      (ht.trans (mul_powerSeries_reciprocalRoots_eq_neg_X_mul_derivative hP0).symm)
    simpa only [PowerSeries.coeff_mk] using congr_arg (PowerSeries.coeff (n + 1)) hmk

private lemma coeff_neg_X_mul_derivative (P : Polynomial ℂ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n
        (-PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ)) =
      -(n : ℂ) * P.coeff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe,
    Polynomial.coeff_derivative]
  push_cast
  ring

/-- **Newton–Girard identity (antidiagonal form)** for `P.coeff 0 = 1` and `1 ≤ n`. -/
theorem newton_girard_antidiagonal {P : Polynomial ℂ} (hP0 : P.coeff 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ ij ∈ Finset.antidiagonal n,
        P.coeff ij.1 * reciprocalRootPowerSum (reciprocalRoots P) ij.2 =
      -(n : ℂ) * P.coeff n := by
  have hcoeff :=
    congr_arg (PowerSeries.coeff n) (mul_powerSeries_reciprocalRoots_eq_neg_X_mul_derivative hP0)
  rw [PowerSeries.coeff_mul, coeff_neg_X_mul_derivative P hn] at hcoeff
  simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk] using hcoeff

/-- **Newton–Girard identity (range recurrence form)** for `P.coeff 0 = 1` and `1 ≤ n`. -/
theorem newton_girard_range {P : Polynomial ℂ} (hP0 : P.coeff 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
        P.coeff k * reciprocalRootPowerSum (reciprocalRoots P) (n - k) =
      -(n : ℂ) * P.coeff n := by
  rw [← newton_girard_antidiagonal hP0 hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, reciprocalRootPowerSum_zero, mul_zero, add_zero]

/-- **Reciprocal-root modulus bound from logarithmic-derivative traces** (`‖α‖ ≤ B`). -/
theorem norm_mem_reciprocalRoots_le_of_logDeriv_trace_bound {P : Polynomial ℂ}
    (hP0 : P.coeff 0 = 1) {t : ℕ → ℂ} (ht0 : t 0 = 0)
    (ht : ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ C * B ^ n)
    {α : ℂ} (hα : α ∈ reciprocalRoots P) :
    ‖α‖ ≤ B := by
  refine norm_mem_le_of_powerSum_bound hC hB (fun n hn ↦ ?_) hα
  rw [← eq_reciprocalRootPowerSum_of_logDeriv_eq hP0 ht0 ht n]
  exact hbound n hn

/-- **All-coefficient Vieta binomial bound from logarithmic-derivative traces**. -/
theorem norm_coeff_le_choose_mul_pow_of_logDeriv_trace_bound {P : Polynomial ℂ} {d : ℕ}
    (hP0 : P.coeff 0 = 1) (hPdeg : P.natDegree ≤ d)
    {t : ℕ → ℂ} (ht0 : t 0 = 0)
    (ht : ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ C * B ^ n) (k : ℕ) :
    ‖P.coeff k‖ ≤ (Nat.choose d k : ℝ) * B ^ k := by
  have hall : ∀ α ∈ reciprocalRoots P, ‖α‖ ≤ B := fun α hα ↦
    norm_mem_reciprocalRoots_le_of_logDeriv_trace_bound hP0 ht0 ht hC hB hbound hα
  have hcard : (reciprocalRoots P).card ≤ d := (card_reciprocalRoots P).le.trans hPdeg
  have hchoose : (Nat.choose (reciprocalRoots P).card k : ℝ) ≤ (Nat.choose d k : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose k hcard)
  conv_lhs => rw [eq_reciprocalRootPoly_reciprocalRoots hP0]
  exact (norm_coeff_reciprocalRootPoly_le_choose_mul_pow hB.le hall k).trans
    (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hB.le k))

/-- Sharp real-difference linear coefficient bound `‖P.coeff 1‖ ≤ ((m : ℝ) - 1) * B` (`1 ≤ m`). -/
theorem norm_coeff_one_le_sub_one_mul_of_logDeriv_trace_bound {P : Polynomial ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hP0 : P.coeff 0 = 1) (hPdeg : P.natDegree ≤ m - 1)
    {t : ℕ → ℂ} (ht0 : t 0 = 0)
    (ht : ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ C * B ^ n) :
    ‖P.coeff 1‖ ≤ ((m : ℝ) - 1) * B := by
  have hk1 := norm_coeff_le_choose_mul_pow_of_logDeriv_trace_bound hP0 hPdeg ht0 ht hC hB hbound 1
  rwa [Nat.choose_one_right, pow_one, Nat.cast_sub hm, Nat.cast_one] at hk1

/-- **Exact Polynomial Logarithmic-Derivative Amplification Bridge**: if `P : Polynomial ℂ` has
`P.coeff 0 = 1` and `P.natDegree ≤ m - 1` (`1 ≤ m`), and its logarithmic derivative
`- X * P'(X) / P(X) = ∑_{n ≥ 1} t_n X^n` satisfies `‖t n‖ ≤ C * B ^ n` for all `n ≥ 1` with
arbitrary `C ≥ 0` and `B > 0`, then `‖P.coeff 1‖ ≤ ((m - 1 : ℕ) : ℝ) * B`. -/
theorem norm_coeff_one_le_of_logDeriv_trace_bound {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hP0 : P.coeff 0 = 1) (hPdeg : P.natDegree ≤ m - 1)
    {t : ℕ → ℂ} (ht0 : t 0 = 0)
    (ht : ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ C * B ^ n) :
    ‖P.coeff 1‖ ≤ ((m - 1 : ℕ) : ℝ) * B := by
  rw [Nat.cast_sub hm, Nat.cast_one]
  exact norm_coeff_one_le_sub_one_mul_of_logDeriv_trace_bound hm hP0 hPdeg ht0 ht hC hB hbound

/-- Coprime polynomials `P, Q : Polynomial ℂ` with nonzero constant terms have disjoint reciprocal
root multisets `reciprocalRoots P` and `reciprocalRoots Q`. -/
theorem disjoint_reciprocalRoots_of_isCoprime {P Q : Polynomial ℂ} (hcop : IsCoprime P Q)
    (hP0 : P.coeff 0 ≠ 0) (hQ0 : Q.coeff 0 ≠ 0) :
    Disjoint (reciprocalRoots P) (reciprocalRoots Q) := by
  rw [Multiset.disjoint_left]
  intro α hαP hαQ
  obtain ⟨a, b, hab⟩ := hcop
  have hev1 := congr_arg (Polynomial.eval α⁻¹) hab
  simp [((mem_reciprocalRoots_iff hP0).mp hαP).2, ((mem_reciprocalRoots_iff hQ0).mp hαQ).2] at hev1

/-- **Rational Zeta-Function Logarithmic-Derivative Amplification** (Schmidt Theorem 2B,
Bombieri–Weil): for coprime `P, Q : Polynomial ℂ` with `P.coeff 0 = Q.coeff 0 = 1`, an $O(B^n)$
bound on the logarithmic-derivative traces of `P / Q` bounds both `reciprocalRoots P` and
`reciprocalRoots Q` by `B`. -/
theorem norm_mem_reciprocalRoots_le_of_coprime_rational_logDeriv_bound {P Q : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    {t : ℕ → ℂ} (ht0 : t 0 = 0)
    (ht : ((P * Q : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      PowerSeries.X *
        (((Polynomial.derivative Q * P - Q * Polynomial.derivative P : Polynomial ℂ)) :
          PowerSeries ℂ))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ C * B ^ n) :
    (∀ α ∈ reciprocalRoots P, ‖α‖ ≤ B) ∧ (∀ β ∈ reciprocalRoots Q, ‖β‖ ≤ B) := by
  let RP := reciprocalRoots P
  let RQ := reciprocalRoots Q
  let S : Finset ℂ := RP.toFinset ∪ RQ.toFinset
  let c : ℂ → ℂ := fun z ↦ (Multiset.count z RP : ℂ) - (Multiset.count z RQ : ℂ)
  have hunitP : IsUnit ((P : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hP0]
    exact isUnit_one
  have hunitQ : IsUnit ((Q : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hQ0]
    exact isUnit_one
  let dP : PowerSeries ℂ := ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ)
  let dQ : PowerSeries ℂ := ((Polynomial.derivative Q : Polynomial ℂ) : PowerSeries ℂ)
  have hPQ_id : ((P * Q : Polynomial ℂ) : PowerSeries ℂ) *
      (PowerSeries.mk (reciprocalRootPowerSum RP) -
        PowerSeries.mk (reciprocalRootPowerSum RQ)) =
      PowerSeries.X *
        (((Polynomial.derivative Q * P - Q * Polynomial.derivative P : Polynomial ℂ)) :
          PowerSeries ℂ) := by
    have hPid : (P : PowerSeries ℂ) * PowerSeries.mk (reciprocalRootPowerSum RP) =
        -PowerSeries.X * dP := mul_powerSeries_reciprocalRoots_eq_neg_X_mul_derivative hP0
    have hQid : (Q : PowerSeries ℂ) * PowerSeries.mk (reciprocalRootPowerSum RQ) =
        -PowerSeries.X * dQ := mul_powerSeries_reciprocalRoots_eq_neg_X_mul_derivative hQ0
    rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
    change ((P : PowerSeries ℂ) * (Q : PowerSeries ℂ)) *
        (PowerSeries.mk (reciprocalRootPowerSum RP) -
          PowerSeries.mk (reciprocalRootPowerSum RQ)) =
      PowerSeries.X * (dQ * (P : PowerSeries ℂ) - (Q : PowerSeries ℂ) * dP)
    calc
      ((P : PowerSeries ℂ) * (Q : PowerSeries ℂ)) *
          (PowerSeries.mk (reciprocalRootPowerSum RP) -
            PowerSeries.mk (reciprocalRootPowerSum RQ))
        = (Q : PowerSeries ℂ) *
            ((P : PowerSeries ℂ) * PowerSeries.mk (reciprocalRootPowerSum RP)) -
            (P : PowerSeries ℂ) *
              ((Q : PowerSeries ℂ) * PowerSeries.mk (reciprocalRootPowerSum RQ)) := by ring
      _ = (Q : PowerSeries ℂ) * (-PowerSeries.X * dP) -
            (P : PowerSeries ℂ) * (-PowerSeries.X * dQ) := by rw [hPid, hQid]
      _ = PowerSeries.X * (dQ * (P : PowerSeries ℂ) - (Q : PowerSeries ℂ) * dP) := by ring
  have hunitPQ : IsUnit (((P * Q : Polynomial ℂ) : PowerSeries ℂ)) := by
    rw [Polynomial.coe_mul]
    exact hunitP.mul hunitQ
  have hmk_eq := hunitPQ.mul_left_cancel (ht.trans hPQ_id.symm)
  have ht_eq_w : ∀ n : ℕ, t n = weightedPowerSum S c n := by
    intro n
    cases n with
    | zero => rw [ht0, weightedPowerSum_zero]
    | succ n =>
      have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
      have hcoeff := congr_arg (PowerSeries.coeff (n + 1)) hmk_eq
      simp only [map_sub, PowerSeries.coeff_mk] at hcoeff
      rw [hcoeff, reciprocalRootPowerSum_eq_weightedPowerSum,
        reciprocalRootPowerSum_eq_weightedPowerSum, weightedPowerSum_of_ne_zero _ _ hn,
        weightedPowerSum_of_ne_zero _ _ hn, weightedPowerSum_of_ne_zero _ _ hn]
      have hsubP : ∑ z ∈ RP.toFinset, (Multiset.count z RP : ℂ) * z ^ (n + 1) =
          ∑ z ∈ S, (Multiset.count z RP : ℂ) * z ^ (n + 1) :=
        Finset.sum_subset Finset.subset_union_left fun _ _ hz ↦ by
          simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)]
      have hsubQ : ∑ z ∈ RQ.toFinset, (Multiset.count z RQ : ℂ) * z ^ (n + 1) =
          ∑ z ∈ S, (Multiset.count z RQ : ℂ) * z ^ (n + 1) :=
        Finset.sum_subset Finset.subset_union_right fun _ _ hz ↦ by
          simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)]
      rw [hsubP, hsubQ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm
  have hboundW : ∀ n : ℕ, 1 ≤ n → ‖weightedPowerSum S c n‖ ≤ C * B ^ n := fun n hn ↦ by
    rw [← ht_eq_w n]
    exact hbound n hn
  have hdisj : Disjoint RP RQ :=
    disjoint_reciprocalRoots_of_isCoprime hcop (hP0.symm ▸ one_ne_zero) (hQ0.symm ▸ one_ne_zero)
  refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
  · have hcα : c α ≠ 0 := by
      simp only [c, Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp hdisj hα),
        Nat.cast_zero, sub_zero]
      exact Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hα).ne'
    exact norm_le_of_weightedPowerSum_bound hC hB hboundW
      (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hα)) hcα
  · have hcβ : c β ≠ 0 := by
      simp only [c, Multiset.count_eq_zero.mpr (Multiset.disjoint_right.mp hdisj hβ),
        Nat.cast_zero, zero_sub, neg_ne_zero]
      exact Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hβ).ne'
    exact norm_le_of_weightedPowerSum_bound hC hB hboundW
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hβ)) hcβ

/-! ### 5. Concrete Weil-polynomial producers and sharpness counterexamples -/

/-- Opposite-phase cancellation witness for `weightedPowerSum` on `{B, -B}` (`B ≠ 0`). -/
theorem weightedPowerSum_pair_neg_two {B : ℂ} (hB : B ≠ 0) :
    weightedPowerSum {B, -B} (fun _ ↦ 1) 1 = 0 ∧
      weightedPowerSum {B, -B} (fun _ ↦ 1) 2 = 2 * B ^ 2 := by
  have hne : B ≠ -B := fun h ↦ hB (by linear_combination h / 2)
  refine ⟨?_, ?_⟩
  · rw [weightedPowerSum_of_ne_zero _ _ one_ne_zero, Finset.sum_pair hne]
    ring
  · rw [weightedPowerSum_of_ne_zero _ _ (by decide : (2 : ℕ) ≠ 0), Finset.sum_pair hne]
    ring

/-- Opposite-phase witness for `tuplePowerSum` on `Fin 2`. -/
theorem tuplePowerSum_pair_neg (B : ℂ) :
    tuplePowerSum ![B, -B] 1 = 0 ∧ tuplePowerSum ![B, -B] 2 = 2 * B ^ 2 := by
  refine ⟨by simp [Fin.sum_univ_two], ?_⟩
  rw [tuplePowerSum_of_ne_zero _ (by decide : (2 : ℕ) ≠ 0), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Quadratic Hasse–Weil Euler-factor polynomial $1 - a X + q X^2 \in \mathbb{C}[X]$. -/
noncomputable def hasseWeilPoly (a q : ℝ) : Polynomial ℂ :=
  1 - Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (q : ℂ) * Polynomial.X ^ 2

/-- Definitional unfolding of `hasseWeilPoly`. -/
theorem hasseWeilPoly_def (a q : ℝ) :
    hasseWeilPoly a q =
      1 - Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (q : ℂ) * Polynomial.X ^ 2 := rfl

/-- At `(0, 0)`, `hasseWeilPoly 0 0 = 1`. -/
@[simp] theorem hasseWeilPoly_zero_zero : hasseWeilPoly 0 0 = 1 := by simp [hasseWeilPoly_def]

/-- Constant and linear coefficients and degree bound of `hasseWeilPoly a q`. -/
theorem coeff_hasseWeilPoly (a q : ℝ) :
    (hasseWeilPoly a q).coeff 0 = 1 ∧
      (hasseWeilPoly a q).coeff 1 = -(a : ℂ) ∧
      (hasseWeilPoly a q).natDegree ≤ 2 := by
  refine ⟨by simp [hasseWeilPoly_def],
    by simp [hasseWeilPoly_def, Polynomial.coeff_one, Polynomial.coeff_X_pow], ?_⟩
  rw [hasseWeilPoly_def]
  have hdegCX : (Polynomial.C (a : ℂ) * Polynomial.X).natDegree ≤ 2 :=
    Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C])
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hdegCX))
    (Polynomial.natDegree_C_mul_X_pow_le _ 2))

/-- Explicit complex-conjugate reciprocal-root factorization and Hasse bound $|a| \le 2\sqrt{q}$
for `hasseWeilPoly a q` whenever `0 < q` and `a ^ 2 ≤ 4 * q`. -/
theorem abs_le_two_mul_sqrt_of_hasseWeilPoly {a q : ℝ} (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) :
    ∃ α1 α2 : ℂ,
      hasseWeilPoly a q = reciprocalRootPoly {α1, α2} ∧
        reciprocalRoots (hasseWeilPoly a q) = {α1, α2} ∧
        ‖α1‖ = Real.sqrt q ∧
        ‖α2‖ = Real.sqrt q ∧
        |a| ≤ 2 * Real.sqrt q := by
  have hdisc : 0 ≤ 4 * q - a ^ 2 := sub_nonneg.mpr ha
  let s : ℝ := Real.sqrt (4 * q - a ^ 2)
  let α1 : ℂ := ((a : ℂ) + Complex.I * (s : ℂ)) / 2
  let α2 : ℂ := ((a : ℂ) - Complex.I * (s : ℂ)) / 2
  have hs_sq : s ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt hdisc
  have hsum : α1 + α2 = (a : ℂ) := by
    dsimp only [α1, α2]
    ring
  have hprod : α1 * α2 = (q : ℂ) := by
    have hcalc : α1 * α2 = (((a ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) := by
      dsimp only [α1, α2]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hcalc, hs_sq]
    congr 1
    linarith
  have hpoly : hasseWeilPoly a q = reciprocalRootPoly {α1, α2} := by
    rw [hasseWeilPoly_def, Multiset.insert_eq_cons, reciprocalRootPoly_cons,
      reciprocalRootPoly_singleton]
    have h1 : (1 - Polynomial.C α1 * Polynomial.X) * (1 - Polynomial.C α2 * Polynomial.X) =
        1 - Polynomial.C (α1 + α2) * Polynomial.X + Polynomial.C (α1 * α2) * Polynomial.X ^ 2 := by
      simp only [map_add, map_mul]
      ring
    rw [h1, hsum, hprod]
  have hmul_s : s * s = 4 * q - a ^ 2 := Real.mul_self_sqrt hdisc
  have hnorm1 : ‖α1‖ = Real.sqrt q := by
    have hre : α1.re = a / 2 := by simp [α1, div_eq_mul_inv]
    have him : α1.im = s / 2 := by simp [α1, div_eq_mul_inv]
    rw [Complex.norm_def, show Complex.normSq α1 = q by
      rw [Complex.normSq_apply, hre, him]
      nlinarith]
  have hnorm2 : ‖α2‖ = Real.sqrt q := by
    have hre : α2.re = a / 2 := by simp [α2, div_eq_mul_inv]
    have him : α2.im = -s / 2 := by simp [α2, div_eq_mul_inv, sub_eq_add_neg]
    rw [Complex.norm_def, show Complex.normSq α2 = q by
      rw [Complex.normSq_apply, hre, him]
      nlinarith]
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have h0_notMem : (0 : ℂ) ∉ ({α1, α2} : Multiset ℂ) := by
    intro hmem
    rw [Multiset.insert_eq_cons] at hmem
    rcases Multiset.mem_cons.mp hmem with h1 | htail
    · rw [← h1, norm_zero] at hnorm1
      exact hsqrt_pos.ne hnorm1
    · rw [← Multiset.mem_singleton.mp htail, norm_zero] at hnorm2
      exact hsqrt_pos.ne hnorm2
  have hroots : reciprocalRoots (hasseWeilPoly a q) = {α1, α2} := by
    rw [hpoly]
    exact reciprocalRoots_reciprocalRootPoly h0_notMem
  have hP_props := coeff_hasseWeilPoly a q
  let t : ℕ → ℂ := reciprocalRootPowerSum (reciprocalRoots (hasseWeilPoly a q))
  have ht_bound : ∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ (2 : ℝ) * (Real.sqrt q) ^ n := by
    intro n hn
    have hall : ∀ β ∈ ({α1, α2} : Multiset ℂ), ‖β‖ ≤ Real.sqrt q := by
      intro β hβ
      rw [Multiset.insert_eq_cons] at hβ
      rcases Multiset.mem_cons.mp hβ with rfl | htail
      · exact hnorm1.le
      · rw [Multiset.mem_singleton.mp htail]
        exact hnorm2.le
    simpa [t, hroots] using norm_reciprocalRootPowerSum_le_of_norm_le hall hn
  have hbridge := norm_coeff_one_le_of_logDeriv_trace_bound (m := 3) (by decide)
    hP_props.1 hP_props.2.2 (reciprocalRootPowerSum_zero _)
    (mul_powerSeries_reciprocalRoots_eq_neg_X_mul_derivative hP_props.1)
    (by norm_num : (0 : ℝ) ≤ 2) hsqrt_pos ht_bound
  rw [hP_props.2.1, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hbridge
  exact ⟨α1, α2, hpoly, hroots, hnorm1, hnorm2, by simpa using hbridge⟩

/-- **Extremal sharpness witness** for `norm_coeff_one_le_of_logDeriv_trace_bound`:
$P(X) = (1 - B X)^{m - 1}$ (`1 ≤ m`, `0 < B`) attains `‖P.coeff 1‖ = ((m : ℝ) - 1) * B`. -/
theorem exists_extremal_poly_coeff_one_eq {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ (P : Polynomial ℂ) (t : ℕ → ℂ),
      P.coeff 0 = 1 ∧
        P.natDegree = m - 1 ∧
        t 0 = 0 ∧
        ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
          -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ) ∧
        (∀ n : ℕ, 1 ≤ n → ‖t n‖ ≤ ((m - 1 : ℕ) : ℝ) * B ^ n) ∧
        ‖P.coeff 1‖ = ((m : ℝ) - 1) * B := by
  let R : Multiset ℂ := Multiset.replicate (m - 1) (B : ℂ)
  have hB0 : (0 : ℂ) ∉ R := fun hmem ↦
    hB.ne (Complex.ofReal_eq_zero.mp (Multiset.eq_of_mem_replicate hmem).symm).symm
  have hdeg : (reciprocalRootPoly R).natDegree = m - 1 := by
    simpa [R] using natDegree_reciprocalRootPoly_eq_card_of_zero_notMem hB0
  have hall : ∀ α ∈ R, ‖α‖ ≤ B := fun α hα ↦ by
    rw [Multiset.eq_of_mem_replicate hα, Complex.norm_real, Real.norm_of_nonneg hB.le]
  have ht_bound : ∀ n : ℕ, 1 ≤ n → ‖reciprocalRootPowerSum R n‖ ≤ ((m - 1 : ℕ) : ℝ) * B ^ n :=
    fun _ hn ↦ by simpa [R] using norm_reciprocalRootPowerSum_le_of_norm_le hall hn
  have hcoeff1 : ‖(reciprocalRootPoly R).coeff 1‖ = ((m : ℝ) - 1) * B := by
    rw [coeff_one_reciprocalRootPoly, norm_neg]
    simp only [R, Multiset.sum_replicate, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hB.le]
    rw [Nat.cast_sub hm, Nat.cast_one]
  exact ⟨reciprocalRootPoly R, reciprocalRootPowerSum R, coeff_zero_reciprocalRootPoly R, hdeg,
    reciprocalRootPowerSum_zero R,
    reciprocalRootPoly_mul_powerSeries_eq_neg_X_mul_derivative R, ht_bound, hcoeff1⟩

/-- **Sharpness counterexample 1 (single `n = 1` bound is insufficient)**: whenever `2 ≤ m`,
`0 < B`, and `((m - 1 : ℕ) : ℝ) < C`, a single `n = 1` trace bound `‖t 1‖ ≤ C * B` does not force
`‖P.coeff 1‖ ≤ (m - 1) * B`. -/
theorem exists_logDeriv_first_trace_bound_gt_sharp {m : ℕ} (hm : 2 ≤ m) (B C : ℝ)
    (hB : 0 < B) (hC : ((m - 1 : ℕ) : ℝ) < C) :
    ∃ (P : Polynomial ℂ) (t : ℕ → ℂ),
      P.coeff 0 = 1 ∧
        P.natDegree ≤ m - 1 ∧
        t 0 = 0 ∧
        ((P : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
          -PowerSeries.X * ((Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ) ∧
        ‖t 1‖ ≤ C * B ∧
        ((m - 1 : ℕ) : ℝ) * B < ‖P.coeff 1‖ := by
  have hCB_pos : 0 < C * B := mul_pos (lt_of_le_of_lt (Nat.cast_nonneg _) hC) hB
  let α : ℂ := ((C * B : ℝ) : ℂ)
  have hα_norm : ‖α‖ = C * B := by
    dsimp only [α]
    rw [Complex.norm_real, Real.norm_of_nonneg hCB_pos.le]
  let R : Multiset ℂ := {α}
  have hdeg : (reciprocalRootPoly R).natDegree ≤ m - 1 :=
    (natDegree_reciprocalRootPoly_le R).trans (by
      simp only [R, Multiset.card_singleton]
      omega)
  have ht1 : ‖reciprocalRootPowerSum R 1‖ ≤ C * B := by
    simp only [R, reciprocalRootPowerSum_one, Multiset.sum_singleton, hα_norm, le_rfl]
  have hgt : ((m - 1 : ℕ) : ℝ) * B < ‖(reciprocalRootPoly R).coeff 1‖ := by
    rw [coeff_one_reciprocalRootPoly, norm_neg]
    simp only [R, Multiset.sum_singleton, hα_norm]
    exact mul_lt_mul_of_pos_right hC hB
  exact ⟨reciprocalRootPoly R, reciprocalRootPowerSum R, coeff_zero_reciprocalRootPoly R, hdeg,
    reciprocalRootPowerSum_zero R,
    reciprocalRootPoly_mul_powerSeries_eq_neg_X_mul_derivative R, ht1, hgt⟩

/-- **Sharpness counterexample 2 (no finite prefix `1 ≤ n ≤ N` suffices)**: bounding power sums
only for `1 ≤ n ≤ N` with unrestricted `C ≥ 0` allows `B < ‖α‖` and `B < ‖R.sum‖`. -/
theorem exists_finite_prefix_powerSum_bound_gt (N : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ (R : Multiset ℂ) (C : ℝ),
      0 ≤ C ∧
        R.card = 1 ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N → ‖reciprocalRootPowerSum R n‖ ≤ C * B ^ n) ∧
        (∃ α ∈ R, B < ‖α‖) ∧
        B < ‖R.sum‖ := by
  let α : ℂ := ((2 * B : ℝ) : ℂ)
  let R : Multiset ℂ := {α}
  let C : ℝ := (2 : ℝ) ^ N
  have h2B : 0 ≤ 2 * B := by linarith
  have hα_norm : ‖α‖ = 2 * B := by
    dsimp only [α]
    rw [Complex.norm_real, Real.norm_of_nonneg h2B]
  refine ⟨R, C, by positivity, rfl, ?_, ⟨α, Multiset.mem_singleton_self α, by linarith⟩, ?_⟩
  · intro n hn1 hnN
    rw [reciprocalRootPowerSum_of_ne_zero R (Nat.one_le_iff_ne_zero.mp hn1)]
    simp only [R, Multiset.map_singleton, Multiset.sum_singleton, norm_pow, hα_norm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnN) (pow_nonneg hB.le n)
  · simp only [R, Multiset.sum_singleton, hα_norm]
    linarith

/-- **Sharpness counterexample 3 (necessity of `c α ≠ 0`)**: zero weight allows bounded weighted
power sums while `B < ‖α‖`. -/
theorem exists_weightedPowerSum_zero_of_zero_weight {B : ℝ} (hB : 0 < B) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ) (α : ℂ),
      α ∈ S ∧
        (∀ n : ℕ, 1 ≤ n → ‖weightedPowerSum S c n‖ ≤ 0 * B ^ n) ∧
        B < ‖α‖ := by
  let α : ℂ := ((2 * B : ℝ) : ℂ)
  have h2B : 0 ≤ 2 * B := by linarith
  have hα_norm : ‖α‖ = 2 * B := by
    dsimp only [α]
    rw [Complex.norm_real, Real.norm_of_nonneg h2B]
  refine ⟨{α}, fun _ ↦ 0, α, Finset.mem_singleton_self α, ?_, ?_⟩
  · intro n hn
    simp [weightedPowerSum_of_ne_zero _ _ (Nat.one_le_iff_ne_zero.mp hn)]
  · rw [hα_norm]
    linarith

end MultiplicativeShiftSum
