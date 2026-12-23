module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.HasseStepanovEngine
public import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.MonicCharSeries
public import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.PowerRootAmplification
public import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.ShiftTupleReduction

/-!
# Weil Multiplicative Shift Sums and Burgess `2r`-th Moment Bounds

This headline module synthesizes the four leaf sub-pillars of
`PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum` to establish unconditional Weil
square-root cancellation for multiplicative character sums of rational and signed-product additive
shifts over a prime field `ZMod p`, together with the Burgess `2r`-th moment inequality (Iwaniec
and Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**, 2004, Section 12.4,
Lemma 12.8; Burgess, *Proc. London Math. Soc.* (3) **12**, 1962, 193–206, Lemmas 1–2; Davenport
and Erdős, *Publ. Math. Debrecen* **2**, 1952, 252–265; Weil, *Proc. Nat. Acad. Sci. U.S.A.*
**34**, 1948, 204–207; Stepanov, *Izv. Akad. Nauk SSSR Ser. Mat.* **33**, 1969, 1103–1147;
Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in Mathematics
**536**, 1976).

## Mathematical synthesis

1. **Extension-Field Trace Stepanov Bounds**:
   For a reduced multiplicative character `ψ : MulChar (ZMod p) ℂ` (`2 ≤ orderOf ψ`), finite shift
   support `S : Finset (ZMod p)`, and multiplicity function `e' : ZMod p → ℕ` whose shifted linear
   product is prime-power-free for all prime divisors of `orderOf ψ` over every extension
   `GaloisField p n` (`n ≥ 1`), applying `norm_sum_mulChar_eval_le_stepanov` to the norm-lifted
   character `normLiftMulChar ψ` yields
   `‖monicCharExtTrace ψ S e' n‖ ≤ stepanovCharConst (orderOf ψ) (∑ s ∈ S, e' s) * (√p) ^ n`
   (`norm_monicCharExtTrace_le_stepanov`).

2. **Reciprocal-Root Weil Riemann Hypothesis and General Signed-Product Shift Bound**:
   Combining the Galois-field logarithmic-derivative power-series identity
   `monicCharLPoly_mul_trace_powerSeries` with the complex-analytic singularity amplification engine
   `PowerRootAmplification` proves that every reciprocal root `α` of `monicCharLPoly ψ S e'`
   satisfies `‖α‖ ≤ √p` (`norm_mem_reciprocalRoots_monicCharLPoly_le_sqrt`), amplifying the coarse
   Stepanov constant down to the optimal degree factor `|S| - 1`. Reducing arbitrary `(χ, e)` via
   the exponent-GCD reduction `exists_reduced_shift_char` proves the unconditional signed-product
   bound `‖∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s‖ ≤ (|S| - 1) * √p` whenever
   `∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1` (`norm_sum_prod_mulChar_shift_le_weil`).

3. **Davenport–Erdős–Weil Rational and Conjugate Multiplicative Shift Bounds**:
   Defining the chapter-level character shift sums `multiplicativeShiftConjSum` and
   `multiplicativeShiftRatSum`, we prove the optimal `(2r - 1) * √p` bound for every non-degenerate
   shift pair `(h₁, h₂)` (`norm_sum_shiftConjTerm_le_weil`, `norm_sum_shiftRatTerm_le_weil`) and in
   particular whenever `h₁` is injective and disjoint from `h₂`, or when all `2r` shifts in
   `Fin.append h₁ h₂` are pairwise distinct (`norm_sum_mulChar_rat_shifts_le_weil`,
   `norm_sum_dirichletCharacter_rat_shifts_le_weil`).

4. **Iwaniec–Kowalski Lemma 12.8 — Burgess `2r`-th Moment Bounds**:
   Combining the diagonal combinatorial bound `sum_norm_pow_two_mul_le_diag_add_offdiag` with
   `norm_sum_shiftConjTerm_le_weil` on every off-diagonal pair yields both the sharp two-term
   Burgess moment bound
   `∑ x, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2r) ≤ (2r)! * p * |B|^r + (2r - 1) * |B|^(2r) * √p`
   (`sum_norm_pow_two_mul_le_burgess_moment`) and the unified `(2r)!`-constant form
   (`sum_norm_pow_two_mul_le_factorial_moment`) consumed directly by `BurgessPrimeBound`.

5. **Exact Jacobi–Legendre Evaluations, Concrete Witnesses, and Sharpness**:
   We prove the exact quadratic shift evaluation `∑ x : ZMod p, χ_p(x + a) χ_p(x + b) = -1` for
   distinct shifts `a ≠ b` over every odd prime `p`, construct explicit witnesses modulo `5` and
   `7`, and prove sharpness counterexamples showing failure of the `(2r - 1) * √p` bound both when
   `χ = 1` and on repeated diagonal shifts `h₁ = h₂`.
-/

@[expose] public section

open Finset Polynomial

namespace MultiplicativeShiftSum

/-! ### Section 1: Extension-Field Trace Stepanov Bounds -/

private lemma monic_prod_linear_shift_pow {K α : Type*} [CommRing K] (S : Finset α)
    (f : α → K) (e' : α → ℕ) :
    (∏ s ∈ S, (Polynomial.X + Polynomial.C (f s)) ^ e' s).Monic :=
  Polynomial.monic_prod_of_monic S _ fun s _ ↦ (Polynomial.monic_X_add_C (f s)).pow (e' s)

private lemma natDegree_prod_linear_shift_pow {K α : Type*} [Field K]
    (S : Finset α) (f : α → K) (e' : α → ℕ) :
    (∏ s ∈ S, (Polynomial.X + Polynomial.C (f s)) ^ e' s).natDegree = ∑ s ∈ S, e' s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmon_head : ((Polynomial.X + Polynomial.C (f a)) ^ e' a).Monic :=
      (Polynomial.monic_X_add_C (f a)).pow (e' a)
    have hmon_tail : (∏ s ∈ T, (Polynomial.X + Polynomial.C (f s)) ^ e' s).Monic :=
      monic_prod_linear_shift_pow T f e'
    rw [hmon_head.natDegree_mul hmon_tail, (Polynomial.monic_X_add_C (f a)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one, ih]

private lemma one_le_sum_exp_of_nontriv {p : ℕ} {ψ : MulChar (ZMod p) ℂ}
    {S : Finset (ZMod p)} {e' : ZMod p → ℕ} (h_nontriv : ∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1) :
    1 ≤ ∑ s ∈ S, e' s := by
  rcases h_nontriv with ⟨s₀, hs₀, hne⟩
  have he_ne : e' s₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hne
    exact hne rfl
  have he_pos : 1 ≤ e' s₀ := Nat.one_le_iff_ne_zero.mpr he_ne
  exact le_trans he_pos (Finset.single_le_sum (fun s _ ↦ Nat.zero_le (e' s)) hs₀)

private lemma sqrt_natCast_pow_eq (p n : ℕ) :
    Real.sqrt (((p ^ n : ℕ) : ℝ)) = Real.sqrt (p : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ih, pow_succ]

private lemma powerSeries_mk_neg (f : ℕ → ℂ) :
    PowerSeries.mk (fun k ↦ -f k) = -PowerSeries.mk f :=
  PowerSeries.ext fun k ↦ by simp

/-- **Extension-Field Trace Stepanov Bound (`norm_monicCharExtTrace_le_stepanov`)**:
Let `p` be prime and let `ψ : MulChar (ZMod p) ℂ` satisfy `2 ≤ orderOf ψ`. Suppose
`∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1` and the shifted linear product over `GaloisField p n` is not a `q`-th
power for any `n ≥ 1` and any prime `q ∣ orderOf (normLiftMulChar ψ)`. Then for every `n ≥ 1`,
`‖monicCharExtTrace ψ S e' n‖ ≤ stepanovCharConst (orderOf ψ) (∑ s ∈ S, e' s) * (√p) ^ n`. -/
theorem norm_monicCharExtTrace_le_stepanov {p : ℕ} [Fact p.Prime]
    {ψ : MulChar (ZMod p) ℂ} (hψ : 2 ≤ orderOf ψ) {S : Finset (ZMod p)} {e' : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1)
    (h_npow : ∀ (n : ℕ) [NeZero n] (q : ℕ),
      q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
        ¬ ∃ g : Polynomial (GaloisField p n),
          (∏ s ∈ S,
            (Polynomial.X +
              Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖monicCharExtTrace ψ S e' n‖ ≤
      stepanovCharConst (orderOf ψ) (∑ s ∈ S, e' s) * Real.sqrt (p : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ft : Fintype (GaloisField p (m + 1)) := Fintype.ofFinite (GaloisField p (m + 1))
  rw [monicCharExtTrace_pos ψ S e' (Nat.succ_ne_zero m)]
  set ι : ZMod p →+* GaloisField p (m + 1) := algebraMap (ZMod p) (GaloisField p (m + 1))
  set P_ext : Polynomial (GaloisField p (m + 1)) :=
    ∏ s ∈ S, (Polynomial.X + Polynomial.C (ι s)) ^ e' s
  have hsum_eq :
      (∑ x : GaloisField p (m + 1),
          ψ (Algebra.norm (ZMod p) (∏ s ∈ S, (x + ι s) ^ e' s))) =
        ∑ x : GaloisField p (m + 1), normLiftMulChar (n := m + 1) ψ (P_ext.eval x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [normLiftMulChar_def]
    refine congrArg (fun u ↦ ψ (Algebra.norm (ZMod p) u)) ?_
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun s _ ↦ by simp
  rw [hsum_eq]
  have hord_lift : orderOf (normLiftMulChar (n := m + 1) ψ) = orderOf ψ :=
    orderOf_normLiftMulChar ψ
  have hψ_lift : 2 ≤ orderOf (normLiftMulChar (n := m + 1) ψ) := by
    rw [hord_lift]
    exact hψ
  have hP_monic : P_ext.Monic := monic_prod_linear_shift_pow S ι e'
  have hP_deg_eq : P_ext.natDegree = ∑ s ∈ S, e' s := natDegree_prod_linear_shift_pow S ι e'
  have hP_deg_pos : 1 ≤ P_ext.natDegree := by
    rw [hP_deg_eq]
    exact one_le_sum_exp_of_nontriv h_nontriv
  have h_step := norm_sum_mulChar_eval_le_stepanov hψ_lift hP_monic hP_deg_pos
    (fun q hq hqdvd ↦ h_npow (m + 1) q hq hqdvd)
  have hcard : Fintype.card (GaloisField p (m + 1)) = p ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (m + 1) (Nat.succ_ne_zero m)
  rw [hord_lift, hP_deg_eq, hcard, sqrt_natCast_pow_eq p (m + 1)] at h_step
  exact h_step

/-- Coprime-degree specialization of `norm_monicCharExtTrace_le_stepanov`: whenever
`1 ≤ ∑ s ∈ S, e' s` and `Nat.Coprime (∑ s ∈ S, e' s) (orderOf ψ)`, prime-power-freeness holds
automatically over every extension field via `norm_sum_mulChar_eval_le_stepanov_of_coprime`. -/
theorem norm_monicCharExtTrace_le_stepanov_of_coprime {p : ℕ} [Fact p.Prime]
    {ψ : MulChar (ZMod p) ℂ} (hψ : 2 ≤ orderOf ψ) {S : Finset (ZMod p)} {e' : ZMod p → ℕ}
    (hdeg : 1 ≤ ∑ s ∈ S, e' s) (hcop : Nat.Coprime (∑ s ∈ S, e' s) (orderOf ψ))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖monicCharExtTrace ψ S e' n‖ ≤
      stepanovCharConst (orderOf ψ) (∑ s ∈ S, e' s) * Real.sqrt (p : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ft : Fintype (GaloisField p (m + 1)) := Fintype.ofFinite (GaloisField p (m + 1))
  rw [monicCharExtTrace_pos ψ S e' (Nat.succ_ne_zero m)]
  set ι : ZMod p →+* GaloisField p (m + 1) := algebraMap (ZMod p) (GaloisField p (m + 1))
  set P_ext : Polynomial (GaloisField p (m + 1)) :=
    ∏ s ∈ S, (Polynomial.X + Polynomial.C (ι s)) ^ e' s
  have hsum_eq :
      (∑ x : GaloisField p (m + 1),
          ψ (Algebra.norm (ZMod p) (∏ s ∈ S, (x + ι s) ^ e' s))) =
        ∑ x : GaloisField p (m + 1), normLiftMulChar (n := m + 1) ψ (P_ext.eval x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [normLiftMulChar_def]
    refine congrArg (fun u ↦ ψ (Algebra.norm (ZMod p) u)) ?_
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun s _ ↦ by simp
  rw [hsum_eq]
  have hord_lift : orderOf (normLiftMulChar (n := m + 1) ψ) = orderOf ψ :=
    orderOf_normLiftMulChar ψ
  have hψ_lift : 2 ≤ orderOf (normLiftMulChar (n := m + 1) ψ) := by
    rw [hord_lift]
    exact hψ
  have hP_monic : P_ext.Monic := monic_prod_linear_shift_pow S ι e'
  have hP_deg_eq : P_ext.natDegree = ∑ s ∈ S, e' s := natDegree_prod_linear_shift_pow S ι e'
  have hP_deg_pos : 1 ≤ P_ext.natDegree := by
    rw [hP_deg_eq]
    exact hdeg
  have hcop_lift : Nat.Coprime P_ext.natDegree (orderOf (normLiftMulChar (n := m + 1) ψ)) := by
    rw [hP_deg_eq, hord_lift]
    exact hcop
  have h_step := norm_sum_mulChar_eval_le_stepanov_of_coprime hψ_lift hP_monic hP_deg_pos hcop_lift
  have hcard : Fintype.card (GaloisField p (m + 1)) = p ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (m + 1) (Nat.succ_ne_zero m)
  rw [hord_lift, hP_deg_eq, hcard, sqrt_natCast_pow_eq p (m + 1)] at h_step
  exact h_step

/-! ### Section 2: Reciprocal-Root Weil Riemann Hypothesis and General Signed-Product Shift Bound -/

/-- Signed logarithmic-derivative power-series identity matching `PowerRootAmplification`:
multiplying `monicCharLPoly χ S e` by `PowerSeries.mk (fun k ↦ -monicCharExtTrace χ S e k)` yields
`-X * (monicCharLPoly χ S e)'`. -/
theorem monicCharLPoly_mul_neg_trace_powerSeries {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) :
    ((monicCharLPoly χ S e : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (fun k ↦ -monicCharExtTrace χ S e k) =
      -PowerSeries.X *
        ((Polynomial.derivative (monicCharLPoly χ S e) : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [powerSeries_mk_neg, mul_neg, monicCharLPoly_mul_trace_powerSeries χ h_nontriv, neg_mul]

/-- Exact trace-to-reciprocal-root identity: for every nontrivial shift datum `(χ, S, e)` and every
`n : ℕ`, `-monicCharExtTrace χ S e n` equals the `n`-th power sum of the reciprocal roots of
`monicCharLPoly χ S e`. -/
theorem neg_monicCharExtTrace_eq_reciprocalRootPowerSum {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) (n : ℕ) :
    -monicCharExtTrace χ S e n =
      reciprocalRootPowerSum (reciprocalRoots (monicCharLPoly χ S e)) n := by
  rcases h_nontriv with ⟨s₀, hs₀, hne⟩
  have hS : S.Nonempty := ⟨s₀, hs₀⟩
  have hP0 : (monicCharLPoly χ S e).coeff 0 = 1 := monicCharLPoly_coeff_zero χ hS e
  have ht0 : -monicCharExtTrace χ S e 0 = 0 := by rw [monicCharExtTrace_zero, neg_zero]
  exact eq_reciprocalRootPowerSum_of_logDeriv_eq hP0 ht0
    (monicCharLPoly_mul_neg_trace_powerSeries χ ⟨s₀, hs₀, hne⟩) n

/-- Lefschetz–Grothendieck trace expansion of `monicCharExtTrace χ S e n` as the negated `n`-th
reciprocal-root power sum of `monicCharLPoly χ S e`. -/
theorem monicCharExtTrace_eq_neg_reciprocalRootPowerSum {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) (n : ℕ) :
    monicCharExtTrace χ S e n =
      -reciprocalRootPowerSum (reciprocalRoots (monicCharLPoly χ S e)) n := by
  have h := neg_monicCharExtTrace_eq_reciprocalRootPowerSum χ h_nontriv n
  calc
    monicCharExtTrace χ S e n = -(-monicCharExtTrace χ S e n) := (neg_neg _).symm
    _ = -reciprocalRootPowerSum (reciprocalRoots (monicCharLPoly χ S e)) n := by rw [h]

private lemma norm_neg_monicCharExtTrace_le {p : ℕ} [Fact p.Prime]
    {ψ : MulChar (ZMod p) ℂ} (hψ : 2 ≤ orderOf ψ) {S : Finset (ZMod p)} {e' : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1)
    (h_npow : ∀ (n : ℕ) [NeZero n] (q : ℕ),
      q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
        ¬ ∃ g : Polynomial (GaloisField p n),
          (∏ s ∈ S,
            (Polynomial.X +
              Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q) :
    -monicCharExtTrace ψ S e' 0 = 0 ∧
      0 ≤ stepanovCharConst (orderOf ψ) (∑ s ∈ S, e' s) ∧
      0 < Real.sqrt (p : ℝ) ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖-monicCharExtTrace ψ S e' n‖ ≤
          stepanovCharConst (orderOf ψ) (∑ s ∈ S, e' s) * Real.sqrt (p : ℝ) ^ n := by
  refine ⟨by rw [monicCharExtTrace_zero, neg_zero],
    (stepanovCharConst_pos (orderOf ψ) (∑ s ∈ S, e' s)).le,
    Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos), fun n hn ↦ ?_⟩
  rw [norm_neg]
  exact norm_monicCharExtTrace_le_stepanov hψ h_nontriv h_npow hn

/-- **Weil Riemann Hypothesis for Reduced Character Shift `L`-Polynomials
(`norm_mem_reciprocalRoots_monicCharLPoly_le_sqrt`)**:
Every reciprocal root `α ∈ reciprocalRoots (monicCharLPoly ψ S e')` of a reduced character shift
polynomial satisfies `‖α‖ ≤ √p`. -/
theorem norm_mem_reciprocalRoots_monicCharLPoly_le_sqrt {p : ℕ} [Fact p.Prime]
    {ψ : MulChar (ZMod p) ℂ} (hψ : 2 ≤ orderOf ψ) {S : Finset (ZMod p)} {e' : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1)
    (h_npow : ∀ (n : ℕ) [NeZero n] (q : ℕ),
      q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
        ¬ ∃ g : Polynomial (GaloisField p n),
          (∏ s ∈ S,
            (Polynomial.X +
              Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q)
    {α : ℂ} (hα : α ∈ reciprocalRoots (monicCharLPoly ψ S e')) :
    ‖α‖ ≤ Real.sqrt (p : ℝ) := by
  rcases h_nontriv with ⟨s₀, hs₀, hne⟩
  obtain ⟨ht0, hC, hB, hbound⟩ := norm_neg_monicCharExtTrace_le hψ ⟨s₀, hs₀, hne⟩ h_npow
  exact norm_mem_reciprocalRoots_le_of_logDeriv_trace_bound
    (monicCharLPoly_coeff_zero ψ ⟨s₀, hs₀⟩ e') ht0
    (monicCharLPoly_mul_neg_trace_powerSeries ψ ⟨s₀, hs₀, hne⟩) hC hB hbound hα

/-- Binomial coefficient bound for reduced character `L`-polynomials: for every `k : ℕ`,
`‖(monicCharLPoly ψ S e').coeff k‖ ≤ ((|S| - 1).choose k) * (√p) ^ k`. -/
theorem norm_coeff_monicCharLPoly_le_choose_mul_sqrt_pow {p : ℕ} [Fact p.Prime]
    {ψ : MulChar (ZMod p) ℂ} (hψ : 2 ≤ orderOf ψ) {S : Finset (ZMod p)} {e' : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1)
    (h_npow : ∀ (n : ℕ) [NeZero n] (q : ℕ),
      q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
        ¬ ∃ g : Polynomial (GaloisField p n),
          (∏ s ∈ S,
            (Polynomial.X +
              Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q)
    (k : ℕ) :
    ‖(monicCharLPoly ψ S e').coeff k‖ ≤
      (Nat.choose (S.card - 1) k : ℝ) * Real.sqrt (p : ℝ) ^ k := by
  rcases h_nontriv with ⟨s₀, hs₀, hne⟩
  obtain ⟨ht0, hC, hB, hbound⟩ := norm_neg_monicCharExtTrace_le hψ ⟨s₀, hs₀, hne⟩ h_npow
  exact norm_coeff_le_choose_mul_pow_of_logDeriv_trace_bound
    (monicCharLPoly_coeff_zero ψ ⟨s₀, hs₀⟩ e')
    (monicCharLPoly_natDegree_le ψ ⟨s₀, hs₀⟩ e') ht0
    (monicCharLPoly_mul_neg_trace_powerSeries ψ ⟨s₀, hs₀, hne⟩) hC hB hbound k

/-- Amplified extension-trace Weil bound: once all reciprocal roots are bounded by `√p`, the coarse
Stepanov constant `stepanovCharConst` collapses to `|S| - 1` across every degree `n ≥ 1`. -/
theorem norm_monicCharExtTrace_le_card_sub_one_mul_sqrt_pow {p : ℕ} [Fact p.Prime]
    {ψ : MulChar (ZMod p) ℂ} (hψ : 2 ≤ orderOf ψ) {S : Finset (ZMod p)} {e' : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1)
    (h_npow : ∀ (n : ℕ) [NeZero n] (q : ℕ),
      q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
        ¬ ∃ g : Polynomial (GaloisField p n),
          (∏ s ∈ S,
            (Polynomial.X +
              Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖monicCharExtTrace ψ S e' n‖ ≤ ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ^ n := by
  rcases h_nontriv with ⟨s₀, hs₀, hne⟩
  have hS : S.Nonempty := ⟨s₀, hs₀⟩
  rw [monicCharExtTrace_eq_neg_reciprocalRootPowerSum ψ ⟨s₀, hs₀, hne⟩ n, norm_neg]
  have hroots : ∀ α ∈ reciprocalRoots (monicCharLPoly ψ S e'), ‖α‖ ≤ Real.sqrt (p : ℝ) :=
    fun _ hα ↦ norm_mem_reciprocalRoots_monicCharLPoly_le_sqrt hψ ⟨s₀, hs₀, hne⟩ h_npow hα
  have hpow := norm_reciprocalRootPowerSum_le_of_norm_le hroots hn
  have hcard : (reciprocalRoots (monicCharLPoly ψ S e')).card ≤ S.card - 1 := by
    rw [card_reciprocalRoots]
    exact monicCharLPoly_natDegree_le ψ hS e'
  have hpow_nonneg : (0 : ℝ) ≤ Real.sqrt (p : ℝ) ^ n := pow_nonneg (Real.sqrt_nonneg _) n
  exact hpow.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpow_nonneg)

/-- **General Signed-Product Multiplicative Shift Bound (`norm_sum_prod_mulChar_shift_le_weil`)**:
For EVERY prime `p`, EVERY multiplicative character `χ : MulChar (ZMod p) ℂ`, EVERY finite shift
set `S : Finset (ZMod p)`, and EVERY exponent function `e : ZMod p → ℕ` such that
`∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1`,
`‖∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s‖ ≤ (|S| - 1) * √p`. -/
theorem norm_sum_prod_mulChar_shift_le_weil {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) :
    ‖∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s‖ ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  obtain ⟨ψ, e', hψ2, hnontriv_ψ, hprod_eq, _, hppf⟩ :=
    exists_reduced_shift_char χ S e h_nontriv
  have hsum_eq :
      (∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s) = ∑ x : ZMod p, ∏ s ∈ S, ψ (x + s) ^ e' s :=
    Finset.sum_congr rfl fun x _ ↦ hprod_eq x
  rw [hsum_eq, ← monicCharLPoly_coeff_one ψ hnontriv_ψ]
  have hk1 := norm_coeff_monicCharLPoly_le_choose_mul_sqrt_pow hψ2 hnontriv_ψ hppf 1
  rwa [Nat.choose_one_right, pow_one] at hk1

/-- **Pure Polynomial Shift-Product Weil Bound (`norm_sum_fin_prod_mulChar_shift_le_weil`)**:
For any prime `p`, nonprincipal `χ ≠ 1` on `ZMod p`, `1 ≤ m`, and injective shift tuple
`h : Fin m → ZMod p`, `‖∑ x : ZMod p, ∏ i : Fin m, χ (x + h i)‖ ≤ (m - 1) * √p`. -/
theorem norm_sum_fin_prod_mulChar_shift_le_weil {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {h : Fin m → ZMod p} (h_inj : Function.Injective h) :
    ‖∑ x : ZMod p, ∏ i : Fin m, χ (x + h i)‖ ≤ ((m - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  set S : Finset (ZMod p) := Finset.univ.image h
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin]
  have hsum_eq :
      (∑ x : ZMod p, ∏ i : Fin m, χ (x + h i)) = ∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ (1 : ℕ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ heq ↦ h_inj heq]
    exact Finset.prod_congr rfl fun i _ ↦ (pow_one _).symm
  have hnontriv : ∃ s₀ ∈ S, χ ^ ((fun _ : ZMod p ↦ (1 : ℕ)) s₀) ≠ 1 := by
    refine ⟨h ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    simpa only [pow_one] using hχ
  rw [hsum_eq, ← hcard]
  exact norm_sum_prod_mulChar_shift_le_weil χ hnontriv

/-- `DirichletCharacter ℂ p` form of `norm_sum_fin_prod_mulChar_shift_le_weil`. -/
theorem norm_sum_fin_prod_dirichletCharacter_shift_le_weil {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {h : Fin m → ZMod p} (h_inj : Function.Injective h) :
    ‖∑ x : ZMod p, ∏ i : Fin m, χ (x + h i)‖ ≤ ((m - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
  norm_sum_fin_prod_mulChar_shift_le_weil (χ := (χ : MulChar (ZMod p) ℂ)) hχ hm h_inj

/-! ### Section 3: Davenport–Erdős–Weil Rational and Conjugate Multiplicative Shift Bounds -/

/-- Complete character sum of conjugate-product additive shifts
`∑ x : ZMod p, (∏ i, χ (x + h₁ i)) * (∏ j, star (χ (x + h₂ j)))` over a prime field `ZMod p`. -/
noncomputable def multiplicativeShiftConjSum {p r : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin r → ZMod p) : ℂ :=
  ∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x

/-- Definitional expansion of `multiplicativeShiftConjSum`. -/
theorem multiplicativeShiftConjSum_def {p r : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin r → ZMod p) :
    multiplicativeShiftConjSum χ h₁ h₂ = ∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x := rfl

/-- At `r = 0` shifts, `multiplicativeShiftConjSum χ h₁ h₂ = p`. -/
@[simp]
theorem multiplicativeShiftConjSum_zero_shifts {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin 0 → ZMod p) :
    multiplicativeShiftConjSum χ h₁ h₂ = (p : ℂ) := by
  rw [multiplicativeShiftConjSum_def]
  simp [ZMod.card]

/-- Complete character sum of rational-function additive shifts
`∑ x : ZMod p, χ ((∏ i, (x + h₁ i)) / (∏ j, (x + h₂ j)))` over a prime field `ZMod p`. -/
noncomputable def multiplicativeShiftRatSum {p r : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin r → ZMod p) : ℂ :=
  ∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x

/-- Definitional expansion of `multiplicativeShiftRatSum`. -/
theorem multiplicativeShiftRatSum_def {p r : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin r → ZMod p) :
    multiplicativeShiftRatSum χ h₁ h₂ = ∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x := rfl

/-- At `r = 0` shifts, `multiplicativeShiftRatSum χ h₁ h₂ = p`. -/
@[simp]
theorem multiplicativeShiftRatSum_zero_shifts {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin 0 → ZMod p) :
    multiplicativeShiftRatSum χ h₁ h₂ = (p : ℂ) := by
  rw [multiplicativeShiftRatSum_def]
  simp [ZMod.card]

/-- Exact equality `multiplicativeShiftRatSum χ h₁ h₂ = multiplicativeShiftConjSum χ h₁ h₂` for all
characters `χ` and all shift tuples `h₁, h₂` over `ZMod p`. -/
theorem multiplicativeShiftRatSum_eq_multiplicativeShiftConjSum {p r : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin r → ZMod p) :
    multiplicativeShiftRatSum χ h₁ h₂ = multiplicativeShiftConjSum χ h₁ h₂ := by
  rw [multiplicativeShiftRatSum_def, multiplicativeShiftConjSum_def]
  exact sum_shiftRatTerm_eq_sum_shiftConjTerm χ h₁ h₂

/-- Exact evaluation of `multiplicativeShiftConjSum` on degenerate pairs for `χ ≠ 1`. -/
theorem multiplicativeShiftConjSum_of_degenerate {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (hdeg : isDegenerateShiftPair χ h₁ h₂) :
    multiplicativeShiftConjSum χ h₁ h₂ = ((p - (shiftSupport h₁ h₂).card : ℕ) : ℂ) := by
  rw [multiplicativeShiftConjSum_def]
  exact sum_shiftConjTerm_of_degenerate hχ hdeg

/-- Exact evaluation of `multiplicativeShiftRatSum` on degenerate pairs for `χ ≠ 1`. -/
theorem multiplicativeShiftRatSum_of_degenerate {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (hdeg : isDegenerateShiftPair χ h₁ h₂) :
    multiplicativeShiftRatSum χ h₁ h₂ = ((p - (shiftSupport h₁ h₂).card : ℕ) : ℂ) := by
  rw [multiplicativeShiftRatSum_eq_multiplicativeShiftConjSum]
  exact multiplicativeShiftConjSum_of_degenerate hχ hdeg

/-- Non-degeneracy of `(h₁, h₂)` forces `1 ≤ r` and `1 ≤ |shiftSupport h₁ h₂| ≤ 2 * r`. -/
theorem one_le_and_card_shiftSupport_of_not_degenerate {p r : ℕ}
    {χ : MulChar (ZMod p) ℂ} {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    1 ≤ r ∧ 1 ≤ (shiftSupport h₁ h₂).card ∧ (shiftSupport h₁ h₂).card ≤ 2 * r := by
  have hr : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact absurd (isDegenerateShiftPair_zero_shifts χ h₁ h₂) h_nondeg
    · exact Nat.one_le_iff_ne_zero.mpr hr0
  rw [isDegenerateShiftPair_def] at h_nondeg
  push Not at h_nondeg
  rcases h_nondeg with ⟨s, hs, _⟩
  exact ⟨hr, Finset.card_pos.mpr ⟨s, hs⟩, card_shiftSupport_le h₁ h₂⟩

/-- Support-refined Weil bound for non-degenerate conjugate shift sums:
`‖∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x‖ ≤ (|shiftSupport h₁ h₂| - 1) * √p`. -/
theorem norm_sum_shiftConjTerm_le_support_sub_one_sqrt {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    ‖∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x‖ ≤
      (((shiftSupport h₁ h₂).card - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  have hex : ∃ s ∈ shiftSupport h₁ h₂, χ ^ shiftSignedExp (orderOf χ) h₁ h₂ s ≠ 1 := by
    rw [isDegenerateShiftPair_def] at h_nondeg
    push Not at h_nondeg
    exact h_nondeg
  have hsum_eq :
      (∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x) =
        ∑ x : ZMod p, ∏ s ∈ shiftSupport h₁ h₂,
          χ (x + s) ^ shiftSignedExp (orderOf χ) h₁ h₂ s :=
    Finset.sum_congr rfl fun x _ ↦ shiftConjTerm_eq_prod_shiftSupport hχ h₁ h₂ x
  rw [hsum_eq]
  exact norm_sum_prod_mulChar_shift_le_weil χ hex

/-- Support-refined Weil bound for non-degenerate rational shift sums:
`‖∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x‖ ≤ (|shiftSupport h₁ h₂| - 1) * √p`. -/
theorem norm_sum_shiftRatTerm_le_support_sub_one_sqrt {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    ‖∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x‖ ≤
      (((shiftSupport h₁ h₂).card - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  rw [sum_shiftRatTerm_eq_sum_shiftConjTerm]
  exact norm_sum_shiftConjTerm_le_support_sub_one_sqrt hχ h_nondeg

/-- **Non-Degenerate Conjugate Shift Sum Weil Bound (`norm_sum_shiftConjTerm_le_weil`)**:
For any prime `p`, `χ ≠ 1` on `ZMod p`, and non-degenerate shift pair `(h₁, h₂)` of length `r`,
`‖∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x‖ ≤ (2r - 1) * √p`. -/
theorem norm_sum_shiftConjTerm_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    ‖∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  have hcard_le : (shiftSupport h₁ h₂).card - 1 ≤ 2 * r - 1 :=
    Nat.sub_le_sub_right (card_shiftSupport_le h₁ h₂) 1
  exact (norm_sum_shiftConjTerm_le_support_sub_one_sqrt hχ h_nondeg).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.sqrt_nonneg _))

/-- **Non-Degenerate Rational Shift Sum Weil Bound (`norm_sum_shiftRatTerm_le_weil`)**:
For any prime `p`, `χ ≠ 1` on `ZMod p`, and non-degenerate shift pair `(h₁, h₂)` of length `r`,
`‖∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x‖ ≤ (2r - 1) * √p`. -/
theorem norm_sum_shiftRatTerm_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    ‖∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  rw [sum_shiftRatTerm_eq_sum_shiftConjTerm]
  exact norm_sum_shiftConjTerm_le_weil hχ h_nondeg

/-- Wrapper form of `norm_sum_shiftConjTerm_le_weil` for `multiplicativeShiftConjSum`. -/
theorem norm_multiplicativeShiftConjSum_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    ‖multiplicativeShiftConjSum χ h₁ h₂‖ ≤ ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  rw [multiplicativeShiftConjSum_def]
  exact norm_sum_shiftConjTerm_le_weil hχ h_nondeg

/-- Wrapper form of `norm_sum_shiftRatTerm_le_weil` for `multiplicativeShiftRatSum`. -/
theorem norm_multiplicativeShiftRatSum_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ¬ isDegenerateShiftPair χ h₁ h₂) :
    ‖multiplicativeShiftRatSum χ h₁ h₂‖ ≤ ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  rw [multiplicativeShiftRatSum_def]
  exact norm_sum_shiftRatTerm_le_weil hχ h_nondeg

/-- Whenever `χ ≠ 1`, `1 ≤ r`, `h₁` is injective, and `h₁ i ≠ h₂ j` for all `i, j`, the pair
`(h₁, h₂)` is non-degenerate for `χ` (since `h₁ 0` has signed exponent `1`). -/
theorem not_isDegenerateShiftPair_of_disjoint_left {p r : ℕ}
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (h₁_inj : Function.Injective h₁)
    (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) :
    ¬ isDegenerateShiftPair χ h₁ h₂ := by
  rw [isDegenerateShiftPair_def]
  push Not
  let i₀ : Fin r := ⟨0, hr⟩
  refine ⟨h₁ i₀, mem_shiftSupport_left h₁ h₂ i₀, ?_⟩
  rw [shiftSignedExp_of_disjoint_left (orderOf χ) h₁_inj h_disj i₀, pow_one]
  exact hχ

/-- Pairwise distinctness of all `2r` shifts (`Function.Injective (Fin.append h₁ h₂)`) with `1 ≤ r`
and `χ ≠ 1` implies `¬ isDegenerateShiftPair χ h₁ h₂`. -/
theorem not_isDegenerateShiftPair_of_append_injective {p r : ℕ}
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (hinj : Function.Injective (Fin.append h₁ h₂)) :
    ¬ isDegenerateShiftPair χ h₁ h₂ := by
  have h₁_inj : Function.Injective h₁ := fun i₁ i₂ heq ↦ by
    have happ : Fin.append h₁ h₂ (Fin.castAdd r i₁) = Fin.append h₁ h₂ (Fin.castAdd r i₂) := by
      rw [Fin.append_left, Fin.append_left, heq]
    exact Fin.castAdd_injective r r (hinj happ)
  have h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j := fun i j heq ↦ by
    have happ : Fin.append h₁ h₂ (Fin.castAdd r i) = Fin.append h₁ h₂ (Fin.natAdd r j) := by
      rw [Fin.append_left, Fin.append_right, heq]
    have hidx := hinj happ
    have hval : (Fin.castAdd r i : ℕ) = (Fin.natAdd r j : ℕ) := congrArg Fin.val hidx
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  exact not_isDegenerateShiftPair_of_disjoint_left hχ hr h₁_inj h_disj

/-- **Davenport–Erdős–Weil Conjugate Multiplicative Shift Theorem
(`norm_sum_mulChar_conj_shifts_le_weil`)**:
For any prime `p`, `χ ≠ 1` on `ZMod p`, `1 ≤ r`, injective `h₁ : Fin r → ZMod p`, and
`h₂ : Fin r → ZMod p` disjoint from `h₁`,
`‖∑ x : ZMod p, (∏ i, χ (x + h₁ i)) * (∏ j, star (χ (x + h₂ j)))‖ ≤ (2r - 1) * √p`. -/
theorem norm_sum_mulChar_conj_shifts_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (h₁_inj : Function.Injective h₁)
    (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) :
    ‖∑ x : ZMod p, (∏ i : Fin r, χ (x + h₁ i)) * ∏ j : Fin r, star (χ (x + h₂ j))‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  have hsum :
      (∑ x : ZMod p, (∏ i : Fin r, χ (x + h₁ i)) * ∏ j : Fin r, star (χ (x + h₂ j))) =
        ∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x :=
    Finset.sum_congr rfl fun x _ ↦ (shiftConjTerm_def χ h₁ h₂ x).symm
  rw [hsum]
  exact norm_sum_shiftConjTerm_le_weil hχ
    (not_isDegenerateShiftPair_of_disjoint_left hχ hr h₁_inj h_disj)

/-- **Davenport–Erdős–Weil Rational Multiplicative Shift Theorem
(`norm_sum_mulChar_rat_shifts_le_weil`)**:
For any prime `p`, nonprincipal character `χ ≠ 1` on `ZMod p`, `1 ≤ r`, injective numerator shifts
`h₁ : Fin r → ZMod p`, and denominator shifts `h₂ : Fin r → ZMod p` satisfying `∀ i j, h₁ i ≠ h₂ j`,
`‖∑ x : ZMod p, χ ((∏ i, (x + h₁ i)) / (∏ j, (x + h₂ j)))‖ ≤ (2r - 1) * √p`. -/
theorem norm_sum_mulChar_rat_shifts_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (h₁_inj : Function.Injective h₁)
    (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) :
    ‖∑ x : ZMod p, χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  have hsum :
      (∑ x : ZMod p, χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))) =
        ∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x :=
    Finset.sum_congr rfl fun x _ ↦ (shiftRatTerm_def χ h₁ h₂ x).symm
  rw [hsum]
  exact norm_sum_shiftRatTerm_le_weil hχ
    (not_isDegenerateShiftPair_of_disjoint_left hχ hr h₁_inj h_disj)

/-- Pairwise-distinct `2r`-shift form of `norm_sum_mulChar_rat_shifts_le_weil`: whenever all `2r`
shifts in `Fin.append h₁ h₂` are distinct (`1 ≤ r`, `χ ≠ 1`), the rational character shift sum is at
most `(2r - 1) * √p`. -/
theorem norm_sum_mulChar_rat_shifts_of_append_injective_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (hinj : Function.Injective (Fin.append h₁ h₂)) :
    ‖∑ x : ZMod p, χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  have hsum :
      (∑ x : ZMod p, χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))) =
        ∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x :=
    Finset.sum_congr rfl fun x _ ↦ (shiftRatTerm_def χ h₁ h₂ x).symm
  rw [hsum]
  exact norm_sum_shiftRatTerm_le_weil hχ
    (not_isDegenerateShiftPair_of_append_injective hχ hr hinj)

/-- Wrapper corollary of `norm_sum_mulChar_rat_shifts_le_weil` for `multiplicativeShiftRatSum`. -/
theorem norm_multiplicativeShiftRatSum_of_disjoint_left_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (h₁_inj : Function.Injective h₁)
    (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) :
    ‖multiplicativeShiftRatSum χ h₁ h₂‖ ≤ ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
  norm_multiplicativeShiftRatSum_le_weil hχ
    (not_isDegenerateShiftPair_of_disjoint_left hχ hr h₁_inj h_disj)

/-- Wrapper corollary of `norm_sum_mulChar_rat_shifts_of_append_injective_le_weil` for
`multiplicativeShiftRatSum`. -/
theorem norm_multiplicativeShiftRatSum_of_append_injective_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (hinj : Function.Injective (Fin.append h₁ h₂)) :
    ‖multiplicativeShiftRatSum χ h₁ h₂‖ ≤ ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
  norm_multiplicativeShiftRatSum_le_weil hχ
    (not_isDegenerateShiftPair_of_append_injective hχ hr hinj)

/-- **Dirichlet Character Rational Multiplicative Shift Bound
(`norm_sum_dirichletCharacter_rat_shifts_le_weil`)**:
For any prime `p`, nonprincipal Dirichlet character `χ : DirichletCharacter ℂ p` (`χ ≠ 1`), `1 ≤ r`,
injective `h₁ : Fin r → ZMod p`, and `h₂ : Fin r → ZMod p` with `∀ i j, h₁ i ≠ h₂ j`,
`‖∑ x : ZMod p, χ ((∏ i, (x + h₁ i)) / (∏ j, (x + h₂ j)))‖ ≤ (2r - 1) * √p`. -/
theorem norm_sum_dirichletCharacter_rat_shifts_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (h₁_inj : Function.Injective h₁)
    (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) :
    ‖∑ x : ZMod p, χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
  norm_sum_mulChar_rat_shifts_le_weil (χ := (χ : MulChar (ZMod p) ℂ)) hχ hr h₁_inj h_disj

/-- Pairwise-distinct `2r`-shift `DirichletCharacter ℂ p` corollary. -/
theorem norm_sum_dirichletCharacter_rat_shifts_of_append_injective_le_weil {p r : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hr : 1 ≤ r)
    {h₁ h₂ : Fin r → ZMod p} (hinj : Function.Injective (Fin.append h₁ h₂)) :
    ‖∑ x : ZMod p, χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))‖ ≤
      ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
  norm_sum_mulChar_rat_shifts_of_append_injective_le_weil
    (χ := (χ : MulChar (ZMod p) ℂ)) hχ hr hinj

/-! ### Section 4: Iwaniec–Kowalski Lemma 12.8 — Burgess `2r`-th Moment Bounds -/

private lemma two_mul_sub_one_le_two_mul_factorial {r : ℕ} (hr : 1 ≤ r) :
    2 * r - 1 ≤ (2 * r).factorial := by
  have hpos : 2 ≤ 2 * r := by omega
  have hself : 2 * r ≤ (2 * r).factorial := Nat.self_le_factorial (2 * r)
  omega

/-- **Iwaniec–Kowalski Lemma 12.8 — Sharp Burgess `2r`-th Moment Bound
(`sum_norm_pow_two_mul_le_burgess_moment`)**:
For any prime `p`, nonprincipal character `χ ≠ 1` on `ZMod p`, finite shift set
`B_set : Finset (ZMod p)`, and integer `r ≥ 1`,
`∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r) ≤
  (2 * r)! * p * |B_set| ^ r + (2 * r - 1) * |B_set| ^ (2 * r) * √p`. -/
theorem sum_norm_pow_two_mul_le_burgess_moment {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (B_set : Finset (ZMod p)) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r)) ≤
      ((2 * r).factorial : ℝ) * (p : ℝ) * (B_set.card : ℝ) ^ r +
        ((2 * r - 1 : ℕ) : ℝ) * (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) := by
  have hr_pos : 1 ≤ 2 * r := by omega
  let P := (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set)) ×ˢ
    (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set))
  let scopedDec : ∀ h : (Fin r → ZMod p) × (Fin r → ZMod p),
      Decidable (isDegenerateShiftPair χ h.1 h.2) := fun _ ↦ Classical.dec _
  let ND := @Finset.filter _ (fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦
    ¬ isDegenerateShiftPair χ h.1 h.2) (fun h ↦ @instDecidableNot _ (scopedDec h)) P
  have hsplit := sum_norm_pow_two_mul_le_diag_add_offdiag hχ B_set r
  have hND_eq :
      (P.filter fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦
          ¬ isDegenerateShiftPair χ h.1 h.2) = ND := by
    ext h
    simp [ND]
  rw [hND_eq] at hsplit
  have hoff :
      (∑ h ∈ ND, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖) ≤
        ((2 * r - 1 : ℕ) : ℝ) * (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) := by
    have hterm :
        (∑ h ∈ ND, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖) ≤
          ∑ _h ∈ ND, ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
      Finset.sum_le_sum fun h hh ↦
        norm_sum_shiftConjTerm_le_weil hχ (Finset.mem_filter.mp hh).2
    have hcard_P : P.card = B_set.card ^ (2 * r) := by
      rw [Finset.card_product, Fintype.card_piFinset_const, ← pow_add, Nat.two_mul]
    have hcard_ND : ND.card ≤ B_set.card ^ (2 * r) :=
      (Finset.card_filter_le _ _).trans_eq hcard_P
    have hfactor_nonneg : (0 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
      have hsub_pos : (1 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * r - 1)
      have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
      nlinarith [hr_pos]
    calc
      (∑ h ∈ ND, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖) ≤
          ∑ _h ∈ ND, ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := hterm
      _ = (ND.card : ℝ) * (((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by simp
      _ ≤ ((B_set.card ^ (2 * r) : ℕ) : ℝ) * (((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ND) hfactor_nonneg
      _ = ((2 * r - 1 : ℕ) : ℝ) * (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) := by
        push_cast
        ring
  have hdiag_eq :
      (((2 * r).factorial * B_set.card ^ r * p : ℕ) : ℝ) =
        ((2 * r).factorial : ℝ) * (p : ℝ) * (B_set.card : ℝ) ^ r := by
    push_cast
    ring
  linarith

/-- **Unified Factorial-Constant Burgess `2r`-th Moment Bound
(`sum_norm_pow_two_mul_le_factorial_moment`)**:
Since `2r - 1 ≤ (2r)!` for `r ≥ 1`, we obtain the clean factored upper bound
`∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r) ≤
  (2 * r)! * (p * |B_set| ^ r + |B_set| ^ (2 * r) * √p)`. -/
theorem sum_norm_pow_two_mul_le_factorial_moment {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (B_set : Finset (ZMod p)) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r)) ≤
      ((2 * r).factorial : ℝ) *
        ((p : ℝ) * (B_set.card : ℝ) ^ r + (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)) := by
  have hmain := sum_norm_pow_two_mul_le_burgess_moment hχ B_set hr
  have hfac : ((2 * r - 1 : ℕ) : ℝ) ≤ ((2 * r).factorial : ℝ) := by
    exact_mod_cast two_mul_sub_one_le_two_mul_factorial hr
  have htail_nn : (0 : ℝ) ≤ (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hfac htail_nn
  linarith

/-- `DirichletCharacter ℂ p` form of `sum_norm_pow_two_mul_le_burgess_moment`. -/
theorem sum_norm_pow_two_mul_dirichletCharacter_le_burgess_moment {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (B_set : Finset (ZMod p)) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r)) ≤
      ((2 * r).factorial : ℝ) * (p : ℝ) * (B_set.card : ℝ) ^ r +
        ((2 * r - 1 : ℕ) : ℝ) * (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) :=
  sum_norm_pow_two_mul_le_burgess_moment (χ := (χ : MulChar (ZMod p) ℂ)) hχ B_set hr

/-- `DirichletCharacter ℂ p` form of `sum_norm_pow_two_mul_le_factorial_moment`. -/
theorem sum_norm_pow_two_mul_dirichletCharacter_le_factorial_moment {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (B_set : Finset (ZMod p)) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r)) ≤
      ((2 * r).factorial : ℝ) *
        ((p : ℝ) * (B_set.card : ℝ) ^ r + (B_set.card : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)) :=
  sum_norm_pow_two_mul_le_factorial_moment (χ := (χ : MulChar (ZMod p) ℂ)) hχ B_set hr

/-! ### Section 5: Exact Jacobi–Legendre Evaluations, Concrete Witnesses, and Sharpness -/

/-- **Exact Jacobi–Legendre Quadratic Shift Identity
(`sum_legendreComplexChar_mul_shift_eq_neg_one`)**:
For every odd prime `p` (`p ≠ 2`) and every pair of distinct shifts `a ≠ b` in `ZMod p`,
`∑ x : ZMod p, legendreComplexChar p (x + a) * legendreComplexChar p (x + b) = -1`. -/
theorem sum_legendreComplexChar_mul_shift_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b : ZMod p} (hab : a ≠ b) :
    ∑ x : ZMod p, legendreComplexChar p (x + a) * legendreComplexChar p (x + b) = -1 := by
  set χ := legendreComplexChar p
  have hχ_ne : χ ≠ 1 := legendreComplexChar_ne_one hp
  have hord : orderOf χ = 2 := orderOf_legendreComplexChar hp
  have hχ_sq : χ ^ 2 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one χ
  set c : ZMod p := a - b
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hab
  have hshift :
      (∑ x : ZMod p, χ (x + a) * χ (x + b)) = ∑ y : ZMod p, χ (y + c) * χ y := by
    rw [← Equiv.sum_comp (Equiv.addRight (-b))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine congrArg₂ (· * ·) (congrArg χ ?_) (congrArg χ ?_)
    · rw [Equiv.coe_addRight]
      dsimp [c]
      ring
    · rw [Equiv.coe_addRight]
      dsimp
      ring
  rw [hshift]
  rw [← Finset.add_sum_erase Finset.univ (fun y : ZMod p ↦ χ (y + c) * χ y) (Finset.mem_univ 0)]
  have h0 : χ (0 + c) * χ 0 = 0 := by rw [MulChar.map_zero, mul_zero]
  rw [h0, zero_add]
  have hterm : ∀ y ∈ Finset.univ.erase (0 : ZMod p), χ (y + c) * χ y = χ (1 + c * y⁻¹) := by
    intro y hy
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    have hy_unit : IsUnit y := isUnit_iff_ne_zero.mpr hy0
    have hinv : χ y⁻¹ = χ y := by
      have hmul_one : χ y * χ y = 1 := by
        have hsq_y : (χ ^ 2) y = (1 : MulChar (ZMod p) ℂ) y := congrArg (fun f ↦ f y) hχ_sq
        rw [χ.pow_apply' two_ne_zero, sq, MulChar.one_apply hy_unit] at hsq_y
        exact hsq_y
      have hmul_inv : χ y * χ y⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
      exact mul_left_cancel₀ (fun hzero ↦ by
        rw [hzero, zero_mul] at hmul_one
        exact zero_ne_one hmul_one) (hmul_inv.trans hmul_one.symm)
    rw [← hinv, ← map_mul, add_mul, mul_inv_cancel₀ hy0]
  rw [Finset.sum_congr rfl hterm]
  have hbij :
      (∑ y ∈ Finset.univ.erase (0 : ZMod p), χ (1 + c * y⁻¹)) =
        ∑ z ∈ Finset.univ.erase (1 : ZMod p), χ z := by
    refine Finset.sum_bij (fun y _ ↦ 1 + c * y⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy
      have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hcy : c * y⁻¹ = 0 := by linear_combination heq
      exact (mul_ne_zero hc_ne (inv_ne_zero hy0)) hcy
    · intro y₁ hy₁ y₂ hy₂ heq
      have hy₁0 : y₁ ≠ 0 := Finset.ne_of_mem_erase hy₁
      have hy₂0 : y₂ ≠ 0 := Finset.ne_of_mem_erase hy₂
      have hcy : c * y₁⁻¹ = c * y₂⁻¹ := by linear_combination heq
      exact inv_injective (mul_left_cancel₀ hc_ne hcy)
    · intro z hz
      have hz1 : z ≠ 1 := Finset.ne_of_mem_erase hz
      have hsub0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      refine ⟨c * (z - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hc_ne (inv_ne_zero hsub0),
        Finset.mem_univ _⟩, ?_⟩
      rw [mul_inv_rev, inv_inv, mul_comm (z - 1) c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc_ne,
        one_mul]
      ring
  rw [hbij]
  have htot : ∑ z : ZMod p, χ z = 0 := MulChar.sum_eq_zero_of_ne_one hχ_ne
  have herase := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (1 : ZMod p))
  rw [map_one] at herase
  linear_combination herase + htot

/-- Exact evaluation `multiplicativeShiftConjSum (legendreComplexChar p) ![a] ![b] = -1` for
distinct shifts `a ≠ b` over any odd prime `p`. -/
theorem multiplicativeShiftConjSum_legendre_singleton_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {a b : ZMod p} (hab : a ≠ b) :
    multiplicativeShiftConjSum (legendreComplexChar p) ![a] ![b] = -1 := by
  set χ := legendreComplexChar p
  have hχ_ne : χ ≠ 1 := legendreComplexChar_ne_one hp
  have hord : orderOf χ = 2 := orderOf_legendreComplexChar hp
  rw [multiplicativeShiftConjSum_def]
  have hcongr :
      (∑ x : ZMod p, shiftConjTerm χ ![a] ![b] x) = ∑ x : ZMod p, χ (x + a) * χ (x + b) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shiftConjTerm_def, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_zero, star_apply_eq_pow_orderOf_sub_one hχ_ne, hord]
    simp
  rw [hcongr]
  exact sum_legendreComplexChar_mul_shift_eq_neg_one hp hab

/-- Exact evaluation `multiplicativeShiftRatSum (legendreComplexChar p) ![a] ![b] = -1` for
distinct shifts `a ≠ b` over any odd prime `p`. -/
theorem multiplicativeShiftRatSum_legendre_singleton_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {a b : ZMod p} (hab : a ≠ b) :
    multiplicativeShiftRatSum (legendreComplexChar p) ![a] ![b] = -1 := by
  rw [multiplicativeShiftRatSum_eq_multiplicativeShiftConjSum]
  exact multiplicativeShiftConjSum_legendre_singleton_eq_neg_one hp hab

/-- Unconditional concrete witnesses modulo `5` for `multiplicativeShiftRatSum`,
`multiplicativeShiftConjSum`, `r = 2` four-shift Weil cancellation, and the `2r`-th moment bound at
`r = 2`. -/
theorem witness_multiplicativeShiftSum_mod_five :
    multiplicativeShiftRatSum (legendreComplexChar 5) ![(0 : ZMod 5)] ![1] = -1 ∧
      multiplicativeShiftConjSum (legendreComplexChar 5) ![(0 : ZMod 5)] ![1] = -1 ∧
      Function.Injective (Fin.append ![(0 : ZMod 5), 1] ![2, 3]) ∧
      ‖multiplicativeShiftRatSum (legendreComplexChar 5) ![(0 : ZMod 5), 1] ![2, 3]‖ ≤
        3 * Real.sqrt 5 ∧
      (∑ x : ZMod 5, ‖∑ b ∈ ({0, 1} : Finset (ZMod 5)), legendreComplexChar 5 (x + b)‖ ^ 4) ≤
        ((Nat.factorial 4 : ℕ) : ℝ) * (5 * (2 : ℝ) ^ 2 + (2 : ℝ) ^ 4 * Real.sqrt 5) := by
  have hp5 : (5 : ℕ) ≠ 2 := by decide
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have hχ5 : legendreComplexChar 5 ≠ 1 := legendreComplexChar_ne_one hp5
  have hinj5 : Function.Injective (Fin.append ![(0 : ZMod 5), 1] ![2, 3]) := by decide
  refine ⟨multiplicativeShiftRatSum_legendre_singleton_eq_neg_one hp5 h01,
    multiplicativeShiftConjSum_legendre_singleton_eq_neg_one hp5 h01, hinj5, ?_, ?_⟩
  · simpa using norm_multiplicativeShiftRatSum_of_append_injective_le_weil hχ5
      (by norm_num : 1 ≤ 2) hinj5
  · have hmom := sum_norm_pow_two_mul_le_factorial_moment hχ5 ({0, 1} : Finset (ZMod 5))
      (r := 2) (by norm_num)
    have hcard : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
    rw [hcard] at hmom
    simpa using hmom

/-- Unconditional concrete witnesses modulo `7` for `multiplicativeShiftRatSum`,
`multiplicativeShiftConjSum`, `r = 2` distinct rational shifts, and pure polynomial shift products
of degree `3`. -/
theorem witness_multiplicativeShiftSum_mod_seven :
    multiplicativeShiftRatSum (legendreComplexChar 7) ![(0 : ZMod 7)] ![1] = -1 ∧
      multiplicativeShiftConjSum (legendreComplexChar 7) ![(0 : ZMod 7)] ![1] = -1 ∧
      Function.Injective (Fin.append ![(0 : ZMod 7), 1] ![2, 4]) ∧
      ‖multiplicativeShiftRatSum (legendreComplexChar 7) ![(0 : ZMod 7), 1] ![2, 4]‖ ≤
        3 * Real.sqrt 7 ∧
      ‖∑ x : ZMod 7, ∏ i : Fin 3, legendreComplexChar 7 (x + ![(0 : ZMod 7), 1, 3] i)‖ ≤
        2 * Real.sqrt 7 := by
  have hp7 : (7 : ℕ) ≠ 2 := by decide
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have hχ7 : legendreComplexChar 7 ≠ 1 := legendreComplexChar_ne_one hp7
  have hinj7 : Function.Injective (Fin.append ![(0 : ZMod 7), 1] ![2, 4]) := by decide
  have hinj3 : Function.Injective ![(0 : ZMod 7), 1, 3] := by decide
  refine ⟨multiplicativeShiftRatSum_legendre_singleton_eq_neg_one hp7 h01,
    multiplicativeShiftConjSum_legendre_singleton_eq_neg_one hp7 h01, hinj7, ?_, ?_⟩
  · simpa using norm_multiplicativeShiftRatSum_of_append_injective_le_weil hχ7
      (by norm_num : 1 ≤ 2) hinj7
  · simpa using norm_sum_fin_prod_mulChar_shift_le_weil hχ7 (by norm_num : 1 ≤ 3) hinj3

/-- Concrete quartic character witness modulo `5`: there exists a character `χ : MulChar (ZMod 5) ℂ`
of exact order `4` satisfying `‖multiplicativeShiftRatSum χ ![0] ![1]‖ ≤ √5`. -/
theorem witness_quartic_rat_shift_mod_five :
    ∃ χ : MulChar (ZMod 5) ℂ,
      orderOf χ = 4 ∧
        Function.Injective (Fin.append ![(0 : ZMod 5)] ![1]) ∧
        ‖multiplicativeShiftRatSum χ ![(0 : ZMod 5)] ![1]‖ ≤ Real.sqrt 5 := by
  have hdvd : 4 ∣ Fintype.card (ZMod 5) - 1 := by decide
  obtain ⟨χ, hord⟩ := exists_mulChar_orderOf_eq (F := ZMod 5) (d := 4) (by norm_num) hdvd
  have hχ_ne : χ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hinj : Function.Injective (Fin.append ![(0 : ZMod 5)] ![1]) := by decide
  refine ⟨χ, hord, hinj, ?_⟩
  simpa using norm_multiplicativeShiftRatSum_of_append_injective_le_weil hχ_ne
    (by norm_num : 1 ≤ 1) hinj

/-- Exact evaluation of `multiplicativeShiftRatSum` for the principal character `χ = 1` when all
`2r` shifts in `Fin.append h₁ h₂` are pairwise distinct: each of the `2r` distinct poles/zeros
`-s` (`s ∈ shiftSupport h₁ h₂`) contributes `0` and the remaining `p - 2r` points contribute `1`. -/
theorem multiplicativeShiftRatSum_one_char_of_append_injective {p r : ℕ} [Fact p.Prime]
    {h₁ h₂ : Fin r → ZMod p} (hinj : Function.Injective (Fin.append h₁ h₂)) :
    multiplicativeShiftRatSum (1 : MulChar (ZMod p) ℂ) h₁ h₂ = ((p - 2 * r : ℕ) : ℂ) := by
  rw [multiplicativeShiftRatSum_eq_multiplicativeShiftConjSum, multiplicativeShiftConjSum_def]
  set N_bad : Finset (ZMod p) := (shiftSupport h₁ h₂).image Neg.neg
  have hbad_card : N_bad.card = 2 * r := by
    rw [Finset.card_image_of_injective _ neg_injective]
    exact card_shiftSupport_eq_two_mul_of_append_injective hinj
  have hterm_bad : ∀ x ∈ N_bad, shiftConjTerm (1 : MulChar (ZMod p) ℂ) h₁ h₂ x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rcases mem_shiftSupport_iff.mp hs with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact shiftConjTerm_neg_left _ h₁ h₂ i
    · exact shiftConjTerm_neg_right _ h₁ h₂ j
  have hterm_good : ∀ x ∈ Finset.univ \ N_bad,
      shiftConjTerm (1 : MulChar (ZMod p) ℂ) h₁ h₂ x = 1 := by
    intro x hx_sdiff
    have hx : x ∉ N_bad := (Finset.mem_sdiff.mp hx_sdiff).2
    rw [shiftConjTerm_def]
    have h1_unit : ∀ i : Fin r, IsUnit (x + h₁ i) := by
      intro i
      refine isUnit_iff_ne_zero.mpr fun hz ↦ hx ?_
      refine Finset.mem_image.mpr ⟨h₁ i, mem_shiftSupport_left h₁ h₂ i, ?_⟩
      linear_combination -hz
    have h2_unit : ∀ j : Fin r, IsUnit (x + h₂ j) := by
      intro j
      refine isUnit_iff_ne_zero.mpr fun hz ↦ hx ?_
      refine Finset.mem_image.mpr ⟨h₂ j, mem_shiftSupport_right h₁ h₂ j, ?_⟩
      linear_combination -hz
    have hp1 : (∏ i : Fin r, (1 : MulChar (ZMod p) ℂ) (x + h₁ i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ MulChar.one_apply (h1_unit i)
    have hp2 : (∏ j : Fin r, star ((1 : MulChar (ZMod p) ℂ) (x + h₂ j))) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by rw [MulChar.one_apply (h2_unit j), star_one]
    rw [hp1, hp2, mul_one]
  rw [← Finset.sum_sdiff (Finset.subset_univ N_bad), Finset.sum_eq_zero hterm_bad,
    Finset.sum_congr rfl hterm_good, Finset.sum_const, nsmul_one, add_zero,
    Finset.card_sdiff_of_subset (Finset.subset_univ N_bad), Finset.card_univ, ZMod.card,
    hbad_card]

/-- **Principal-Character Sharpness Theorem (`exists_prime_principal_rat_shifts_gt_weil`)**:
The hypothesis `χ ≠ 1` in `norm_sum_mulChar_rat_shifts_le_weil` is indispensable: for every `r ≥ 1`,
there exist a prime `p` (`Fact p.Prime`) and pairwise-distinct shifts `h₁, h₂ : Fin r → ZMod p`
such that `‖multiplicativeShiftRatSum 1 h₁ h₂‖ > (2r - 1) * √p`. -/
theorem exists_prime_principal_rat_shifts_gt_weil {r : ℕ} (hr : 1 ≤ r) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (h₁ h₂ : Fin r → ZMod p),
      Function.Injective (Fin.append h₁ h₂) ∧
        ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) <
          ‖@multiplicativeShiftRatSum p r hp (1 : MulChar (ZMod p) ℂ) h₁ h₂‖ := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((2 * r + 2) ^ 2)
  let hp : Fact p.Prime := ⟨hp_prime⟩
  let v : Fin (r + r) → ZMod p := fun k ↦ (k.val : ZMod p)
  let h₁ : Fin r → ZMod p := fun i ↦ v (Fin.castAdd r i)
  let h₂ : Fin r → ZMod p := fun j ↦ v (Fin.natAdd r j)
  have h2r_lt_p : 2 * r < p := by nlinarith
  have happ_eq_v : Fin.append h₁ h₂ = v :=
    funext fun k ↦ @Fin.addCases r r (fun k ↦ Fin.append h₁ h₂ k = v k)
      (fun i ↦ Fin.append_left h₁ h₂ i) (fun j ↦ Fin.append_right h₁ h₂ j) k
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ heq
    have hk₁_lt : k₁.val < p := lt_trans k₁.isLt (by omega)
    have hk₂_lt : k₂.val < p := lt_trans k₂.isLt (by omega)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hval
    exact Fin.ext hval
  have hinj : Function.Injective (Fin.append h₁ h₂) := by
    rw [happ_eq_v]
    exact hv_inj
  refine ⟨p, hp, h₁, h₂, hinj, ?_⟩
  rw [@multiplicativeShiftRatSum_one_char_of_append_injective p r hp h₁ h₂ hinj,
    Complex.norm_natCast]
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_ge : ((2 * r + 2 : ℕ) : ℝ) ≤ s := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast hp_ge
  have hp_eq : (p : ℝ) = s * s := (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
  have hsub_cast : ((p - 2 * r : ℕ) : ℝ) = s * s - ((2 * r : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2r_lt_p.le, hp_eq]
  have hsub_one : ((2 * r - 1 : ℕ) : ℝ) = ((2 * r : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_one]
  rw [hsub_cast, hsub_one]
  push_cast at hs_ge ⊢
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

/-- Diagonal evaluation `multiplicativeShiftRatSum χ h₁ h₁ = p - r` for `χ ≠ 1` and injective
shift tuple `h₁ : Fin r → ZMod p`. -/
theorem multiplicativeShiftRatSum_self_of_injective {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ : Fin r → ZMod p}
    (h₁_inj : Function.Injective h₁) :
    multiplicativeShiftRatSum χ h₁ h₁ = ((p - r : ℕ) : ℂ) := by
  rw [multiplicativeShiftRatSum_def]
  exact sum_shiftRatTerm_self_of_injective hχ h₁_inj

/-- **Diagonal Shift Sharpness Theorem (`exists_prime_diag_multiplicativeShiftRatSum_gt_weil`)**:
The disjointness / non-degeneracy hypothesis in `norm_sum_mulChar_rat_shifts_le_weil` is
indispensable: for every `r ≥ 1`, there exist a prime `p`, a nonprincipal `χ ≠ 1`, and an injective
tuple `h₁ : Fin r → ZMod p` such that `‖multiplicativeShiftRatSum χ h₁ h₁‖ > (2r - 1) * √p`. -/
theorem exists_prime_diag_multiplicativeShiftRatSum_gt_weil {r : ℕ} (hr : 1 ≤ r) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (χ : MulChar (ZMod p) ℂ) (h₁ : Fin r → ZMod p),
      χ ≠ 1 ∧ Function.Injective h₁ ∧
        ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) <
          ‖@multiplicativeShiftRatSum p r hp χ h₁ h₁‖ := by
  obtain ⟨p, hp, χ, h₁, hχ, h₁_inj, hgt⟩ := exists_prime_shiftRatTerm_diag_gt_weil hr
  refine ⟨p, hp, χ, h₁, hχ, h₁_inj, ?_⟩
  simpa only [multiplicativeShiftRatSum_def] using hgt

end MultiplicativeShiftSum
