module

public import Mathlib.NumberTheory.SelbergSieve

/-!
# Sieve Weights, Sifted Sums, Farey Mediants, Arc Sums, and Empirical Moments

This module develops the foundational definitions and structural API lemmas for combinatorial and
Selberg sieves, Farey fraction dissections, Hardy--Littlewood major and minor arc frequency sums,
Turán--Kubilius empirical moments, and finite large-sieve quadratic forms:

- **Combinatorial sieve weights**: `BoundingSieve.IsLowerMoebius` dual to Mathlib's
  `BoundingSieve.IsUpperMoebius`, positive-integer (`n ≥ 1`) and all-integer (`n : ℕ`)
  characterizations, splitting criteria separating `n = 1` from `n > 1`, and concrete
  satisfiability and non-tautology witnesses (`δ₁`, `1`, `0`, `-1`).
- **General filtered sifted sums and Selberg quadratic forms**: `Finset.siftedSum` (bridged to
  `BoundingSieve.siftedSum` via `BoundingSieve.siftedSum_eq_finset_siftedSum`),
  `Finset.selbergQuadForm`, and `Finset.selbergRecipSum`, with unfiltered indicator representations,
  linearity, boundary evaluations, and nonnegativity properties.
- **Farey fraction adjacency and mediants**: `Int.AreFareyNeighbors` (`q.1 * p.2 - p.1 * q.2 = 1`)
  and `Int.fareyMediant` (`p + q`), with decidability, irreflexivity, asymmetry, integer shift
  invariance, mediant adjacency preservation on both sides, and concrete witnesses.
- **Major-arc and minor-arc frequency sums**: `Finset.majorArcSum` and `Finset.minorArcSum` over
  arbitrary finite frequency sets `Finset Ω` into commutative additive monoids, with predicate
  negation duality, linearity, congruence, and tautological/contradictory boundary evaluations.
- **Turán--Kubilius empirical moments and large-sieve quadratic forms**: `Nat.empiricalSum`,
  `Nat.empiricalMean`, `Nat.empiricalVariance`, `Nat.exceptionalSet`,
  `Finset.largeSievePrimalForm`, and `Finset.largeSieveDualForm`, with centered zero-sum identity,
  constant-sequence evaluations, membership characterizations, and transpose symmetry
  `L*(Φ, c) = L(Φᵀ, c)`.

## Main declarations

- `BoundingSieve.IsLowerMoebius`, `BoundingSieve.isUpperMoebius_iff_one_le_and_sum_divisors_nonneg`,
  `BoundingSieve.isLowerMoebius_iff_le_one_and_sum_divisors_nonpos`
- `Finset.siftedSum`, `BoundingSieve.siftedSum_eq_finset_siftedSum`, `Finset.selbergQuadForm`,
  `Finset.selbergRecipSum`
- `Int.AreFareyNeighbors`, `Int.fareyMediant`, `Int.AreFareyNeighbors.left_fareyMediant`,
  `Int.AreFareyNeighbors.fareyMediant_right`
- `Finset.majorArcSum`, `Finset.minorArcSum`
- `Nat.empiricalSum`, `Nat.empiricalMean`, `Nat.empiricalVariance`, `Nat.exceptionalSet`
- `Finset.largeSievePrimalForm`, `Finset.largeSieveDualForm`
-/

@[expose] public section

namespace BoundingSieve

/-- A sequence $\mu^- : \mathbb{N} \to \mathbb{R}$ is a lower combinatorial sieve (lower Möbius)
weight if $\sum_{d \in \mathrm{divisors}(n)} \mu^-(d) \le \mathbf{1}_{n = 1}$ for every
$n \in \mathbb{N}$, dual to `BoundingSieve.IsUpperMoebius`. -/
def IsLowerMoebius (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0

/-- Unfolding characterization of `BoundingSieve.IsUpperMoebius`. -/
@[simp, grind =]
lemma isUpperMoebius_iff {muPlus : ℕ → ℝ} :
    IsUpperMoebius muPlus ↔ ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, muPlus d :=
  Iff.rfl

/-- Unfolding characterization of `BoundingSieve.IsLowerMoebius`. -/
@[simp, grind =]
lemma isLowerMoebius_iff {muMinus : ℕ → ℝ} :
    IsLowerMoebius muMinus ↔
      ∀ n : ℕ, ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then (1 : ℝ) else 0 :=
  Iff.rfl

/-- Equivalence of `BoundingSieve.IsUpperMoebius` with the positive-integer divisor-sum inequality
for all $n \ge 1$. -/
lemma isUpperMoebius_iff_forall_one_le {w : ℕ → ℝ} :
    IsUpperMoebius w ↔
      ∀ n : ℕ, 1 ≤ n → (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, w d := by
  rw [isUpperMoebius_iff]
  refine ⟨fun hw n _ ↦ hw n, fun hw n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hw n hn

/-- Equivalence of `BoundingSieve.IsLowerMoebius` with the positive-integer divisor-sum inequality
for all $n \ge 1$. -/
lemma isLowerMoebius_iff_forall_one_le {w : ℕ → ℝ} :
    IsLowerMoebius w ↔
      ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, w d ≤ if n = 1 then (1 : ℝ) else 0 := by
  rw [isLowerMoebius_iff]
  refine ⟨fun hw n _ ↦ hw n, fun hw n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hw n hn

/-- Pointwise divisor-sum lower bound for an upper combinatorial sieve weight. -/
lemma IsUpperMoebius.le_sum_divisors {w : ℕ → ℝ} (hw : IsUpperMoebius w) (n : ℕ) :
    (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, w d :=
  hw n

/-- Every upper combinatorial sieve weight satisfies $1 \le w(1)$. -/
lemma IsUpperMoebius.one_le_apply_one {w : ℕ → ℝ} (hw : IsUpperMoebius w) : 1 ≤ w 1 := by
  simpa using hw.le_sum_divisors 1

/-- Every upper combinatorial sieve weight has nonnegative divisor sums on integers $n > 1$. -/
lemma IsUpperMoebius.sum_divisors_nonneg_of_one_lt {w : ℕ → ℝ} (hw : IsUpperMoebius w) {n : ℕ}
    (hn : 1 < n) : 0 ≤ ∑ d ∈ n.divisors, w d := by
  simpa [hn.ne'] using hw.le_sum_divisors n

/-- Every upper combinatorial sieve weight has nonnegative divisor sums on all
$n \in \mathbb{N}$. -/
lemma IsUpperMoebius.sum_divisors_nonneg {w : ℕ → ℝ} (hw : IsUpperMoebius w) (n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, w d := by
  refine le_trans ?_ (hw.le_sum_divisors n)
  split_ifs <;> norm_num

/-- Constructor for `BoundingSieve.IsUpperMoebius` from $1 \le w(1)$ and nonnegativity of divisor
sums for $n > 1$. -/
lemma IsUpperMoebius.of_one_le_of_sum_divisors_nonneg {w : ℕ → ℝ} (hw1 : 1 ≤ w 1)
    (hwn : ∀ n : ℕ, 1 < n → 0 ≤ ∑ d ∈ n.divisors, w d) :
    IsUpperMoebius w := by
  rw [isUpperMoebius_iff_forall_one_le]
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simpa using hw1
  · simpa [hlt.ne'] using hwn n hlt

/-- Splitting characterization of upper combinatorial sieve weights into $1 \le w(1)$ and
$0 \le \sum_{d \mid n} w(d)$ for all $n > 1$. -/
theorem isUpperMoebius_iff_one_le_and_sum_divisors_nonneg {w : ℕ → ℝ} :
    IsUpperMoebius w ↔ 1 ≤ w 1 ∧ ∀ n : ℕ, 1 < n → 0 ≤ ∑ d ∈ n.divisors, w d :=
  ⟨fun hw ↦ ⟨hw.one_le_apply_one, fun _ hn ↦ hw.sum_divisors_nonneg_of_one_lt hn⟩,
    fun ⟨hw1, hwn⟩ ↦ IsUpperMoebius.of_one_le_of_sum_divisors_nonneg hw1 hwn⟩

/-- Pointwise divisor-sum upper bound for a lower combinatorial sieve weight. -/
lemma IsLowerMoebius.sum_divisors_le {w : ℕ → ℝ} (hw : IsLowerMoebius w) (n : ℕ) :
    ∑ d ∈ n.divisors, w d ≤ if n = 1 then (1 : ℝ) else 0 :=
  hw n

/-- Every lower combinatorial sieve weight satisfies $w(1) \le 1$. -/
lemma IsLowerMoebius.apply_one_le_one {w : ℕ → ℝ} (hw : IsLowerMoebius w) : w 1 ≤ 1 := by
  simpa using hw.sum_divisors_le 1

/-- Every lower combinatorial sieve weight has nonpositive divisor sums on integers $n > 1$. -/
lemma IsLowerMoebius.sum_divisors_nonpos_of_one_lt {w : ℕ → ℝ} (hw : IsLowerMoebius w) {n : ℕ}
    (hn : 1 < n) : ∑ d ∈ n.divisors, w d ≤ 0 := by
  simpa [hn.ne'] using hw.sum_divisors_le n

/-- Every lower combinatorial sieve weight satisfies $\sum_{d \mid n} w(d) \le 1$ for all
$n \in \mathbb{N}$. -/
lemma IsLowerMoebius.sum_divisors_le_one {w : ℕ → ℝ} (hw : IsLowerMoebius w) (n : ℕ) :
    ∑ d ∈ n.divisors, w d ≤ 1 := by
  refine (hw.sum_divisors_le n).trans ?_
  split_ifs <;> norm_num

/-- Constructor for `BoundingSieve.IsLowerMoebius` from $w(1) \le 1$ and nonpositivity of divisor
sums for $n > 1$. -/
lemma IsLowerMoebius.of_le_one_of_sum_divisors_nonpos {w : ℕ → ℝ} (hw1 : w 1 ≤ 1)
    (hwn : ∀ n : ℕ, 1 < n → ∑ d ∈ n.divisors, w d ≤ 0) :
    IsLowerMoebius w := by
  rw [isLowerMoebius_iff_forall_one_le]
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simpa using hw1
  · simpa [hlt.ne'] using hwn n hlt

/-- Splitting characterization of lower combinatorial sieve weights into $w(1) \le 1$ and
$\sum_{d \mid n} w(d) \le 0$ for all $n > 1$. -/
theorem isLowerMoebius_iff_le_one_and_sum_divisors_nonpos {w : ℕ → ℝ} :
    IsLowerMoebius w ↔ w 1 ≤ 1 ∧ ∀ n : ℕ, 1 < n → ∑ d ∈ n.divisors, w d ≤ 0 :=
  ⟨fun hw ↦ ⟨hw.apply_one_le_one, fun _ hn ↦ hw.sum_divisors_nonpos_of_one_lt hn⟩,
    fun ⟨hw1, hwn⟩ ↦ IsLowerMoebius.of_le_one_of_sum_divisors_nonpos hw1 hwn⟩

/-- The unit indicator sequence $\delta_1(d) = \mathbf{1}_{d = 1}$ is an upper combinatorial sieve
weight. -/
lemma isUpperMoebius_ite_one : IsUpperMoebius (fun d ↦ if d = 1 then (1 : ℝ) else 0) := by
  rw [isUpperMoebius_iff_forall_one_le]
  intro n hn
  split_ifs <;> simp [Nat.ne_of_gt hn]

/-- The constant sequence $d \mapsto 1$ is an upper combinatorial sieve weight. -/
lemma isUpperMoebius_const_one : IsUpperMoebius (fun _ ↦ (1 : ℝ)) :=
  IsUpperMoebius.of_one_le_of_sum_divisors_nonneg le_rfl
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one)

/-- Satisfiability witness for `BoundingSieve.IsUpperMoebius`. -/
lemma exists_isUpperMoebius : ∃ w : ℕ → ℝ, IsUpperMoebius w :=
  ⟨fun _ ↦ 1, isUpperMoebius_const_one⟩

/-- The identically zero sequence $d \mapsto 0$ is not an upper combinatorial sieve weight. -/
lemma not_isUpperMoebius_zero : ¬ IsUpperMoebius (fun _ ↦ (0 : ℝ)) :=
  fun hw ↦ by linarith [hw.one_le_apply_one]

/-- Non-tautology witness for `BoundingSieve.IsUpperMoebius`. -/
lemma exists_not_isUpperMoebius : ∃ w : ℕ → ℝ, ¬ IsUpperMoebius w :=
  ⟨fun _ ↦ 0, not_isUpperMoebius_zero⟩

/-- The identically zero sequence $d \mapsto 0$ is a lower combinatorial sieve weight. -/
lemma isLowerMoebius_zero : IsLowerMoebius (fun _ ↦ (0 : ℝ)) :=
  IsLowerMoebius.of_le_one_of_sum_divisors_nonpos zero_le_one (fun _ _ ↦ by simp)

/-- The constant sequence $d \mapsto -1$ is a lower combinatorial sieve weight. -/
lemma isLowerMoebius_const_neg_one : IsLowerMoebius (fun _ ↦ (-1 : ℝ)) :=
  IsLowerMoebius.of_le_one_of_sum_divisors_nonpos (by norm_num)
    (fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by norm_num)

/-- Satisfiability witness for `BoundingSieve.IsLowerMoebius`. -/
lemma exists_isLowerMoebius : ∃ w : ℕ → ℝ, IsLowerMoebius w :=
  ⟨fun _ ↦ -1, isLowerMoebius_const_neg_one⟩

/-- The constant sequence $d \mapsto 1$ is not a lower combinatorial sieve weight. -/
lemma not_isLowerMoebius_const_one : ¬ IsLowerMoebius (fun _ ↦ (1 : ℝ)) := fun hw ↦ by
  have h2 := hw.sum_divisors_nonpos_of_one_lt one_lt_two
  simp [Nat.prime_two.divisors] at h2
  linarith

/-- Non-tautology witness for `BoundingSieve.IsLowerMoebius`. -/
lemma exists_not_isLowerMoebius : ∃ w : ℕ → ℝ, ¬ IsLowerMoebius w :=
  ⟨fun _ ↦ 1, not_isLowerMoebius_const_one⟩

end BoundingSieve

namespace Finset

section SiftedSumAndSelbergForms

variable {ι : Type*}

/-- The filtered sifted sum $S(I, a, g) := \sum_{i \in I,\, g(i) = 1} a(i)$ associated to a finite
index set $I$, real weights $a : \iota \to \mathbb{R}$, and arithmetic valuation
$g : \iota \to \mathbb{N}$. -/
def siftedSum (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) : ℝ :=
  ∑ i ∈ I with g i = 1, a i

/-- Definitional unfolding of `Finset.siftedSum` as a filtered sum. -/
lemma siftedSum_def (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum a g = ∑ i ∈ I with g i = 1, a i :=
  rfl

/-- Over the empty index set, `Finset.siftedSum` vanishes. -/
@[simp, grind =]
lemma siftedSum_empty (a : ι → ℝ) (g : ι → ℕ) : (∅ : Finset ι).siftedSum a g = 0 := by
  simp [siftedSum_def]

/-- At the zero weight vector `0 : ι → ℝ`, `Finset.siftedSum` vanishes. -/
@[simp, grind =]
lemma siftedSum_zero (I : Finset ι) (g : ι → ℕ) : I.siftedSum 0 g = 0 := by
  simp [siftedSum_def]

/-- For a constant weight $i \mapsto c$, `Finset.siftedSum` equals the sifted cardinality times
$c$. -/
@[simp]
lemma siftedSum_const (I : Finset ι) (c : ℝ) (g : ι → ℕ) :
    I.siftedSum (fun _ ↦ c) g = #{i ∈ I | g i = 1} * c := by
  simp [siftedSum_def]

/-- For the unit weight $i \mapsto 1$, `Finset.siftedSum` equals the cardinality of the sifted
subset $\{i \in I : g(i) = 1\}$. -/
lemma siftedSum_one (I : Finset ι) (g : ι → ℕ) :
    I.siftedSum (fun _ ↦ 1) g = (#{i ∈ I | g i = 1} : ℝ) := by
  simp

/-- Unfiltered unit-indicator representation of `Finset.siftedSum`. -/
lemma siftedSum_eq_sum_mul_ite (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum a g = ∑ i ∈ I, a i * if g i = 1 then 1 else 0 := by
  rw [siftedSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Additivity of `Finset.siftedSum` in the weight function. -/
lemma siftedSum_add (I : Finset ι) (a b : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum (fun i ↦ a i + b i) g = I.siftedSum a g + I.siftedSum b g := by
  simp [siftedSum_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Finset.siftedSum` in the weight function. -/
lemma siftedSum_smul (I : Finset ι) (c : ℝ) (a : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum (fun i ↦ c * a i) g = c * I.siftedSum a g := by
  simp [siftedSum_def, ← Finset.mul_sum]

/-- Nonnegativity of `Finset.siftedSum` for nonnegative weights on $I$. -/
lemma siftedSum_nonneg (I : Finset ι) {a : ι → ℝ} (g : ι → ℕ) (ha : ∀ i ∈ I, 0 ≤ a i) :
    0 ≤ I.siftedSum a g :=
  Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_of_mem_filter i hi)

/-- Selberg's diagonalized quadratic form $Q(D, g, y) := \sum_{d \in D} g(d)\,y(d)^2$ over a finite
support $D$. -/
def selbergQuadForm (D : Finset ι) (g y : ι → ℝ) : ℝ :=
  ∑ d ∈ D, g d * y d ^ 2

/-- Definitional unfolding of `Finset.selbergQuadForm`. -/
lemma selbergQuadForm_def (D : Finset ι) (g y : ι → ℝ) :
    D.selbergQuadForm g y = ∑ d ∈ D, g d * y d ^ 2 :=
  rfl

/-- Over the empty support, `Finset.selbergQuadForm` vanishes. -/
@[simp, grind =]
lemma selbergQuadForm_empty (g y : ι → ℝ) : (∅ : Finset ι).selbergQuadForm g y = 0 := by
  simp [selbergQuadForm_def]

/-- At the zero coordinate vector `0 : ι → ℝ`, `Finset.selbergQuadForm` vanishes. -/
@[simp, grind =]
lemma selbergQuadForm_zero (D : Finset ι) (g : ι → ℝ) : D.selbergQuadForm g 0 = 0 := by
  simp [selbergQuadForm_def]

/-- At the zero weight function `0 : ι → ℝ`, `Finset.selbergQuadForm` vanishes. -/
@[simp, grind =]
lemma selbergQuadForm_zero_left (D : Finset ι) (y : ι → ℝ) : D.selbergQuadForm 0 y = 0 := by
  simp [selbergQuadForm_def]

/-- If $g(d) \ge 0$ for all $d \in D$, then `Finset.selbergQuadForm D g y` is nonnegative. -/
lemma selbergQuadForm_nonneg (D : Finset ι) {g : ι → ℝ} (y : ι → ℝ) (hg : ∀ d ∈ D, 0 ≤ g d) :
    0 ≤ D.selbergQuadForm g y :=
  Finset.sum_nonneg fun d hd ↦ mul_nonneg (hg d hd) (sq_nonneg (y d))

/-- Selberg's reciprocal sum $V(D, g) := \sum_{d \in D} g(d)^{-1}$ over a finite support $D$. -/
noncomputable def selbergRecipSum (D : Finset ι) (g : ι → ℝ) : ℝ :=
  ∑ d ∈ D, (g d)⁻¹

/-- Definitional unfolding of `Finset.selbergRecipSum`. -/
lemma selbergRecipSum_def (D : Finset ι) (g : ι → ℝ) :
    D.selbergRecipSum g = ∑ d ∈ D, (g d)⁻¹ :=
  rfl

/-- Over the empty support, `Finset.selbergRecipSum` vanishes. -/
@[simp, grind =]
lemma selbergRecipSum_empty (g : ι → ℝ) : (∅ : Finset ι).selbergRecipSum g = 0 := by
  simp [selbergRecipSum_def]

/-- At the zero weight function `0 : ι → ℝ`, `Finset.selbergRecipSum` vanishes. -/
@[simp, grind =]
lemma selbergRecipSum_zero (D : Finset ι) : D.selbergRecipSum 0 = 0 := by
  simp [selbergRecipSum_def]

/-- If $g(d) \ge 0$ for all $d \in D$, then `Finset.selbergRecipSum D g` is nonnegative. -/
lemma selbergRecipSum_nonneg (D : Finset ι) {g : ι → ℝ} (hg : ∀ d ∈ D, 0 ≤ g d) :
    0 ≤ D.selbergRecipSum g :=
  Finset.sum_nonneg fun d hd ↦ inv_nonneg.mpr (hg d hd)

end SiftedSumAndSelbergForms

end Finset

namespace BoundingSieve

/-- Bridge identifying `BoundingSieve.siftedSum` with `Finset.siftedSum` under the sifting valuation
$n \mapsto \gcd(P, n)$. -/
theorem siftedSum_eq_finset_siftedSum (s : BoundingSieve) :
    s.siftedSum = s.support.siftedSum s.weights (Nat.gcd s.prodPrimes) := by
  simp [BoundingSieve.siftedSum, Finset.siftedSum_def, Finset.sum_filter, Nat.Coprime]

end BoundingSieve

namespace Int

/-- Two integer pairs $p = (a, b)$ and $q = (a', b')$ in $\mathbb{Z} \times \mathbb{Z}$ are Farey
neighbors if their unimodular determinant satisfies $a' b - a b' = 1$. -/
def AreFareyNeighbors (p q : ℤ × ℤ) : Prop :=
  q.1 * p.2 - p.1 * q.2 = 1

/-- Unfolding characterization of `Int.AreFareyNeighbors`. -/
@[simp, grind =]
lemma areFareyNeighbors_iff {p q : ℤ × ℤ} :
    AreFareyNeighbors p q ↔ q.1 * p.2 - p.1 * q.2 = 1 :=
  Iff.rfl

/-- Decidability instance for `Int.AreFareyNeighbors`. -/
instance instDecidableAreFareyNeighbors (p q : ℤ × ℤ) : Decidable (AreFareyNeighbors p q) :=
  inferInstanceAs (Decidable (q.1 * p.2 - p.1 * q.2 = 1))

/-- Irreflexivity of `Int.AreFareyNeighbors`: no pair $p \in \mathbb{Z} \times \mathbb{Z}$ is a
Farey neighbor of itself. -/
lemma not_areFareyNeighbors_self (p : ℤ × ℤ) : ¬ AreFareyNeighbors p p := by
  rw [areFareyNeighbors_iff, mul_comm, sub_self]
  exact zero_ne_one

/-- Asymmetry of `Int.AreFareyNeighbors`: if $p$ and $q$ are Farey neighbors, then $q$ and $p$ are
not Farey neighbors. -/
lemma AreFareyNeighbors.not_symm {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) :
    ¬ AreFareyNeighbors q p := by
  rw [areFareyNeighbors_iff] at h ⊢
  omega

/-- Integer shift invariance: shifting both numerators by $k$ times their respective denominators
preserves `Int.AreFareyNeighbors`. -/
lemma areFareyNeighbors_add_mul_iff (p q : ℤ × ℤ) (k : ℤ) :
    AreFareyNeighbors (p.1 + k * p.2, p.2) (q.1 + k * q.2, q.2) ↔ AreFareyNeighbors p q := by
  simp only [areFareyNeighbors_iff,
    show (q.1 + k * q.2) * p.2 - (p.1 + k * p.2) * q.2 = q.1 * p.2 - p.1 * q.2 by ring]

/-- Concrete witness: $(0, 1)$ and $(1, 1)$ are Farey neighbors. -/
lemma areFareyNeighbors_zero_one_one_one : AreFareyNeighbors (0, 1) (1, 1) := by
  decide

/-- Concrete witness with distinct positive denominators: $(1, 3)$ and $(1, 2)$ are Farey
neighbors. -/
lemma areFareyNeighbors_one_three_one_two : AreFareyNeighbors (1, 3) (1, 2) := by
  decide

/-- Satisfiability witness for `Int.AreFareyNeighbors`. -/
lemma exists_areFareyNeighbors : ∃ p q : ℤ × ℤ, AreFareyNeighbors p q :=
  ⟨(0, 1), (1, 1), areFareyNeighbors_zero_one_one_one⟩

/-- Concrete witness: $(0, 1)$ and $(0, 1)$ are not Farey neighbors. -/
lemma not_areFareyNeighbors_zero_one_zero_one : ¬ AreFareyNeighbors (0, 1) (0, 1) := by
  decide

/-- Concrete non-tautology witness: $(1, 2)$ and $(1, 3)$ are not Farey neighbors. -/
lemma not_areFareyNeighbors_one_two_one_three : ¬ AreFareyNeighbors (1, 2) (1, 3) := by
  decide

/-- Non-tautology witness for `Int.AreFareyNeighbors`. -/
lemma exists_not_areFareyNeighbors : ∃ p q : ℤ × ℤ, ¬ AreFareyNeighbors p q :=
  ⟨(1, 2), (1, 3), not_areFareyNeighbors_one_two_one_three⟩

/-- The Farey mediant $(a + a', b + b') = p + q$ of two integer pairs
$p, q \in \mathbb{Z} \times \mathbb{Z}$. -/
def fareyMediant (p q : ℤ × ℤ) : ℤ × ℤ :=
  p + q

/-- Definitional unfolding of `Int.fareyMediant` as componentwise addition. -/
lemma fareyMediant_def (p q : ℤ × ℤ) : fareyMediant p q = p + q :=
  rfl

/-- Numerator (first component) of `Int.fareyMediant`. -/
@[simp, grind =]
lemma fareyMediant_fst (p q : ℤ × ℤ) : (fareyMediant p q).1 = p.1 + q.1 :=
  rfl

/-- Denominator (second component) of `Int.fareyMediant`. -/
@[simp, grind =]
lemma fareyMediant_snd (p q : ℤ × ℤ) : (fareyMediant p q).2 = p.2 + q.2 :=
  rfl

/-- Explicit pair evaluation of `Int.fareyMediant`. -/
lemma fareyMediant_mk (a b a' b' : ℤ) : fareyMediant (a, b) (a', b') = (a + a', b + b') :=
  rfl

/-- Positivity of the Farey mediant denominator when both input denominators are positive. -/
lemma fareyMediant_snd_pos {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) :
    0 < (fareyMediant p q).2 :=
  add_pos hp hq

/-- If $p$ and $q$ are Farey neighbors, then $p$ and `Int.fareyMediant p q` are Farey neighbors. -/
lemma AreFareyNeighbors.left_fareyMediant {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) :
    AreFareyNeighbors p (fareyMediant p q) := by
  simpa only [areFareyNeighbors_iff, fareyMediant_fst, fareyMediant_snd,
    show (p.1 + q.1) * p.2 - p.1 * (p.2 + q.2) = q.1 * p.2 - p.1 * q.2 by ring] using h

/-- If $p$ and $q$ are Farey neighbors, then `Int.fareyMediant p q` and $q$ are Farey neighbors. -/
lemma AreFareyNeighbors.fareyMediant_right {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) :
    AreFareyNeighbors (fareyMediant p q) q := by
  simpa only [areFareyNeighbors_iff, fareyMediant_fst, fareyMediant_snd,
    show q.1 * (p.2 + q.2) - (p.1 + q.1) * q.2 = q.1 * p.2 - p.1 * q.2 by ring] using h

end Int

namespace Finset

section MajorMinorArcs

variable {Ω : Type*}

/-- Filtered major-arc frequency sum $\sum_{\alpha \in S,\, P(\alpha)} F(\alpha)$ over a finite
frequency set $S \subseteq \Omega$ with respect to a decidable major-arc predicate $P$. -/
def majorArcSum {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) (P : Ω → Prop)
    [DecidablePred P] : M :=
  ∑ α ∈ S with P α, F α

/-- Complementary minor-arc frequency sum $\sum_{\alpha \in S,\, \neg P(\alpha)} F(\alpha)$ over a
finite frequency set $S \subseteq \Omega$ with respect to a decidable major-arc predicate $P$. -/
def minorArcSum {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) (P : Ω → Prop)
    [DecidablePred P] : M :=
  ∑ α ∈ S with ¬ P α, F α

/-- Definitional unfolding of `Finset.majorArcSum`. -/
lemma majorArcSum_def {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) (P : Ω → Prop)
    [DecidablePred P] : S.majorArcSum F P = ∑ α ∈ S with P α, F α :=
  rfl

/-- Definitional unfolding of `Finset.minorArcSum`. -/
lemma minorArcSum_def {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) (P : Ω → Prop)
    [DecidablePred P] : S.minorArcSum F P = ∑ α ∈ S with ¬ P α, F α :=
  rfl

/-- Negation duality: the minor-arc sum with respect to $P$ equals the major-arc sum with respect
to $\neg P$. -/
lemma minorArcSum_eq_majorArcSum_not {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M)
    (P : Ω → Prop) [DecidablePred P] :
    S.minorArcSum F P = S.majorArcSum F (fun α ↦ ¬ P α) :=
  rfl

/-- Over the empty frequency set, `Finset.majorArcSum` vanishes. -/
@[simp, grind =]
lemma majorArcSum_empty {M : Type*} [AddCommMonoid M] (F : Ω → M) (P : Ω → Prop)
    [DecidablePred P] : (∅ : Finset Ω).majorArcSum F P = 0 := by
  simp [majorArcSum_def]

/-- Over the empty frequency set, `Finset.minorArcSum` vanishes. -/
@[simp, grind =]
lemma minorArcSum_empty {M : Type*} [AddCommMonoid M] (F : Ω → M) (P : Ω → Prop)
    [DecidablePred P] : (∅ : Finset Ω).minorArcSum F P = 0 := by
  simp [minorArcSum_def]

/-- At the identically zero integrand, `Finset.majorArcSum` vanishes. -/
@[simp, grind =]
lemma majorArcSum_zero {M : Type*} [AddCommMonoid M] (S : Finset Ω) (P : Ω → Prop)
    [DecidablePred P] : S.majorArcSum (fun _ ↦ (0 : M)) P = 0 := by
  simp [majorArcSum_def]

/-- At the identically zero integrand, `Finset.minorArcSum` vanishes. -/
@[simp, grind =]
lemma minorArcSum_zero {M : Type*} [AddCommMonoid M] (S : Finset Ω) (P : Ω → Prop)
    [DecidablePred P] : S.minorArcSum (fun _ ↦ (0 : M)) P = 0 :=
  S.majorArcSum_zero _

/-- Additivity of `Finset.majorArcSum` in the integrand. -/
lemma majorArcSum_add {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F G : Ω → M) (P : Ω → Prop)
    [DecidablePred P] :
    S.majorArcSum (fun α ↦ F α + G α) P = S.majorArcSum F P + S.majorArcSum G P := by
  simp [majorArcSum_def, Finset.sum_add_distrib]

/-- Additivity of `Finset.minorArcSum` in the integrand. -/
lemma minorArcSum_add {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F G : Ω → M) (P : Ω → Prop)
    [DecidablePred P] :
    S.minorArcSum (fun α ↦ F α + G α) P = S.minorArcSum F P + S.minorArcSum G P :=
  S.majorArcSum_add F G _

/-- Scalar homogeneity of `Finset.majorArcSum` under a distributive scalar action. -/
lemma majorArcSum_smul {R M : Type*} [AddCommMonoid M] [DistribSMul R M] (S : Finset Ω) (c : R)
    (F : Ω → M) (P : Ω → Prop) [DecidablePred P] :
    S.majorArcSum (fun α ↦ c • F α) P = c • S.majorArcSum F P := by
  exact (map_sum (DistribSMul.toAddMonoidHom M c) F (S.filter P)).symm

/-- Scalar homogeneity of `Finset.minorArcSum` under a distributive scalar action. -/
lemma minorArcSum_smul {R M : Type*} [AddCommMonoid M] [DistribSMul R M] (S : Finset Ω) (c : R)
    (F : Ω → M) (P : Ω → Prop) [DecidablePred P] :
    S.minorArcSum (fun α ↦ c • F α) P = c • S.minorArcSum F P :=
  S.majorArcSum_smul c F _

/-- Congruence of `Finset.majorArcSum` across equal domains, equivalent predicates, and integrands
agreeing on the major arcs. -/
lemma majorArcSum_congr {M : Type*} [AddCommMonoid M] {S₁ S₂ : Finset Ω} {F G : Ω → M}
    {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q] (hS : S₁ = S₂)
    (hP : ∀ α ∈ S₂, P α ↔ Q α) (hFG : ∀ α ∈ S₂, P α → F α = G α) :
    S₁.majorArcSum F P = S₂.majorArcSum G Q := by
  subst hS
  refine Finset.sum_congr ?_ fun α hα ↦
    hFG α (Finset.mem_filter.mp hα).1 ((hP α (Finset.mem_filter.mp hα).1).mpr
      (Finset.mem_filter.mp hα).2)
  ext α
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact hP α

/-- Congruence of `Finset.minorArcSum` across equal domains, equivalent predicates, and integrands
agreeing on the minor arcs. -/
lemma minorArcSum_congr {M : Type*} [AddCommMonoid M] {S₁ S₂ : Finset Ω} {F G : Ω → M}
    {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q] (hS : S₁ = S₂)
    (hP : ∀ α ∈ S₂, P α ↔ Q α) (hFG : ∀ α ∈ S₂, ¬ P α → F α = G α) :
    S₁.minorArcSum F P = S₂.minorArcSum G Q :=
  majorArcSum_congr hS (fun α hα ↦ not_congr (hP α hα)) hFG

/-- When the major-arc predicate is identically `True`, `Finset.majorArcSum` equals the full sum
over $S$. -/
@[simp, grind =]
lemma majorArcSum_true {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) :
    S.majorArcSum F (fun _ ↦ True) = ∑ α ∈ S, F α := by
  simp [majorArcSum_def]

/-- When the major-arc predicate is identically `True`, `Finset.minorArcSum` vanishes. -/
@[simp, grind =]
lemma minorArcSum_true {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) :
    S.minorArcSum F (fun _ ↦ True) = 0 := by
  simp [minorArcSum_def]

/-- When the major-arc predicate is identically `False`, `Finset.majorArcSum` vanishes. -/
@[simp, grind =]
lemma majorArcSum_false {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) :
    S.majorArcSum F (fun _ ↦ False) = 0 := by
  simp [majorArcSum_def]

/-- When the major-arc predicate is identically `False`, `Finset.minorArcSum` equals the full sum
over $S$. -/
@[simp, grind =]
lemma minorArcSum_false {M : Type*} [AddCommMonoid M] (S : Finset Ω) (F : Ω → M) :
    S.minorArcSum F (fun _ ↦ False) = ∑ α ∈ S, F α := by
  simp [minorArcSum_def]

end MajorMinorArcs

end Finset

namespace Nat

/-- Empirical prefix sum $S_f(N) := \sum_{n=0}^{N-1} f(n)$ of a real sequence $f : \mathbb{N} \to
\mathbb{R}$ on `Finset.range N`. -/
def empiricalSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, f n

/-- Definitional unfolding of `Nat.empiricalSum`. -/
lemma empiricalSum_def (f : ℕ → ℝ) (N : ℕ) :
    empiricalSum f N = ∑ n ∈ Finset.range N, f n :=
  rfl

/-- At cutoff $N = 0$, `Nat.empiricalSum` vanishes. -/
@[simp, grind =]
lemma empiricalSum_zero (f : ℕ → ℝ) : empiricalSum f 0 = 0 := by
  simp [empiricalSum_def]

/-- Step recurrence for `Nat.empiricalSum` from $N$ to $N + 1$. -/
lemma empiricalSum_succ (f : ℕ → ℝ) (N : ℕ) :
    empiricalSum f (N + 1) = empiricalSum f N + f N := by
  simp [empiricalSum_def, Finset.sum_range_succ]

/-- For a constant sequence $n \mapsto c$, `Nat.empiricalSum` equals $N c$. -/
@[simp]
lemma empiricalSum_const (c : ℝ) (N : ℕ) : empiricalSum (fun _ ↦ c) N = N * c := by
  simp [empiricalSum_def]

/-- Additivity of `Nat.empiricalSum` in the sequence $f$. -/
lemma empiricalSum_add (f g : ℕ → ℝ) (N : ℕ) :
    empiricalSum (fun n ↦ f n + g n) N = empiricalSum f N + empiricalSum g N := by
  simp [empiricalSum_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Nat.empiricalSum`. -/
lemma empiricalSum_smul (c : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    empiricalSum (fun n ↦ c * f n) N = c * empiricalSum f N := by
  simp [empiricalSum_def, ← Finset.mul_sum]

/-- Empirical mean $\mu_f(N) := S_f(N) / N$ of a real sequence $f : \mathbb{N} \to \mathbb{R}$ on
`Finset.range N` (taking value $0$ at $N = 0$). -/
noncomputable def empiricalMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  empiricalSum f N / N

/-- Definitional unfolding of `Nat.empiricalMean`. -/
lemma empiricalMean_def (f : ℕ → ℝ) (N : ℕ) :
    empiricalMean f N = empiricalSum f N / N :=
  rfl

/-- At cutoff $N = 0$, `Nat.empiricalMean` vanishes. -/
@[simp, grind =]
lemma empiricalMean_zero (f : ℕ → ℝ) : empiricalMean f 0 = 0 := by
  simp [empiricalMean_def]

/-- Exact scaling identity $N \mu_f(N) = S_f(N)$ valid for every $N \in \mathbb{N}$ (including
$N = 0$). -/
lemma mul_empiricalMean_eq_empiricalSum (f : ℕ → ℝ) (N : ℕ) :
    (N : ℝ) * empiricalMean f N = empiricalSum f N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [empiricalMean_def]
    exact mul_div_cancel₀ (empiricalSum f N) (Nat.cast_ne_zero.mpr hN)

/-- For $N > 0$, the empirical mean of a constant sequence $n \mapsto c$ equals $c$. -/
@[simp]
lemma empiricalMean_const (c : ℝ) {N : ℕ} (hN : 0 < N) :
    empiricalMean (fun _ ↦ c) N = c := by
  rw [empiricalMean_def, empiricalSum_const, mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hN.ne')]

/-- The centered deviations $f(n) - \mu_f(N)$ sum to zero over `Finset.range N`. -/
lemma sum_sub_empiricalMean_eq_zero (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (f n - empiricalMean f N) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_empiricalMean_eq_empiricalSum, empiricalSum_def, sub_self]

/-- Centered empirical second moment (empirical variance sum)
$V_f(N) := \sum_{n=0}^{N-1} (f(n) - \mu_f(N))^2$ on `Finset.range N`. -/
noncomputable def empiricalVariance (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (f n - empiricalMean f N) ^ 2

/-- Definitional unfolding of `Nat.empiricalVariance`. -/
lemma empiricalVariance_def (f : ℕ → ℝ) (N : ℕ) :
    empiricalVariance f N = ∑ n ∈ Finset.range N, (f n - empiricalMean f N) ^ 2 :=
  rfl

/-- At cutoff $N = 0$, `Nat.empiricalVariance` vanishes. -/
@[simp, grind =]
lemma empiricalVariance_zero (f : ℕ → ℝ) : empiricalVariance f 0 = 0 := by
  simp [empiricalVariance_def]

/-- Nonnegativity of `Nat.empiricalVariance` for all $f$ and $N$. -/
lemma empiricalVariance_nonneg (f : ℕ → ℝ) (N : ℕ) : 0 ≤ empiricalVariance f N :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The empirical variance of a constant sequence vanishes for all $N \in \mathbb{N}$. -/
@[simp]
lemma empiricalVariance_const (c : ℝ) (N : ℕ) : empiricalVariance (fun _ ↦ c) N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact empiricalVariance_zero _
  · simp [empiricalVariance_def, empiricalMean_const c hN]

/-- Finite Turán--Kubilius exceptional set
$E_\delta(f, N, A) := \{n \in \{0, \dots, N - 1\} : \delta \le |f(n) - A|\}$. -/
noncomputable def exceptionalSet (f : ℕ → ℝ) (N : ℕ) (A δ : ℝ) : Finset ℕ :=
  (Finset.range N).filter (fun n ↦ δ ≤ |f n - A|)

/-- Definitional unfolding of `Nat.exceptionalSet`. -/
lemma exceptionalSet_def (f : ℕ → ℝ) (N : ℕ) (A δ : ℝ) :
    exceptionalSet f N A δ = (Finset.range N).filter (fun n ↦ δ ≤ |f n - A|) :=
  rfl

/-- At cutoff $N = 0$, `Nat.exceptionalSet` is empty. -/
@[simp, grind =]
lemma exceptionalSet_zero (f : ℕ → ℝ) (A δ : ℝ) : exceptionalSet f 0 A δ = ∅ := by
  simp [exceptionalSet_def]

/-- Membership characterization for `Nat.exceptionalSet`. -/
@[simp, grind =]
lemma mem_exceptionalSet_iff {f : ℕ → ℝ} {N : ℕ} {A δ : ℝ} {n : ℕ} :
    n ∈ exceptionalSet f N A δ ↔ n < N ∧ δ ≤ |f n - A| := by
  simp [exceptionalSet_def]

/-- Every element of `Nat.exceptionalSet f N A δ` lies in `Finset.range N`. -/
lemma exceptionalSet_subset_range (f : ℕ → ℝ) (N : ℕ) (A δ : ℝ) :
    exceptionalSet f N A δ ⊆ Finset.range N :=
  Finset.filter_subset _ _

end Nat

namespace Finset

section LargeSieveForms

variable {ι κ : Type*}

/-- Primal finite large-sieve quadratic form
$L(I, J, \Phi, a) := \sum_{i \in I} \bigl(\sum_{j \in J} a(j)\,\Phi(i, j)\bigr)^2$. -/
def largeSievePrimalForm (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (a : κ → ℝ) : ℝ :=
  ∑ i ∈ I, (∑ j ∈ J, a j * Φ i j) ^ 2

/-- Definitional unfolding of `Finset.largeSievePrimalForm`. -/
lemma largeSievePrimalForm_def (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (a : κ → ℝ) :
    largeSievePrimalForm I J Φ a = ∑ i ∈ I, (∑ j ∈ J, a j * Φ i j) ^ 2 :=
  rfl

/-- Dual finite large-sieve quadratic form
$L^*(I, J, \Phi, c) := \sum_{j \in J} \bigl(\sum_{i \in I} c(i)\,\Phi(i, j)\bigr)^2$. -/
def largeSieveDualForm (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ j ∈ J, (∑ i ∈ I, c i * Φ i j) ^ 2

/-- Definitional unfolding of `Finset.largeSieveDualForm`. -/
lemma largeSieveDualForm_def (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (c : ι → ℝ) :
    largeSieveDualForm I J Φ c = ∑ j ∈ J, (∑ i ∈ I, c i * Φ i j) ^ 2 :=
  rfl

/-- Transpose duality $L^*(I, J, \Phi, c) = L(J, I, \Phi^\top, c)$, where
$\Phi^\top(j, i) = \Phi(i, j)$ is `Function.swap Φ`. -/
lemma largeSieveDualForm_eq_largeSievePrimalForm_swap (I : Finset ι) (J : Finset κ)
    (Φ : ι → κ → ℝ) (c : ι → ℝ) :
    largeSieveDualForm I J Φ c = largeSievePrimalForm J I (Function.swap Φ) c :=
  rfl

/-- Over an empty outer index set $I = \emptyset$, `Finset.largeSievePrimalForm` vanishes. -/
@[simp, grind =]
lemma largeSievePrimalForm_empty_left (J : Finset κ) (Φ : ι → κ → ℝ) (a : κ → ℝ) :
    largeSievePrimalForm (∅ : Finset ι) J Φ a = 0 := by
  simp [largeSievePrimalForm_def]

/-- Over an empty inner index set $J = \emptyset$, `Finset.largeSievePrimalForm` vanishes. -/
@[simp, grind =]
lemma largeSievePrimalForm_empty_right (I : Finset ι) (Φ : ι → κ → ℝ) (a : κ → ℝ) :
    largeSievePrimalForm I (∅ : Finset κ) Φ a = 0 := by
  simp [largeSievePrimalForm_def]

/-- Over an empty inner index set $I = \emptyset$, `Finset.largeSieveDualForm` vanishes. -/
@[simp, grind =]
lemma largeSieveDualForm_empty_left (J : Finset κ) (Φ : ι → κ → ℝ) (c : ι → ℝ) :
    largeSieveDualForm (∅ : Finset ι) J Φ c = 0 := by
  simp [largeSieveDualForm_def]

/-- Over an empty outer index set $J = \emptyset$, `Finset.largeSieveDualForm` vanishes. -/
@[simp, grind =]
lemma largeSieveDualForm_empty_right (I : Finset ι) (Φ : ι → κ → ℝ) (c : ι → ℝ) :
    largeSieveDualForm I (∅ : Finset κ) Φ c = 0 := by
  simp [largeSieveDualForm_def]

/-- At the zero primal vector `0 : κ → ℝ`, `Finset.largeSievePrimalForm` vanishes. -/
@[simp, grind =]
lemma largeSievePrimalForm_zero (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) :
    largeSievePrimalForm I J Φ 0 = 0 := by
  simp [largeSievePrimalForm_def]

/-- At the zero dual vector `0 : ι → ℝ`, `Finset.largeSieveDualForm` vanishes. -/
@[simp, grind =]
lemma largeSieveDualForm_zero (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) :
    largeSieveDualForm I J Φ 0 = 0 :=
  largeSievePrimalForm_zero J I (Function.swap Φ)

/-- Nonnegativity of `Finset.largeSievePrimalForm`. -/
lemma largeSievePrimalForm_nonneg (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (a : κ → ℝ) :
    0 ≤ largeSievePrimalForm I J Φ a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `Finset.largeSieveDualForm`. -/
lemma largeSieveDualForm_nonneg (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (c : ι → ℝ) :
    0 ≤ largeSieveDualForm I J Φ c :=
  largeSievePrimalForm_nonneg J I (Function.swap Φ) c

end LargeSieveForms

end Finset
