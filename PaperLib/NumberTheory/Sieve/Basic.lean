module

public import PaperLib.NumberTheory.Sieve.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Sieve Bounds, Selberg Minimization, Farey Widths, Vaughan's Identity, and Duality

Building on `PaperLib.NumberTheory.Sieve.Defs`, this module proves the foundational theorems for
combinatorial and Selberg sieves, Farey mediants, Hardy--Littlewood arc partitions, Vaughan's
identities, Turán--Kubilius concentration, and bilinear large-sieve duality.

## Main declarations

- `BoundingSieve.sum_divisors_lambdaSquared`, `Finset.sum_mul_sum_divisors_le_siftedSum`,
  `Finset.siftedSum_le_sum_mul_sum_divisors`, `BoundingSieve.sum_le_siftedSum_of_lowerMoebius`
- `Finset.sum_mul_mul_sum_gcd_divisors_eq_selbergQuadForm`,
  `Finset.selbergQuadForm_eq_inv_add_sum_mul_sub_sq`,
  `Finset.inv_selbergRecipSum_le_selbergQuadForm`,
  `Finset.selbergQuadForm_eq_inv_selbergRecipSum_iff`
- `BoundingSieve.selbergSum`, `BoundingSieve.selbergWeight`,
  `BoundingSieve.mainSum_lambdaSquared_selbergWeight`, `BoundingSieve.abs_selbergWeight_le_one`,
  `BoundingSieve.siftedSum_le_div_selbergSum_add`
- `Int.AreFareyNeighbors.gcd_fareyMediant_eq_one`, `Int.AreFareyNeighbors.div_sub_div_eq`,
  `Int.AreFareyNeighbors.div_lt_fareyMediant_div`, `Int.AreFareyNeighbors.fareyMediant_div_lt_div`
- `Finset.sum_eq_majorArcSum_add_minorArcSum`,
  `Finset.norm_sum_sub_majorArcSum_le_minorArcSum_norm`
- `CommRing.vaughan_four_term_add_sub`, `CommRing.vaughan_three_term_add`,
  `ArithmeticFunction.vonMangoldt_eq_vaughan_three_term`,
  `ArithmeticFunction.vonMangoldt_eq_add_mul_moebius`
- `Nat.empiricalVariance_eq_sum_sq_sub_mul_empiricalMean_sq`,
  `Nat.sum_sub_sq_eq_empiricalVariance_add_mul_sq`, `Nat.mul_card_exceptionalSet_le_sum_sub_sq`,
  `Finset.forall_largeSievePrimalForm_le_iff_forall_largeSieveDualForm_le`
-/

@[expose] public section

namespace Nat

/-- In any linearly ordered commutative ring $R$, $\rho(1) = 1$ implies
$(\sum_{d \mid n} \rho(d))^2 \ge \mathbf{1}_{n = 1}$ for all $n \in \mathbb{N}$. -/
lemma ite_one_zero_le_sq_sum_divisors {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {ρ : ℕ → R} (hρ : ρ 1 = 1) (n : ℕ) :
    (if n = 1 then (1 : R) else 0) ≤ (∑ d ∈ n.divisors, ρ d) ^ 2 := by
  by_cases hn : n = 1 <;> simp [hn, hρ, sq_nonneg]

end Nat

namespace BoundingSieve

/-- Any sequence $w : \mathbb{N} \to \mathbb{R}$ whose divisor sum equals
$(\sum_{d \mid n} \rho(d))^2$ for $n \ge 1$ with $\rho(1) = 1$ satisfies `IsUpperMoebius`. -/
lemma IsUpperMoebius.of_sum_divisors_eq_sq {w ρ : ℕ → ℝ} (hρ : ρ 1 = 1)
    (hw : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, w d = (∑ d ∈ n.divisors, ρ d) ^ 2) :
    IsUpperMoebius w := by
  rw [isUpperMoebius_iff_forall_one_le]
  intro n hn; rw [hw n hn]; exact Nat.ite_one_zero_le_sq_sum_divisors hρ n

/-- Evaluation of `BoundingSieve.lambdaSquared` at $0$. -/
@[simp, grind =]
lemma lambdaSquared_zero (ρ : ℕ → ℝ) : lambdaSquared ρ 0 = 0 := by simp [lambdaSquared]

/-- Evaluation of `BoundingSieve.lambdaSquared` at $1$. -/
@[simp, grind =]
lemma lambdaSquared_one (ρ : ℕ → ℝ) : lambdaSquared ρ 1 = ρ 1 ^ 2 := by simp [lambdaSquared, sq]

/-- Filtered Cartesian-product representation of `BoundingSieve.lambdaSquared`. -/
lemma lambdaSquared_eq_sum_filter_product (ρ : ℕ → ℝ) (d : ℕ) :
    lambdaSquared ρ d =
      ∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p ↦ p.1.lcm p.2 = d), ρ p.1 * ρ p.2 := by
  rw [lambdaSquared, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
  by_cases h : d₁.lcm d₂ = d
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Divisor-sum square identity for `BoundingSieve.lambdaSquared` on $n \ge 1$. -/
theorem sum_divisors_lambdaSquared (ρ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, lambdaSquared ρ d = (∑ d ∈ n.divisors, ρ d) ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hmaps : ∀ p ∈ n.divisors ×ˢ n.divisors, p.1.lcm p.2 ∈ n.divisors := fun p hp ↦ by
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hp.1.1 hp.2.1, hn0⟩
  have hcongr : ∀ d ∈ n.divisors, lambdaSquared ρ d =
      ∑ p ∈ (n.divisors ×ˢ n.divisors).filter (fun p ↦ p.1.lcm p.2 = d), ρ p.1 * ρ p.2 := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hdn
    rw [lambdaSquared_eq_sum_filter_product]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨d₁, d₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
    exact ⟨fun ⟨⟨⟨hd₁, _⟩, ⟨hd₂, _⟩⟩, hlcm⟩ ↦
      ⟨⟨⟨hd₁.trans hdn, hn0⟩, ⟨hd₂.trans hdn, hn0⟩⟩, hlcm⟩,
      fun ⟨_, hlcm⟩ ↦ ⟨⟨⟨hlcm ▸ Nat.dvd_lcm_left d₁ d₂, hd0⟩,
        ⟨hlcm ▸ Nat.dvd_lcm_right d₁ d₂, hd0⟩⟩, hlcm⟩⟩
  rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to hmaps, sq,
    Finset.sum_mul_sum, ← Finset.sum_product']

/-- Lower combinatorial sieve bound on `s.siftedSum` in terms of `s.multSum`. -/
theorem sum_le_siftedSum_of_lowerMoebius (s : BoundingSieve) (muMinus : ℕ → ℝ)
    (h : IsLowerMoebius muMinus) :
    ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d ≤ s.siftedSum := by
  have heq : ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d =
      ∑ n ∈ s.support, s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
    calc ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d
        = ∑ n ∈ s.support, ∑ d ∈ s.prodPrimes.divisors,
            if d ∣ n then s.weights n * muMinus d else 0 := by
          rw [Finset.sum_comm]
          simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
      _ = ∑ n ∈ s.support, s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
          simp_rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          rw [← Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero (Nat.gcd_dvd_left _ _)]
          ext x; simp +contextual [Nat.dvd_gcd_iff]
  rw [heq, s.siftedSum_eq_sum_support_mul_ite]
  exact Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left (h.sum_divisors_le (Nat.gcd s.prodPrimes n)) (s.weights_nonneg n)

/-- Lower combinatorial sieve main-minus-error bound for `BoundingSieve`. -/
theorem mainSum_sub_errSum_le_siftedSum_of_lowerMoebius (s : BoundingSieve) (muMinus : ℕ → ℝ)
    (h : IsLowerMoebius muMinus) :
    s.totalMass * s.mainSum muMinus - s.errSum muMinus ≤ s.siftedSum := by
  refine le_trans ?_ (s.sum_le_siftedSum_of_lowerMoebius muMinus h)
  have hsplit : ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d =
      s.totalMass * s.mainSum muMinus + ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.rem d := by
    rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [BoundingSieve.rem]; ring
  rw [hsplit, BoundingSieve.errSum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  gcongr with d; rw [← abs_mul]; exact neg_abs_le (muMinus d * s.rem d)

end BoundingSieve

namespace Finset

section SiftedSumBounds

variable {ι : Type*}

/-- Lower combinatorial sieve inequality for `Finset.siftedSum`. -/
theorem sum_mul_sum_divisors_le_siftedSum (I : Finset ι) {a : ι → ℝ} (g : ι → ℕ) {w : ℕ → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hw : BoundingSieve.IsLowerMoebius w) :
    ∑ i ∈ I, a i * (∑ d ∈ (g i).divisors, w d) ≤ I.siftedSum a g := by
  rw [siftedSum_eq_sum_mul_ite]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hw.sum_divisors_le (g i)) (ha i hi)

/-- Upper combinatorial sieve inequality for `Finset.siftedSum`. -/
theorem siftedSum_le_sum_mul_sum_divisors (I : Finset ι) {a : ι → ℝ} (g : ι → ℕ) {w : ℕ → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hw : BoundingSieve.IsUpperMoebius w) :
    I.siftedSum a g ≤ ∑ i ∈ I, a i * (∑ d ∈ (g i).divisors, w d) := by
  rw [siftedSum_eq_sum_mul_ite]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hw.le_sum_divisors (g i)) (ha i hi)

/-- Transitive lower-to-upper combinatorial sieve inequality across `Finset.siftedSum`. -/
theorem sum_mul_sum_divisors_le_of_isLowerMoebius_of_isUpperMoebius (I : Finset ι) {a : ι → ℝ}
    (g : ι → ℕ) {w₁ w₂ : ℕ → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hw₁ : BoundingSieve.IsLowerMoebius w₁) (hw₂ : BoundingSieve.IsUpperMoebius w₂) :
    ∑ i ∈ I, a i * (∑ d ∈ (g i).divisors, w₁ d) ≤
      ∑ i ∈ I, a i * (∑ d ∈ (g i).divisors, w₂ d) :=
  (I.sum_mul_sum_divisors_le_siftedSum g ha hw₁).trans
    (I.siftedSum_le_sum_mul_sum_divisors g ha hw₂)

/-- Selberg squared-divisor-sum upper bound on `Finset.siftedSum` when $\rho(1) = 1$. -/
theorem siftedSum_le_sum_mul_sq_sum_divisors (I : Finset ι) {a : ι → ℝ} (g : ι → ℕ) {ρ : ℕ → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hρ : ρ 1 = 1) :
    I.siftedSum a g ≤ ∑ i ∈ I, a i * (∑ d ∈ (g i).divisors, ρ d) ^ 2 := by
  rw [siftedSum_eq_sum_mul_ite]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (Nat.ite_one_zero_le_sq_sum_divisors hρ (g i)) (ha i hi)

end SiftedSumBounds

section SelbergQuadraticMinimization

/-- Divisor-poset diagonalization of Selberg's bilinear form into `Finset.selbergQuadForm`. -/
theorem sum_mul_mul_sum_gcd_divisors_eq_selbergQuadForm (D : Finset ℕ) (g u : ℕ → ℝ)
    (hD : ∀ d ∈ D, 1 ≤ d) (hD_div : ∀ d ∈ D, d.divisors ⊆ D) :
    ∑ d₁ ∈ D, ∑ d₂ ∈ D, u d₁ * u d₂ * (∑ k ∈ (d₁.gcd d₂).divisors, g k) =
      D.selbergQuadForm g (fun k ↦ ∑ d ∈ D with k ∣ d, u d) := by
  have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      u d₁ * u d₂ * (∑ k ∈ (d₁.gcd d₂).divisors, g k) =
        ∑ k ∈ D, if k ∣ d₁ ∧ k ∣ d₂ then g k * (u d₁ * u d₂) else 0 := by
    intro d₁ hd₁ d₂ _
    have hd₁0 : d₁ ≠ 0 := by have := hD d₁ hd₁; omega
    have h_gcd0 : d₁.gcd d₂ ≠ 0 := Nat.gcd_ne_zero_left hd₁0
    have hfilter : (d₁.gcd d₂).divisors = D.filter (fun k ↦ k ∣ d₁ ∧ k ∣ d₂) := by
      ext k; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hk1, hk2⟩, _⟩ ↦ ⟨hD_div d₁ hd₁ (Nat.mem_divisors.mpr ⟨hk1, hd₁0⟩), hk1, hk2⟩,
        fun ⟨_, hk1, hk2⟩ ↦ ⟨⟨hk1, hk2⟩, h_gcd0⟩⟩
    rw [hfilter, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ hterm d₁ hd₁ d₂ hd₂,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, selbergQuadForm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
  by_cases h1 : k ∣ d₁ <;> by_cases h2 : k ∣ d₂ <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> ring

variable {ι : Type*}

private lemma nonempty_of_sum_eq_one {D : Finset ι} {y : ι → ℝ} (hy : ∑ d ∈ D, y d = 1) :
    D.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hD ↦ zero_ne_one ((hD ▸ Finset.sum_empty).symm.trans hy)

/-- Strict positivity of `Finset.selbergRecipSum` on a nonempty support with $g > 0$. -/
lemma selbergRecipSum_pos_of_nonempty {D : Finset ι} (hD : D.Nonempty) {g : ι → ℝ}
    (hg : ∀ d ∈ D, 0 < g d) : 0 < D.selbergRecipSum g := by
  rw [selbergRecipSum_def]; exact Finset.sum_pos (fun d hd ↦ inv_pos.mpr (hg d hd)) hD

/-- Positivity of `Finset.selbergRecipSum` when $g > 0$ on $D$ and $\sum_{d \in D} y(d) = 1$. -/
lemma selbergRecipSum_pos_of_sum_eq_one {D : Finset ι} {g y : ι → ℝ} (hg : ∀ d ∈ D, 0 < g d)
    (hy : ∑ d ∈ D, y d = 1) : 0 < D.selbergRecipSum g :=
  selbergRecipSum_pos_of_nonempty (nonempty_of_sum_eq_one hy) hg

/-- Selberg's completion-of-squares identity: if $g(d) > 0$ on $D$ and $\sum_{d \in D} y(d) = 1$,
$Q(D, g, y) = V^{-1} + \sum_{d \in D} g(d)\bigl(y(d) - (V g(d))^{-1}\bigr)^2$. -/
theorem selbergQuadForm_eq_inv_add_sum_mul_sub_sq (D : Finset ι) {g y : ι → ℝ}
    (hg : ∀ d ∈ D, 0 < g d) (hy : ∑ d ∈ D, y d = 1) :
    D.selbergQuadForm g y =
      (D.selbergRecipSum g)⁻¹ +
        ∑ d ∈ D, g d * (y d - (D.selbergRecipSum g * g d)⁻¹) ^ 2 := by
  set V := D.selbergRecipSum g
  have hVne : V ≠ 0 := (selbergRecipSum_pos_of_sum_eq_one hg hy).ne'
  have hcongr : ∑ d ∈ D, g d * (y d - (V * g d)⁻¹) ^ 2 =
      ∑ d ∈ D, (g d * y d ^ 2 - 2 * V⁻¹ * y d + (V⁻¹) ^ 2 * (g d)⁻¹) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hgd : g d ≠ 0 := (hg d hd).ne'
    rw [mul_inv]
    calc g d * (y d - V⁻¹ * (g d)⁻¹) ^ 2
        = g d * y d ^ 2 - 2 * V⁻¹ * (g d * (g d)⁻¹) * y d +
            (V⁻¹) ^ 2 * (g d * (g d)⁻¹) * (g d)⁻¹ := by ring
      _ = g d * y d ^ 2 - 2 * V⁻¹ * y d + (V⁻¹) ^ 2 * (g d)⁻¹ := by
          rw [mul_inv_cancel₀ hgd]; ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hy, ← selbergQuadForm_def, ← selbergRecipSum_def]
  have hVsq : (V⁻¹) ^ 2 * V = V⁻¹ := by field_simp
  rw [hVsq]; ring

/-- Optimal Selberg lower bound $V(D, g)^{-1} \le Q(D, g, y)$ under $g > 0$ and $\sum y = 1$. -/
theorem inv_selbergRecipSum_le_selbergQuadForm (D : Finset ι) {g y : ι → ℝ}
    (hg : ∀ d ∈ D, 0 < g d) (hy : ∑ d ∈ D, y d = 1) :
    (D.selbergRecipSum g)⁻¹ ≤ D.selbergQuadForm g y := by
  rw [D.selbergQuadForm_eq_inv_add_sum_mul_sub_sq hg hy]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun d hd ↦ mul_nonneg (hg d hd).le (sq_nonneg _))

/-- Normalization of the optimal Selberg vector $y(d) = (V(D, g)\,g(d))^{-1}$ on nonempty $D$. -/
theorem sum_eq_one_of_eq_inv_selbergRecipSum_mul {D : Finset ι} (hD : D.Nonempty) {g y : ι → ℝ}
    (hg : ∀ d ∈ D, 0 < g d) (hy : ∀ d ∈ D, y d = (D.selbergRecipSum g * g d)⁻¹) :
    ∑ d ∈ D, y d = 1 := by
  have hVne : D.selbergRecipSum g ≠ 0 := (selbergRecipSum_pos_of_nonempty hD hg).ne'
  have hcongr : ∑ d ∈ D, y d = ∑ d ∈ D, (D.selbergRecipSum g)⁻¹ * (g d)⁻¹ :=
    Finset.sum_congr rfl fun d hd ↦ by rw [hy d hd, mul_inv]
  rw [hcongr, ← Finset.mul_sum, ← selbergRecipSum_def]; exact inv_mul_cancel₀ hVne

/-- Attainment of the optimal value $V(D, g)^{-1}$ at $y(d) = (V(D, g)\,g(d))^{-1}$. -/
theorem selbergQuadForm_eq_inv_selbergRecipSum_of_eq (D : Finset ι) {g y : ι → ℝ}
    (hg : ∀ d ∈ D, 0 < g d) (hy : ∀ d ∈ D, y d = (D.selbergRecipSum g * g d)⁻¹) :
    D.selbergQuadForm g y = (D.selbergRecipSum g)⁻¹ := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  · rw [D.selbergQuadForm_eq_inv_add_sum_mul_sub_sq hg
      (sum_eq_one_of_eq_inv_selbergRecipSum_mul hD hg hy)]
    have hzero : ∑ d ∈ D, g d * (y d - (D.selbergRecipSum g * g d)⁻¹) ^ 2 = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by rw [hy d hd, sub_self, sq, mul_zero, mul_zero]
    rw [hzero, add_zero]

/-- Equality characterization in Selberg's optimal lower bound: under $g > 0$ on $D$ and
$\sum_{d \in D} y(d) = 1$, $Q(D, g, y) = V(D, g)^{-1}$ holds iff
$y(d) = (V(D, g)\,g(d))^{-1}$ on $D$. -/
theorem selbergQuadForm_eq_inv_selbergRecipSum_iff (D : Finset ι) {g y : ι → ℝ}
    (hg : ∀ d ∈ D, 0 < g d) (hy : ∑ d ∈ D, y d = 1) :
    D.selbergQuadForm g y = (D.selbergRecipSum g)⁻¹ ↔
      ∀ d ∈ D, y d = (D.selbergRecipSum g * g d)⁻¹ := by
  refine ⟨fun heq d hd ↦ ?_, D.selbergQuadForm_eq_inv_selbergRecipSum_of_eq hg⟩
  have hident := D.selbergQuadForm_eq_inv_add_sum_mul_sub_sq hg hy
  have hsum_zero : ∑ x ∈ D, g x * (y x - (D.selbergRecipSum g * g x)⁻¹) ^ 2 = 0 := by linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
    fun x hx ↦ mul_nonneg (hg x hx).le (sq_nonneg _)).mp hsum_zero d hd
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm_zero).resolve_left (hg d hd).ne'))

end SelbergQuadraticMinimization

end Finset

namespace ArithmeticFunction

open scoped Moebius

/-- Möbius orthogonality on divisor intervals of a squarefree integer $P$. -/
theorem sum_moebius_divisors_dvd_dvd {P l m : ℕ} (hP : Squarefree P) (hm : m ∈ P.divisors) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if m = l then (μ l : ℝ) else 0 := by
  rcases Nat.mem_divisors.mp hm with ⟨hmP, hP0⟩
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
  by_cases hlm : l ∣ m
  · have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
    let q := m / l
    have hmq : l * q = m := Nat.mul_div_cancel' hlm
    have hsub : P.divisors.filter (fun d ↦ l ∣ d ∧ d ∣ m) = q.divisors.image (l * ·) := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      exact ⟨fun ⟨_, hld, hdm⟩ ↦ ⟨d / l, ⟨(mul_dvd_mul_iff_left hl0).mp
        (by rwa [Nat.mul_div_cancel' hld, hmq]), fun hq0 ↦ hm0 (by rw [← hmq, hq0, mul_zero])⟩,
        Nat.mul_div_cancel' hld⟩, fun ⟨k, ⟨hk, _⟩, hlk⟩ ↦ hlk ▸
          ⟨⟨(hmq ▸ mul_dvd_mul_left l hk).trans hmP, hP0⟩, dvd_mul_right l k,
            hmq ▸ mul_dvd_mul_left l hk⟩⟩
    have hmul : ∀ k ∈ q.divisors, (μ (l * k) : ℝ) = (μ l : ℝ) * (μ k : ℝ) := fun k hk ↦ by
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime
        (Nat.squarefree_mul_iff.mp ((hP.squarefree_of_dvd hmP).squarefree_of_dvd
          (hmq ▸ mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)))).1
    rw [← Finset.sum_filter, hsub, Finset.sum_image fun a _ b _ hab ↦ mul_left_cancel₀ hl0 hab,
      Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hzeta : (∑ k ∈ q.divisors, (μ k : ℝ)) = if q = 1 then 1 else 0 := by
      have h1 : (∑ k ∈ q.divisors, μ k) = if q = 1 then 1 else 0 := by
        rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using
        congrArg (Int.cast (R := ℝ)) h1
    rw [hzeta, mul_ite, mul_one, mul_zero]
    simp [q, Nat.div_eq_iff_eq_mul_left (Nat.pos_of_ne_zero hl0) hlm]
  · rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hlm dvd_rfl))]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h
      · exact False.elim (hlm (h.1.trans h.2))
      · rfl

end ArithmeticFunction

namespace BoundingSieve

open scoped ArithmeticFunction.Moebius

/-- Truncated Selberg main-term denominator $S(z) := \sum_{l \mid P,\, l \le z} g(l)$. -/
noncomputable def selbergSum (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l

/-- Definitional unfolding of `BoundingSieve.selbergSum`. -/
lemma selbergSum_def (s : BoundingSieve) (z : ℕ) :
    s.selbergSum z = ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l := rfl

/-- At cutoff $z = 0$, `BoundingSieve.selbergSum` vanishes. -/
@[simp, grind =]
lemma selbergSum_zero (s : BoundingSieve) : s.selbergSum 0 = 0 := by
  rw [selbergSum_def]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  rcases Finset.mem_filter.mp hl with ⟨hlP, hl0⟩
  exact False.elim ((Nat.pos_of_mem_divisors hlP).ne' (Nat.eq_zero_of_le_zero hl0))

/-- Optimal cutoff-$z$ Selberg $\Lambda^2$-sieve weight $w_z(d)$. -/
noncomputable def selbergWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    ((μ d : ℝ) / (s.nu d * s.selbergSum z)) *
      ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m
  else 0

/-- Definitional unfolding of `BoundingSieve.selbergWeight`. -/
lemma selbergWeight_def (s : BoundingSieve) (z d : ℕ) :
    s.selbergWeight z d =
      if d ∣ s.prodPrimes then
        ((μ d : ℝ) / (s.nu d * s.selbergSum z)) *
          ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m
      else 0 := rfl

/-- For any `BoundingSieve` $s$ and cutoff $z \ge 1$, $1 \le s.\mathrm{selbergSum}\,z$. -/
theorem one_le_selbergSum (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ s.selbergSum z := by
  rw [← s.selbergTerms_isMultiplicative.map_one, selbergSum_def]
  exact Finset.single_le_sum
    (fun l hl ↦ (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
    (by simp [s.prodPrimes_ne_zero, hz])

/-- Normalization $w_z(1) = 1$ of `BoundingSieve.selbergWeight` for $z \ge 1$. -/
theorem selbergWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : s.selbergWeight z 1 = 1 := by
  simp only [selbergWeight_def, one_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, s.nu_mult.map_one, one_mul, one_div, true_and]
  exact inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz)).ne'

/-- Support cutoff property: `s.selbergWeight z d = 0` whenever $z < d$. -/
theorem selbergWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (h : z < d) :
    s.selbergWeight z d = 0 := by
  rw [selbergWeight_def]; split_ifs with hd
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm ↦ ?_)
    rcases Finset.mem_filter.mp hm with ⟨hmP, hdm, _⟩
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hmP) hdm; omega
  · rfl

/-- At divisor $d = 0$, `BoundingSieve.selbergWeight` vanishes. -/
@[simp, grind =]
lemma selbergWeight_zero_right (s : BoundingSieve) (z : ℕ) : s.selbergWeight z 0 = 0 := by
  simp [selbergWeight_def, s.prodPrimes_ne_zero]

/-- At cutoff $z = 0$, `BoundingSieve.selbergWeight` vanishes. -/
@[simp, grind =]
lemma selbergWeight_zero_left (s : BoundingSieve) (d : ℕ) : s.selbergWeight 0 d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact s.selbergWeight_zero_right 0
  · exact s.selbergWeight_eq_zero_of_lt hd

/-- Inner diagonalization identity for `BoundingSieve.selbergWeight` on divisors $l \mid P$. -/
theorem sum_divisors_ite_dvd_nu_mul_selbergWeight (s : BoundingSieve) (z : ℕ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * s.selbergWeight z d else 0) =
      if l ≤ z then (μ l : ℝ) * s.selbergTerms l / s.selbergSum z else 0 := by
  have hrew : ∀ d ∈ s.prodPrimes.divisors,
      (if l ∣ d then s.nu d * s.selbergWeight z d else 0) =
        ∑ m ∈ s.prodPrimes.divisors with m ≤ z,
          if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / s.selbergSum z else 0 :=
    fun d hd ↦ by
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      simp only [selbergWeight_def, hdP, ↓reduceIte]
      have hcancel : s.nu d * ((μ d : ℝ) / (s.nu d * s.selbergSum z)) =
          (μ d : ℝ) / s.selbergSum z := by field_simp
      rw [← mul_assoc, hcancel, Finset.mul_sum]
      by_cases hld : l ∣ d
      · simp only [hld, ↓reduceIte, true_and, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hdm : d ∣ m <;> by_cases hmz : m ≤ z <;>
          simp only [hdm, hmz, and_self, and_false, false_and, ↓reduceIte]; ring
      · simp [hld]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ ↦ m ≤ z),
      (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / s.selbergSum z else 0) =
      if m = l then (μ l : ℝ) * s.selbergTerms l / s.selbergSum z else 0 := fun m hm ↦ by
    have hfac : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / s.selbergSum z else 0) =
          (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.selbergTerms m / s.selbergSum z) :=
      fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul,
      ArithmeticFunction.sum_moebius_divisors_dvd_dvd s.prodPrimes_squarefree
        (Finset.mem_filter.mp hm).1]
    split_ifs with hml
    · subst hml; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp [hl]

/-- Exact evaluation `s.mainSum (lambdaSquared (s.selbergWeight z)) = (s.selbergSum z)⁻¹` for
$z \ge 1$. -/
theorem mainSum_lambdaSquared_selbergWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (s.selbergWeight z)) = (s.selbergSum z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * s.selbergWeight z d else 0) ^ 2 =
        if l ≤ z then s.selbergTerms l * ((s.selbergSum z) ^ 2)⁻¹ else 0 := fun l hl ↦ by
    rw [s.sum_divisors_ite_dvd_nu_mul_selbergWeight z hl]
    split_ifs with hlz
    · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hmu : (μ l : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP),
          Int.cast_one, one_pow]
      have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / s.selbergSum z) ^ 2
          = (s.selbergTerms l)⁻¹ * (1 * (s.selbergTerms l) ^ 2 / (s.selbergSum z) ^ 2) := by
            rw [div_pow, mul_pow, hmu]
        _ = s.selbergTerms l * ((s.selbergSum z) ^ 2)⁻¹ := by field_simp
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul, ← selbergSum_def]
  have hS : s.selbergSum z ≠ 0 := (lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz)).ne'
  field_simp

/-- Multiplicative factorization bound for `BoundingSieve.selbergTerms` on $d \mid P$. -/
theorem sum_filter_dvd_selbergTerms_le_nu_mul_selbergSum (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m) ≤
      s.nu d * s.selbergSum z := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  let Q := s.prodPrimes / d
  have hQd : d * Q = s.prodPrimes := Nat.mul_div_cancel' hd
  have hcop_P : d.Coprime Q := (Nat.squarefree_mul_iff.mp (hQd.symm ▸ s.prodPrimes_squarefree)).1
  have hsub : s.prodPrimes.divisors.filter (fun m : ℕ ↦ d ∣ m ∧ m ≤ z) =
      (Q.divisors.filter (fun r : ℕ ↦ d * r ≤ z)).image (d * ·) := by
    ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    exact ⟨fun ⟨⟨hmP, hP0⟩, hdm, hmz⟩ ↦ ⟨m / d, ⟨⟨(mul_dvd_mul_iff_left hd0).mp
      (by rwa [Nat.mul_div_cancel' hdm, hQd]), fun hr0 ↦ hP0 (by rw [← hQd, hr0, mul_zero])⟩,
      by rwa [Nat.mul_div_cancel' hdm]⟩, Nat.mul_div_cancel' hdm⟩, fun ⟨r, ⟨⟨hr, _⟩, hdr⟩, hrm⟩ ↦
        hrm ▸ ⟨⟨hQd ▸ mul_dvd_mul_left d hr, s.prodPrimes_ne_zero⟩, dvd_mul_right d r, hdr⟩⟩
  have hfac : (∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m) =
      s.selbergTerms d * ∑ r ∈ Q.divisors with d * r ≤ z, s.selbergTerms r := by
    rw [hsub, Finset.sum_image fun a _ b _ hab ↦ mul_left_cancel₀ hd0 hab, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ s.selbergTerms_isMultiplicative.map_mul_of_coprime
      (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes
        (hQd ▸ mul_dvd_mul_left d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)))).1
  rw [← inv_mul_le_iff₀ (s.nu_pos_of_dvd_prodPrimes hd), hfac, ← mul_assoc, mul_comm (s.nu d)⁻¹,
    ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd, ← Finset.sum_filter,
    Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
      ↑(d.divisors ×ˢ (Q.divisors.filter (fun r : ℕ ↦ d * r ≤ z))) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    have hgcd : ∀ {a b : ℕ}, a ∈ d.divisors → b ∈ Q.divisors.filter (fun r ↦ d * r ≤ z) →
        a = d.gcd (a * b) := fun ha hb ↦ by
      rw [(hcop_P.coprime_dvd_right
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)).symm.gcd_mul_right_cancel_right,
        Nat.gcd_eq_right (Nat.dvd_of_mem_divisors ha)]
    have hx1_eq : x.1 = y.1 := by rw [hgcd hx1 hx2, hgcd hy1 hy2, hxy]
    exact Prod.ext hx1_eq (mul_left_cancel₀ (Nat.pos_of_mem_divisors hx1).ne' (hx1_eq ▸ hxy))
  rw [Finset.sum_congr rfl fun x hx ↦ (s.selbergTerms_isMultiplicative.map_mul_of_coprime
    ((hcop_P.coprime_dvd_left
      (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1))).symm,
    ← Finset.sum_image hinj, selbergSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l hl _ ↦
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
  rcases Finset.mem_image.mp hl with ⟨⟨k, r⟩, hkr, rfl⟩
  rcases Finset.mem_product.mp hkr with ⟨hk, hr⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hQd ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hk)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1), s.prodPrimes_ne_zero⟩,
    (Nat.mul_le_mul_right r (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0)
      (Nat.dvd_of_mem_divisors hk))).trans (Finset.mem_filter.mp hr).2⟩

/-- Uniform bound $|w_z(d)| \le 1$ on `BoundingSieve.selbergWeight` for all $z, d$. -/
theorem abs_selbergWeight_le_one (s : BoundingSieve) (z d : ℕ) : |s.selbergWeight z d| ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rw [selbergWeight_def]
  split_ifs with hd
  · have hnu : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd
    have hS : 0 < s.selbergSum z :=
      lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum (Nat.one_le_iff_ne_zero.mpr hz0))
    have hsum_nn : 0 ≤ ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m :=
      Finset.sum_nonneg fun m hm ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hnu hS), abs_of_nonneg hsum_nn]
    have hmu : |(μ d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd),
        Int.cast_one]
    have hpart := s.sum_filter_dvd_selbergTerms_le_nu_mul_selbergSum z hd
    calc |(μ d : ℝ)| / (s.nu d * s.selbergSum z) *
          ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m
        ≤ 1 / (s.nu d * s.selbergSum z) * (s.nu d * s.selbergSum z) := by gcongr
      _ = 1 := one_div_mul_cancel (mul_pos hnu hS).ne'
  · simp

/-- Fundamental Selberg $\Lambda^2$-sieve upper bound for any `BoundingSieve` $s$ and $z \ge 1$. -/
theorem siftedSum_le_div_selbergSum_add (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / s.selbergSum z +
      ∑ d₁ ∈ s.prodPrimes.divisors with d₁ ≤ z,
        ∑ d₂ ∈ s.prodPrimes.divisors with d₂ ≤ z, |s.rem (d₁.lcm d₂)| := by
  have hmain := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (upperMoebius_lambdaSquared _ (s.selbergWeight_one hz))
  rw [s.mainSum_lambdaSquared_selbergWeight hz, ← div_eq_mul_inv] at hmain
  refine hmain.trans (add_le_add_right ?_ _)
  rw [BoundingSieve.errSum]
  have herr_term : ∀ d ∈ s.prodPrimes.divisors,
      |lambdaSquared (s.selbergWeight z) d| * |s.rem d| ≤
        ∑ d₁ ∈ s.prodPrimes.divisors with d₁ ≤ z,
          ∑ d₂ ∈ s.prodPrimes.divisors with d₂ ≤ z,
            if d = d₁.lcm d₂ then |s.rem (d₁.lcm d₂)| else 0 := fun d hd ↦ by
    have htri : |lambdaSquared (s.selbergWeight z) d| ≤ ∑ d₁ ∈ d.divisors,
        ∑ d₂ ∈ d.divisors, if d₁ ≤ z ∧ d₂ ≤ z ∧ d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
      rw [lambdaSquared]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_)
      by_cases hlcm : d = d₁.lcm d₂
      · by_cases h1 : d₁ ≤ z
        · by_cases h2 : d₂ ≤ z <;> simp only [hlcm, h1, h2, and_true, and_false, ↓reduceIte]
          · rw [abs_mul]
            nlinarith [s.abs_selbergWeight_le_one z d₁, s.abs_selbergWeight_le_one z d₂,
              abs_nonneg (s.selbergWeight z d₁)]
          · rw [s.selbergWeight_eq_zero_of_lt (not_le.mp h2), mul_zero, abs_zero]
        · simp only [hlcm, h1, false_and, ↓reduceIte]
          rw [s.selbergWeight_eq_zero_of_lt (not_le.mp h1), zero_mul, abs_zero]
      · simp [hlcm]
    refine (mul_le_mul_of_nonneg_right htri (abs_nonneg _)).trans ?_
    have hdP := Nat.mem_divisors.mp hd
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul,
      ← Nat.divisors_filter_dvd_of_dvd hdP.2 hdP.1, Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun d₁ _ ↦ ?_)
    by_cases hd₁ : d₁ ∣ d <;> by_cases h1z : d₁ ≤ z <;> simp only [hd₁, h1z, ↓reduceIte]
    · exact Finset.sum_congr rfl fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm
        · simp [Nat.dvd_lcm_right]
        · simp [hlcm]
    · exact Finset.sum_eq_zero fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm <;> simp [*]
    · exact (Finset.sum_eq_zero fun d₂ _ ↦ by
        by_cases hlcm : d = d₁.lcm d₂
        · exact False.elim (hd₁ (hlcm ▸ Nat.dvd_lcm_left d₁ d₂))
        · simp [hlcm]).symm
  refine (Finset.sum_le_sum herr_term).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₂ hd₂ ↦ Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors
    (d₁.lcm d₂) _ (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1), s.prodPrimes_ne_zero⟩)

end BoundingSieve

namespace Int.AreFareyNeighbors

/-- Left-pair Bézout coprimality for Farey neighbors $p$ and $q$. -/
lemma isCoprime_left {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) : IsCoprime p.1 p.2 := by
  refine ⟨-q.2, q.1, ?_⟩; rw [areFareyNeighbors_iff] at h; linear_combination h

/-- Left-pair greatest common divisor identity $\gcd(p_1, p_2) = 1$ for Farey neighbors. -/
lemma gcd_left_eq_one {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) : p.1.gcd p.2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp h.isCoprime_left

/-- Right-pair Bézout coprimality for Farey neighbors $p$ and $q$. -/
lemma isCoprime_right {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) : IsCoprime q.1 q.2 := by
  refine ⟨p.2, -p.1, ?_⟩; rw [areFareyNeighbors_iff] at h; linear_combination h

/-- Right-pair greatest common divisor identity $\gcd(q_1, q_2) = 1$ for Farey neighbors. -/
lemma gcd_right_eq_one {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) : q.1.gcd q.2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp h.isCoprime_right

/-- Bézout coprimality of `Int.fareyMediant p q` for Farey neighbors. -/
lemma isCoprime_fareyMediant {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) :
    IsCoprime (fareyMediant p q).1 (fareyMediant p q).2 := h.fareyMediant_right.isCoprime_left

/-- Greatest common divisor identity $\gcd(p_1 + q_1, p_2 + q_2) = 1$ for the Farey mediant. -/
lemma gcd_fareyMediant_eq_one {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) :
    (fareyMediant p q).1.gcd (fareyMediant p q).2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp h.isCoprime_fareyMediant

/-- Exact Farey interval-width identity $q_1 / q_2 - p_1 / p_2 = 1 / (p_2 q_2)$ in any field $K$
with nonzero denominators. -/
lemma div_sub_div_eq_of_ne_zero {K : Type*} [Field K] {p q : ℤ × ℤ} (h : AreFareyNeighbors p q)
    (hp : (p.2 : K) ≠ 0) (hq : (q.2 : K) ≠ 0) :
    (q.1 : K) / (q.2 : K) - (p.1 : K) / (p.2 : K) = 1 / ((p.2 : K) * (q.2 : K)) := by
  have hdet : (q.1 : K) * (p.2 : K) - (p.1 : K) * (q.2 : K) = 1 := by
    simpa using congrArg (Int.cast : ℤ → K) (areFareyNeighbors_iff.mp h)
  rw [div_sub_div _ _ hq hp, mul_comm (q.2 : K) (p.2 : K), mul_comm (q.2 : K) (p.1 : K), hdet]

/-- Exact Farey interval-width identity $q_1 / q_2 - p_1 / p_2 = 1 / (p_2 q_2)$ in any
characteristic-zero field $K$ for $p_2, q_2 > 0$. -/
lemma div_sub_div_eq {K : Type*} [Field K] [CharZero K] {p q : ℤ × ℤ} (h : AreFareyNeighbors p q)
    (hp : 0 < p.2) (hq : 0 < q.2) :
    (q.1 : K) / (q.2 : K) - (p.1 : K) / (p.2 : K) = 1 / ((p.2 : K) * (q.2 : K)) :=
  h.div_sub_div_eq_of_ne_zero (Int.cast_ne_zero.mpr hp.ne') (Int.cast_ne_zero.mpr hq.ne')

/-- Left mediant sub-interval width in any characteristic-zero field $K$. -/
lemma fareyMediant_div_sub_div_eq {K : Type*} [Field K] [CharZero K] {p q : ℤ × ℤ}
    (h : AreFareyNeighbors p q) (hp : 0 < p.2) (hq : 0 < q.2) :
    ((fareyMediant p q).1 : K) / ((fareyMediant p q).2 : K) - (p.1 : K) / (p.2 : K) =
      1 / ((p.2 : K) * ((fareyMediant p q).2 : K)) :=
  h.left_fareyMediant.div_sub_div_eq hp (fareyMediant_snd_pos hp hq)

/-- Right mediant sub-interval width in any characteristic-zero field $K$. -/
lemma div_sub_fareyMediant_div_eq {K : Type*} [Field K] [CharZero K] {p q : ℤ × ℤ}
    (h : AreFareyNeighbors p q) (hp : 0 < p.2) (hq : 0 < q.2) :
    (q.1 : K) / (q.2 : K) - ((fareyMediant p q).1 : K) / ((fareyMediant p q).2 : K) =
      1 / ((q.2 : K) * ((fareyMediant p q).2 : K)) := by
  simpa [mul_comm] using
    h.fareyMediant_right.div_sub_div_eq (K := K) (fareyMediant_snd_pos hp hq) hq

/-- Additive splitting of the Farey interval width across the mediant sub-intervals. -/
lemma fareyMediant_width_add_eq {K : Type*} [Field K] [CharZero K] {p q : ℤ × ℤ}
    (h : AreFareyNeighbors p q) (hp : 0 < p.2) (hq : 0 < q.2) :
    1 / ((p.2 : K) * ((fareyMediant p q).2 : K)) +
      1 / ((q.2 : K) * ((fareyMediant p q).2 : K)) = 1 / ((p.2 : K) * (q.2 : K)) := by
  rw [← h.fareyMediant_div_sub_div_eq (K := K) hp hq,
    ← h.div_sub_fareyMediant_div_eq (K := K) hp hq, sub_add_sub_cancel',
    h.div_sub_div_eq (K := K) hp hq]

/-- Strict left Farey mediant ordering $p_1 / p_2 < (p_1 + q_1) / (p_2 + q_2)$ over any linearly
ordered field $K$. -/
lemma div_lt_fareyMediant_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) (hp : 0 < p.2) (hq : 0 < q.2) :
    (p.1 : K) / (p.2 : K) < ((fareyMediant p q).1 : K) / ((fareyMediant p q).2 : K) := by
  have hmed_pos : 0 < (fareyMediant p q).2 := fareyMediant_snd_pos hp hq
  have hsub := h.fareyMediant_div_sub_div_eq (K := K) hp hq
  have hpos : (0 : K) < 1 / ((p.2 : K) * ((fareyMediant p q).2 : K)) :=
    one_div_pos.mpr (mul_pos (Int.cast_pos.mpr hp) (Int.cast_pos.mpr hmed_pos))
  linarith

/-- Strict right Farey mediant ordering $(p_1 + q_1) / (p_2 + q_2) < q_1 / q_2$ over any linearly
ordered field $K$. -/
lemma fareyMediant_div_lt_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p q : ℤ × ℤ} (h : AreFareyNeighbors p q) (hp : 0 < p.2) (hq : 0 < q.2) :
    ((fareyMediant p q).1 : K) / ((fareyMediant p q).2 : K) < (q.1 : K) / (q.2 : K) := by
  have hmed_pos : 0 < (fareyMediant p q).2 := fareyMediant_snd_pos hp hq
  have hsub := h.div_sub_fareyMediant_div_eq (K := K) hp hq
  have hpos : (0 : K) < 1 / ((q.2 : K) * ((fareyMediant p q).2 : K)) :=
    one_div_pos.mpr (mul_pos (Int.cast_pos.mpr hq) (Int.cast_pos.mpr hmed_pos))
  linarith

end Int.AreFareyNeighbors

namespace Finset

section CircleMethodSplit

variable {Ω : Type*}

/-- Hardy--Littlewood major/minor arc partition of a finite frequency sum over $S$. -/
theorem sum_eq_majorArcSum_add_minorArcSum {M : Type*} [AddCommMonoid M] (S : Finset Ω)
    (F : Ω → M) (P : Ω → Prop) [DecidablePred P] :
    ∑ α ∈ S, F α = S.majorArcSum F P + S.minorArcSum F P := by
  rw [majorArcSum_def, minorArcSum_def, Finset.sum_filter_add_sum_filter_not]

/-- Subtracting `Finset.majorArcSum` from the total sum over $S$ leaves `Finset.minorArcSum`. -/
theorem sum_sub_majorArcSum_eq_minorArcSum {G : Type*} [AddCommGroup G] (S : Finset Ω) (F : Ω → G)
    (P : Ω → Prop) [DecidablePred P] :
    (∑ α ∈ S, F α) - S.majorArcSum F P = S.minorArcSum F P := by
  rw [S.sum_eq_majorArcSum_add_minorArcSum F P, add_sub_cancel_left]

/-- Exact norm identity for the major-arc approximation remainder over $S$. -/
theorem norm_sum_sub_majorArcSum_eq_norm_minorArcSum {E : Type*} [SeminormedAddCommGroup E]
    (S : Finset Ω) (F : Ω → E) (P : Ω → Prop) [DecidablePred P] :
    ‖(∑ α ∈ S, F α) - S.majorArcSum F P‖ = ‖S.minorArcSum F P‖ := by
  rw [S.sum_sub_majorArcSum_eq_minorArcSum F P]

/-- Seminorm triangle-inequality upper bound on `Finset.minorArcSum`. -/
theorem norm_minorArcSum_le_minorArcSum_norm {E : Type*} [SeminormedAddCommGroup E]
    (S : Finset Ω) (F : Ω → E) (P : Ω → Prop) [DecidablePred P] :
    ‖S.minorArcSum F P‖ ≤ S.minorArcSum (fun α ↦ ‖F α‖) P := by
  rw [minorArcSum_def, minorArcSum_def]; exact norm_sum_le _ F

/-- Hardy--Littlewood seminorm error bound on `(∑ α ∈ S, F α) - S.majorArcSum F P`. -/
theorem norm_sum_sub_majorArcSum_le_minorArcSum_norm {E : Type*} [SeminormedAddCommGroup E]
    (S : Finset Ω) (F : Ω → E) (P : Ω → Prop) [DecidablePred P] :
    ‖(∑ α ∈ S, F α) - S.majorArcSum F P‖ ≤ S.minorArcSum (fun α ↦ ‖F α‖) P := by
  rw [S.norm_sum_sub_majorArcSum_eq_norm_minorArcSum F P]
  exact S.norm_minorArcSum_le_minorArcSum_norm F P

end CircleMethodSplit

end Finset

namespace CommRing

variable {R : Type*} [CommRing R]

/-- Unconditional four-term Vaughan algebraic identity in any commutative ring $R$. -/
theorem vaughan_four_term_add_sub (F G H L M : R) :
    F = H * M + F * (1 - M * G) + (L - H) * M - (L * M - F * M * G) := by ring

/-- Subtracted variant of the four-term Vaughan identity in any commutative ring $R$. -/
theorem vaughan_four_term_sub_sub (F G H L M : R) :
    F = H * M + F * (1 - M * G) - (H - L) * M - (L * M - F * M * G) := by ring

/-- Three-term Vaughan algebraic identity under $M G = 1 - R_{\mathrm{rem}}$. -/
theorem vaughan_three_term_add {F G H M rem : R} (hMG : M * G = 1 - rem) :
    F = H * M + F * rem + (F * G - H) * M := by linear_combination -F * hMG

/-- Subtracted variant of the three-term Vaughan identity under $M G = 1 - R_{\mathrm{rem}}$. -/
theorem vaughan_three_term_sub {F G H M rem : R} (hMG : M * G = 1 - rem) :
    F = H * M + F * rem - (H - F * G) * M := by linear_combination -F * hMG

/-- Three-term Vaughan identity under $M G = 1 - R_{\mathrm{rem}}$ and $L = F G$. -/
theorem vaughan_three_term_add_of_eq_mul {F G H L M rem : R} (hMG : M * G = 1 - rem)
    (hL : L = F * G) : F = H * M + F * rem + (L - H) * M := by
  subst hL; exact vaughan_three_term_add hMG

end CommRing

namespace ArithmeticFunction

/-- Dirichlet-convolution Vaughan decomposition of `ArithmeticFunction.vonMangoldt` in
`ArithmeticFunction ℝ`: $\Lambda = H * M + \Lambda * (1 - M * \zeta) + (\log - H) * M$. -/
theorem vonMangoldt_eq_vaughan_three_term (H M : ArithmeticFunction ℝ) :
    vonMangoldt = H * M + vonMangoldt * (1 - M * (zeta : ArithmeticFunction ℝ)) + (log - H) * M :=
  CommRing.vaughan_three_term_add_of_eq_mul (by ring) vonMangoldt_mul_zeta.symm

/-- Exact Möbius specialization $\Lambda = H * \mu + (\log - H) * \mu$ in `ArithmeticFunction ℝ`. -/
theorem vonMangoldt_eq_add_mul_moebius (H : ArithmeticFunction ℝ) :
    vonMangoldt = H * (moebius : ArithmeticFunction ℝ) +
      (log - H) * (moebius : ArithmeticFunction ℝ) := by
  simpa [coe_moebius_mul_coe_zeta] using
    vonMangoldt_eq_vaughan_three_term H (moebius : ArithmeticFunction ℝ)

end ArithmeticFunction

namespace Nat

/-- Uncentered second-moment expansion of `Nat.empiricalVariance`. -/
theorem empiricalVariance_eq_sum_sq_sub_mul_empiricalMean_sq (f : ℕ → ℝ) (N : ℕ) :
    empiricalVariance f N = (∑ n ∈ Finset.range N, f n ^ 2) - N * empiricalMean f N ^ 2 := by
  rw [empiricalVariance_def]
  have h_expand : ∀ n ∈ Finset.range N,
      (f n - empiricalMean f N) ^ 2 =
        f n ^ 2 - 2 * empiricalMean f N * f n + empiricalMean f N ^ 2 := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum : ∑ n ∈ Finset.range N, f n = (N : ℝ) * empiricalMean f N := by
    rw [mul_empiricalMean_eq_empiricalSum, empiricalSum_def]
  rw [hsum]; ring

/-- Orthogonal Turán--Kubilius center decomposition around $A \in \mathbb{R}$. -/
theorem sum_sub_sq_eq_empiricalVariance_add_mul_sq (f : ℕ → ℝ) (N : ℕ) (A : ℝ) :
    ∑ n ∈ Finset.range N, (f n - A) ^ 2 =
      empiricalVariance f N + N * (empiricalMean f N - A) ^ 2 := by
  have h_expand : ∀ n ∈ Finset.range N,
      (f n - A) ^ 2 =
        (f n - empiricalMean f N) ^ 2 +
          2 * (empiricalMean f N - A) * (f n - empiricalMean f N) +
          (empiricalMean f N - A) ^ 2 := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h_expand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_sub_empiricalMean_eq_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← empiricalVariance_def]; ring

/-- Variational optimality of `Nat.empiricalMean`: $V_f(N) \le \sum_{n=0}^{N-1} (f(n) - A)^2$. -/
theorem empiricalVariance_le_sum_sub_sq (f : ℕ → ℝ) (N : ℕ) (A : ℝ) :
    empiricalVariance f N ≤ ∑ n ∈ Finset.range N, (f n - A) ^ 2 := by
  rw [sum_sub_sq_eq_empiricalVariance_add_mul_sq f N A]
  exact le_add_of_nonneg_right (by positivity)

/-- Pointwise squared-deviation lower bound $\delta^2 \le (f(n) - A)^2$ on `Nat.exceptionalSet`. -/
lemma sq_le_sub_sq_of_mem_exceptionalSet {f : ℕ → ℝ} {N : ℕ} {A δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ)
    (hn : n ∈ exceptionalSet f N A δ) : δ ^ 2 ≤ (f n - A) ^ 2 := by
  rw [mem_exceptionalSet_iff] at hn
  calc δ ^ 2 ≤ |f n - A| ^ 2 := pow_le_pow_left₀ hδ hn.2 2
    _ = (f n - A) ^ 2 := sq_abs (f n - A)

/-- Chebyshev--Turán--Kubilius concentration inequality around any reference center $A$. -/
theorem mul_card_exceptionalSet_le_sum_sub_sq (f : ℕ → ℝ) (N : ℕ) (A : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 * (exceptionalSet f N A δ).card ≤ ∑ n ∈ Finset.range N, (f n - A) ^ 2 := by
  calc δ ^ 2 * (exceptionalSet f N A δ).card
      = ∑ _ ∈ exceptionalSet f N A δ, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ exceptionalSet f N A δ, (f n - A) ^ 2 :=
        Finset.sum_le_sum fun n hn ↦ sq_le_sub_sq_of_mem_exceptionalSet hδ hn
    _ ≤ ∑ n ∈ Finset.range N, (f n - A) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (exceptionalSet_subset_range f N A δ)
          fun _ _ _ ↦ sq_nonneg _

/-- Chebyshev--Turán--Kubilius concentration inequality centered at `Nat.empiricalMean`. -/
theorem mul_card_exceptionalSet_empiricalMean_le_empiricalVariance (f : ℕ → ℝ) (N : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    δ ^ 2 * (exceptionalSet f N (empiricalMean f N) δ).card ≤ empiricalVariance f N := by
  rw [empiricalVariance_def]; exact mul_card_exceptionalSet_le_sum_sub_sq f N (empiricalMean f N) hδ

end Nat

namespace Finset

section LargeSieveDuality

variable {ι κ : Type*}

/-- Matrix-vector evaluation of `Finset.largeSievePrimalForm` on `Finset.univ`. -/
@[simp, grind =]
lemma largeSievePrimalForm_univ_eq_sum_mulVec_sq [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (a : κ → ℝ) :
    largeSievePrimalForm Finset.univ Finset.univ (fun i j ↦ M i j) a =
      ∑ i : ι, (M.mulVec a i) ^ 2 := by
  rw [largeSievePrimalForm_def]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (· ^ 2) (by simp [Matrix.mulVec, dotProduct, mul_comm])

/-- Vector-matrix evaluation of `Finset.largeSieveDualForm` on `Finset.univ`. -/
@[simp, grind =]
lemma largeSieveDualForm_univ_eq_sum_vecMul_sq [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (c : ι → ℝ) :
    largeSieveDualForm Finset.univ Finset.univ (fun i j ↦ M i j) c =
      ∑ j : κ, (M.vecMul c j) ^ 2 := by
  rw [largeSieveDualForm_def]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (by simp [Matrix.vecMul, dotProduct])

/-- Fubini interchange identity for the finite bilinear pairing. -/
lemma sum_mul_sum_mul_comm (I : Finset ι) (J : Finset κ) (Φ : ι → κ → ℝ) (a : κ → ℝ)
    (c : ι → ℝ) :
    (∑ i ∈ I, c i * ∑ j ∈ J, a j * Φ i j) = ∑ j ∈ J, a j * ∑ i ∈ I, c i * Φ i j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cauchy--Schwarz inequality bounding `Finset.largeSievePrimalForm` squared by
`Finset.largeSieveDualForm`. -/
lemma largeSievePrimalForm_sq_le_sum_sq_mul_largeSieveDualForm (I : Finset ι) (J : Finset κ)
    (Φ : ι → κ → ℝ) (a : κ → ℝ) :
    largeSievePrimalForm I J Φ a ^ 2 ≤
      (∑ j ∈ J, a j ^ 2) * largeSieveDualForm I J Φ (fun i ↦ ∑ j ∈ J, a j * Φ i j) := by
  let c : ι → ℝ := fun i ↦ ∑ j ∈ J, a j * Φ i j
  have hL : largeSievePrimalForm I J Φ a = ∑ j ∈ J, a j * ∑ i ∈ I, c i * Φ i j := by
    rw [largeSievePrimalForm_def]
    exact (Finset.sum_congr rfl fun i _ ↦ sq (c i)).trans (sum_mul_sum_mul_comm I J Φ a c)
  rw [hL, largeSieveDualForm_def]
  exact Finset.sum_mul_sq_le_sq_mul_sq J a (fun j ↦ ∑ i ∈ I, c i * Φ i j)

/-- Dual-to-primal large-sieve norm transfer via Cauchy--Schwarz. -/
theorem largeSievePrimalForm_le_of_largeSieveDualForm_le (I : Finset ι) (J : Finset κ)
    (Φ : ι → κ → ℝ) (a : κ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdual : ∀ c : ι → ℝ, largeSieveDualForm I J Φ c ≤ Δ * ∑ i ∈ I, c i ^ 2) :
    largeSievePrimalForm I J Φ a ≤ Δ * ∑ j ∈ J, a j ^ 2 := by
  let c : ι → ℝ := fun i ↦ ∑ j ∈ J, a j * Φ i j
  rcases (largeSievePrimalForm_nonneg I J Φ a).eq_or_lt with hL_zero | hL_pos
  · rw [← hL_zero]
    have ha_nn : 0 ≤ ∑ j ∈ J, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  · have hc_dual : largeSieveDualForm I J Φ c ≤ Δ * largeSievePrimalForm I J Φ a := by
      rw [largeSievePrimalForm_def]; exact hdual c
    have ha_nn : 0 ≤ ∑ j ∈ J, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h_cs : largeSievePrimalForm I J Φ a * largeSievePrimalForm I J Φ a ≤
        (Δ * ∑ j ∈ J, a j ^ 2) * largeSievePrimalForm I J Φ a := by
      calc largeSievePrimalForm I J Φ a * largeSievePrimalForm I J Φ a
          = largeSievePrimalForm I J Φ a ^ 2 := (sq _).symm
        _ ≤ (∑ j ∈ J, a j ^ 2) * largeSieveDualForm I J Φ c :=
            largeSievePrimalForm_sq_le_sum_sq_mul_largeSieveDualForm I J Φ a
        _ ≤ (∑ j ∈ J, a j ^ 2) * (Δ * largeSievePrimalForm I J Φ a) :=
            mul_le_mul_of_nonneg_left hc_dual ha_nn
        _ = (Δ * ∑ j ∈ J, a j ^ 2) * largeSievePrimalForm I J Φ a := by ring
    exact le_of_mul_le_mul_right h_cs hL_pos

/-- Primal-to-dual large-sieve norm transfer via transpose symmetry. -/
theorem largeSieveDualForm_le_of_largeSievePrimalForm_le (I : Finset ι) (J : Finset κ)
    (Φ : ι → κ → ℝ) (c : ι → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hprimal : ∀ a : κ → ℝ, largeSievePrimalForm I J Φ a ≤ Δ * ∑ j ∈ J, a j ^ 2) :
    largeSieveDualForm I J Φ c ≤ Δ * ∑ i ∈ I, c i ^ 2 := by
  rw [largeSieveDualForm_eq_largeSievePrimalForm_swap]
  exact largeSievePrimalForm_le_of_largeSieveDualForm_le J I (Function.swap Φ) c hΔ hprimal

/-- Bilinear Cauchy--Schwarz duality equivalence between primal and dual large-sieve bounds. -/
theorem forall_largeSievePrimalForm_le_iff_forall_largeSieveDualForm_le (I : Finset ι)
    (J : Finset κ) (Φ : ι → κ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∀ a : κ → ℝ, largeSievePrimalForm I J Φ a ≤ Δ * ∑ j ∈ J, a j ^ 2) ↔
      (∀ c : ι → ℝ, largeSieveDualForm I J Φ c ≤ Δ * ∑ i ∈ I, c i ^ 2) :=
  ⟨fun h c ↦ largeSieveDualForm_le_of_largeSievePrimalForm_le I J Φ c hΔ h,
    fun h a ↦ largeSievePrimalForm_le_of_largeSieveDualForm_le I J Φ a hΔ h⟩

end LargeSieveDuality

end Finset
