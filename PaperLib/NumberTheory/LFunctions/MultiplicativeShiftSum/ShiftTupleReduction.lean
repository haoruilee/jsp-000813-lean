module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Multiplicative Shift Tuple Reduction and Burgess Diagonal Combinatorics

Develops the algebraic and combinatorial reductions transforming high-moment shifted character sums
over prime fields `ZMod p` into prime-power-free polynomial character sums over finite extensions
`GaloisField p n`, together with Burgess's `2r`-th moment diagonal counting bound.

## Main declarations

* `MultiplicativeShiftSum.shiftSupport` and `MultiplicativeShiftSum.shiftSignedExp`: the combined
  support of numerator/denominator shift tuples `(h₁, h₂)` and the signed exponent weight modulo
  the character order `d = orderOf χ`.
* `MultiplicativeShiftSum.shiftConjTerm` and `MultiplicativeShiftSum.shiftRatTerm`: the pointwise
  conjugate-product and rational-function multiplicative shift terms over `ZMod p`.
* `MultiplicativeShiftSum.shiftConjTerm_eq_prod_shiftSupport` and
  `MultiplicativeShiftSum.shiftRatTerm_eq_shiftConjTerm`: exact pointwise reduction of both shift
  kernels to `∏ s ∈ shiftSupport h₁ h₂, χ (x + s) ^ shiftSignedExp (orderOf χ) h₁ h₂ s`.
* `MultiplicativeShiftSum.normLiftMulChar`,
  `MultiplicativeShiftSum.algebraMap_norm_galoisField_eq_pow`,
  `MultiplicativeShiftSum.unitsMap_norm_galoisField_surjective`, and
  `MultiplicativeShiftSum.orderOf_normLiftMulChar`: the norm-lifted character on `GaloisField p n`,
  norm surjectivity onto `(ZMod p)ˣ`, and exact order preservation across all `n ≥ 1`.
* `MultiplicativeShiftSum.exists_reduced_shift_char`: exponent-GCD order reduction producing a
  nontrivial character `ψ = χ ^ G` and reduced exponents `e'` whose linear-factor product is free
  of `q`-th powers over `GaloisField p n` for every prime divisor `q ∣ orderOf ψ`.
* `MultiplicativeShiftSum.sum_pow_two_mul_eq_shiftConjTerm`,
  `MultiplicativeShiftSum.card_every_value_twice_le`, and
  `MultiplicativeShiftSum.card_degenerate_shift_tuples_le`: the `2r`-th moment expansion and the
  `(2 * r)! * |B|^r` bound on degenerate shift tuples.
* `MultiplicativeShiftSum.sum_shiftRatTerm_self_of_injective` and
  `MultiplicativeShiftSum.exists_prime_shiftRatTerm_diag_gt_weil`: sharpness counterexamples
  showing that coinciding numerator/denominator shifts yield `p - r` and violate `(2r - 1) √p`.

## References

* D. A. Burgess (1962), *On character sums and L-series*, Proc. London Math. Soc. (3) 12,
  193-206, Lemmas 1-2.
* H. Davenport and P. Erdos (1952), *The distribution of quadratic and higher residues*,
  Publ. Math. Debrecen 2, 252-265.
* H. Iwaniec and E. Kowalski (2004), *Analytic Number Theory*, AMS Colloquium Publications 53,
  Section 12.4, Lemma 12.8.
-/

@[expose] public section

namespace MultiplicativeShiftSum

open scoped BigOperators Polynomial

/-- Classical decidable equality on `MulChar (ZMod p) ℂ` for finite shift-tuple filtering. -/
noncomputable local instance decidableEqMulCharZModComplex {p : ℕ} :
    DecidableEq (MulChar (ZMod p) ℂ) := Classical.decEq _

/-! ### Section 1: Shift Support and Signed Multiplicity Exponents -/

/-- Combined finite support `image h₁ ∪ image h₂` of shift tuples `h₁, h₂ : Fin r → ZMod p`. -/
def shiftSupport {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) : Finset (ZMod p) :=
  Finset.univ.image h₁ ∪ Finset.univ.image h₂

/-- Definitional unfolding of `shiftSupport`. -/
theorem shiftSupport_def {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) :
    shiftSupport h₁ h₂ = Finset.univ.image h₁ ∪ Finset.univ.image h₂ := rfl

/-- On empty `0`-tuples of shifts, `shiftSupport` is empty. -/
@[simp] theorem shiftSupport_zero {p : ℕ} (h₁ h₂ : Fin 0 → ZMod p) :
    shiftSupport h₁ h₂ = ∅ := by simp [shiftSupport]

/-- When both shift tuples are constant with value `c` and `r ≥ 1`, `shiftSupport` is `{c}`. -/
@[simp] theorem shiftSupport_const {p r : ℕ} [NeZero r] (c : ZMod p) :
    shiftSupport (Function.const (Fin r) c) (Function.const (Fin r) c) = {c} := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  ext x
  simp only [shiftSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Function.const_apply, or_self, Finset.mem_singleton]
  exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨⟨0, hr⟩, hx.symm⟩⟩

/-- Membership in `shiftSupport h₁ h₂` holds iff the shift occurs in `h₁` or in `h₂`. -/
theorem mem_shiftSupport_iff {p r : ℕ} {h₁ h₂ : Fin r → ZMod p} {s : ZMod p} :
    s ∈ shiftSupport h₁ h₂ ↔ (∃ i : Fin r, h₁ i = s) ∨ (∃ j : Fin r, h₂ j = s) := by
  simp [shiftSupport]

/-- Every numerator shift `h₁ i` belongs to `shiftSupport h₁ h₂`. -/
theorem mem_shiftSupport_left {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) (i : Fin r) :
    h₁ i ∈ shiftSupport h₁ h₂ := mem_shiftSupport_iff.mpr (Or.inl ⟨i, rfl⟩)

/-- Every denominator shift `h₂ j` belongs to `shiftSupport h₁ h₂`. -/
theorem mem_shiftSupport_right {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) (j : Fin r) :
    h₂ j ∈ shiftSupport h₁ h₂ := mem_shiftSupport_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Symmetry of `shiftSupport` in the numerator and denominator shift tuples. -/
theorem shiftSupport_comm {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) :
    shiftSupport h₁ h₂ = shiftSupport h₂ h₁ := Finset.union_comm _ _

/-- On identical numerator and denominator shift tuples, `shiftSupport` reduces to `image h₁`. -/
theorem shiftSupport_self {p r : ℕ} (h₁ : Fin r → ZMod p) :
    shiftSupport h₁ h₁ = Finset.univ.image h₁ := by
  ext x
  simp [shiftSupport]

/-- The combined support of two `r`-tuples of shifts has cardinality at most `2 * r`. -/
theorem card_shiftSupport_le {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) :
    (shiftSupport h₁ h₂).card ≤ 2 * r :=
  le_trans (Finset.card_union_le _ _) (by
    have h := Nat.add_le_add (Finset.card_image_le (f := h₁) (s := Finset.univ))
      (Finset.card_image_le (f := h₂) (s := Finset.univ))
    simpa [Nat.two_mul] using h)

/-- When `h₁` and `h₂` are injective and disjoint, `shiftSupport h₁ h₂` has size `2 * r`. -/
theorem card_shiftSupport_eq_two_mul {p r : ℕ} {h₁ h₂ : Fin r → ZMod p}
    (h₁_inj : Function.Injective h₁) (h₂_inj : Function.Injective h₂)
    (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) :
    (shiftSupport h₁ h₂).card = 2 * r := by
  have hd : Disjoint (Finset.univ.image h₁) (Finset.univ.image h₂) :=
    Finset.disjoint_left.mpr fun _ hs₁ hs₂ ↦ by
      rcases Finset.mem_image.mp hs₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨j, _, hj⟩
      exact h_disj i j hj.symm
  rw [shiftSupport, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ h₁_inj,
    Finset.card_image_of_injective _ h₂_inj, Finset.card_fin, Nat.two_mul]

/-- When `Fin.append h₁ h₂` is injective, `shiftSupport h₁ h₂` has exact cardinality `2 * r`. -/
theorem card_shiftSupport_eq_two_mul_of_append_injective {p r : ℕ} {h₁ h₂ : Fin r → ZMod p}
    (hinj : Function.Injective (Fin.append h₁ h₂)) : (shiftSupport h₁ h₂).card = 2 * r :=
  let ⟨h₁_inj, h₂_inj, h_disj⟩ := Fin.append_injective_iff.mp hinj
  card_shiftSupport_eq_two_mul h₁_inj h₂_inj h_disj

/-- Signed exponent attached to shift `s : ZMod p` for a character of order `d`, counting `h₁`
occurrences with weight `1` and `h₂` occurrences with weight `d - 1`. -/
def shiftSignedExp {p r : ℕ} (d : ℕ) (h₁ h₂ : Fin r → ZMod p) (s : ZMod p) : ℕ :=
  (Finset.univ.filter (fun i ↦ h₁ i = s)).card +
    (d - 1) * (Finset.univ.filter (fun j ↦ h₂ j = s)).card

/-- Definitional unfolding of `shiftSignedExp`. -/
theorem shiftSignedExp_def {p r : ℕ} (d : ℕ) (h₁ h₂ : Fin r → ZMod p) (s : ZMod p) :
    shiftSignedExp d h₁ h₂ s =
      (Finset.univ.filter (fun i ↦ h₁ i = s)).card +
        (d - 1) * (Finset.univ.filter (fun j ↦ h₂ j = s)).card := rfl

/-- On empty `0`-tuples of shifts, `shiftSignedExp` vanishes identically. -/
@[simp] theorem shiftSignedExp_zero_shifts {p : ℕ} (d : ℕ) (h₁ h₂ : Fin 0 → ZMod p)
    (s : ZMod p) : shiftSignedExp d h₁ h₂ s = 0 := by simp [shiftSignedExp]

/-- At `d = 1`, the denominator weight `d - 1` vanishes so `shiftSignedExp` counts `h₁`-hits. -/
@[simp] theorem shiftSignedExp_one_order {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) (s : ZMod p) :
    shiftSignedExp 1 h₁ h₂ s = (Finset.univ.filter (fun i ↦ h₁ i = s)).card := by
  simp [shiftSignedExp]

/-- Outside `shiftSupport h₁ h₂`, `shiftSignedExp d h₁ h₂ s` is zero. -/
theorem shiftSignedExp_eq_zero_of_notMem {p r : ℕ} (d : ℕ) {h₁ h₂ : Fin r → ZMod p}
    {s : ZMod p} (hs : s ∉ shiftSupport h₁ h₂) : shiftSignedExp d h₁ h₂ s = 0 := by
  rw [mem_shiftSupport_iff, not_or, not_exists, not_exists] at hs
  rw [shiftSignedExp, Finset.filter_eq_empty_iff.mpr fun i _ ↦ hs.1 i,
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ hs.2 j]
  simp

/-- Whenever `2 ≤ d` and `s ∈ shiftSupport h₁ h₂`, `shiftSignedExp d h₁ h₂ s` is positive. -/
theorem pos_shiftSignedExp_of_mem {p r : ℕ} {d : ℕ} (hd : 2 ≤ d)
    {h₁ h₂ : Fin r → ZMod p} {s : ZMod p} (hs : s ∈ shiftSupport h₁ h₂) :
    0 < shiftSignedExp d h₁ h₂ s := by
  rw [shiftSignedExp]
  rcases mem_shiftSupport_iff.mp hs with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hpos : 0 < (Finset.univ.filter (fun k ↦ h₁ k = h₁ i)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  · have hpos : 0 < (Finset.univ.filter (fun k ↦ h₂ k = h₂ j)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hm := Nat.mul_pos (by omega : 0 < d - 1) hpos
    omega

/-- When `h₁` and `h₂` are disjoint and `h₁` is injective, every `h₁ i` has signed exponent `1`. -/
theorem shiftSignedExp_of_disjoint_left {p r : ℕ} (d : ℕ) {h₁ h₂ : Fin r → ZMod p}
    (h₁_inj : Function.Injective h₁) (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) (i : Fin r) :
    shiftSignedExp d h₁ h₂ (h₁ i) = 1 := by
  have hf1 : Finset.univ.filter (fun k ↦ h₁ k = h₁ i) = {i} := by
    ext k
    simp [h₁_inj.eq_iff]
  rw [shiftSignedExp, hf1, Finset.filter_eq_empty_iff.mpr fun j _ ↦ Ne.symm (h_disj i j)]
  simp

/-- When `h₁` and `h₂` are disjoint and `h₂` is injective, every `h₂ j` has exponent `d - 1`. -/
theorem shiftSignedExp_of_disjoint_right {p r : ℕ} (d : ℕ) {h₁ h₂ : Fin r → ZMod p}
    (h₂_inj : Function.Injective h₂) (h_disj : ∀ i j : Fin r, h₁ i ≠ h₂ j) (j : Fin r) :
    shiftSignedExp d h₁ h₂ (h₂ j) = d - 1 := by
  have hf2 : Finset.univ.filter (fun k ↦ h₂ k = h₂ j) = {j} := by
    ext k
    simp [h₂_inj.eq_iff]
  rw [shiftSignedExp, Finset.filter_eq_empty_iff.mpr fun i _ ↦ h_disj i j, hf2]
  simp

/-- On the diagonal `h₂ = h₁` of an injective `h₁` with `1 ≤ d`, `h₁ i` has exponent `d`. -/
theorem shiftSignedExp_self_of_injective {p r : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {h₁ : Fin r → ZMod p} (h₁_inj : Function.Injective h₁) (i : Fin r) :
    shiftSignedExp d h₁ h₁ (h₁ i) = d := by
  have hf : Finset.univ.filter (fun k ↦ h₁ k = h₁ i) = {i} := by
    ext k
    simp [h₁_inj.eq_iff]
  rw [shiftSignedExp, hf, Finset.card_singleton, mul_one]
  omega

/-! ### Section 2: Rational-Function and Conjugate-Product Pointwise Identities -/

/-- Pointwise conjugate-product shift kernel `(∏ i, χ (x + h₁ i)) * ∏ j, star (χ (x + h₂ j))`. -/
noncomputable def shiftConjTerm {p r : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) : ℂ :=
  (∏ i : Fin r, χ (x + h₁ i)) * ∏ j : Fin r, star (χ (x + h₂ j))

/-- Definitional unfolding of `shiftConjTerm`. -/
theorem shiftConjTerm_def {p r : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) :
    shiftConjTerm χ h₁ h₂ x = (∏ i : Fin r, χ (x + h₁ i)) * ∏ j : Fin r, star (χ (x + h₂ j)) := rfl

/-- For `r = 0` shifts, `shiftConjTerm` is identically `1`. -/
@[simp] theorem shiftConjTerm_zero_shifts {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin 0 → ZMod p) (x : ZMod p) : shiftConjTerm χ h₁ h₂ x = 1 := by simp [shiftConjTerm]

/-- At `x = -h₁ i`, `shiftConjTerm` vanishes because `χ 0 = 0` on `ZMod p`. -/
@[simp] theorem shiftConjTerm_neg_left {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (i : Fin r) : shiftConjTerm χ h₁ h₂ (-h₁ i) = 0 := by
  have hz : (∏ k : Fin r, χ (-h₁ i + h₁ k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [neg_add_cancel, MulChar.map_zero])
  rw [shiftConjTerm, hz, zero_mul]

/-- At `x = -h₂ j`, `shiftConjTerm` vanishes because `star (χ 0) = 0` on `ZMod p`. -/
@[simp] theorem shiftConjTerm_neg_right {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (j : Fin r) : shiftConjTerm χ h₁ h₂ (-h₂ j) = 0 := by
  have hz : (∏ k : Fin r, star (χ (-h₂ j + h₂ k))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [neg_add_cancel, MulChar.map_zero, star_zero])
  rw [shiftConjTerm, hz, mul_zero]

/-- Pointwise rational-function shift kernel `χ ((∏ i, (x + h₁ i)) / ∏ j, (x + h₂ j))`. -/
noncomputable def shiftRatTerm {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) : ℂ :=
  χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j))

/-- Definitional unfolding of `shiftRatTerm`. -/
theorem shiftRatTerm_def {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) :
    shiftRatTerm χ h₁ h₂ x = χ ((∏ i : Fin r, (x + h₁ i)) / ∏ j : Fin r, (x + h₂ j)) := rfl

/-- For `r = 0` shifts, `shiftRatTerm` is identically `1`. -/
@[simp] theorem shiftRatTerm_zero_shifts {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin 0 → ZMod p) (x : ZMod p) : shiftRatTerm χ h₁ h₂ x = 1 := by
  simp [shiftRatTerm]

/-- At `x = -h₁ i`, `shiftRatTerm` vanishes because the numerator product is `0`. -/
@[simp] theorem shiftRatTerm_neg_left {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (i : Fin r) : shiftRatTerm χ h₁ h₂ (-h₁ i) = 0 := by
  have hz : (∏ k : Fin r, (-h₁ i + h₁ k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (neg_add_cancel (h₁ i))
  rw [shiftRatTerm, hz, zero_div, MulChar.map_zero]

/-- At `x = -h₂ j`, `shiftRatTerm` vanishes because division by `0` in `ZMod p` yields `0`. -/
@[simp] theorem shiftRatTerm_neg_right {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (j : Fin r) : shiftRatTerm χ h₁ h₂ (-h₂ j) = 0 := by
  have hz : (∏ k : Fin r, (-h₂ j + h₂ k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (neg_add_cancel (h₂ j))
  rw [shiftRatTerm, hz, div_zero, MulChar.map_zero]

/-- The order of any multiplicative character `χ : MulChar (ZMod p) ℂ` divides `p - 1`. -/
theorem orderOf_dvd_prime_sub_one {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    orderOf χ ∣ p - 1 := by
  have hdvd := MulChar.orderOf_dvd_card_sub_one (F := ZMod p) χ
  rwa [ZMod.card p] at hdvd

/-- Every nontrivial character `χ ≠ 1` on `ZMod p` satisfies `2 ≤ orderOf χ` and
`orderOf χ ∣ p - 1`. -/
theorem two_le_orderOf_of_ne_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    2 ≤ orderOf χ ∧ orderOf χ ∣ p - 1 := by
  refine ⟨?_, orderOf_dvd_prime_sub_one χ⟩
  have hpos : 0 < orderOf χ := χ.orderOf_pos
  have hne1 : orderOf χ ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1)
  omega

/-- For any nontrivial character `χ ≠ 1` on `ZMod p` and any `u : ZMod p`,
`star (χ u) = χ u ^ (orderOf χ - 1)`. -/
theorem star_apply_eq_pow_orderOf_sub_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) (u : ZMod p) : star (χ u) = χ u ^ (orderOf χ - 1) := by
  have hd : 2 ≤ orderOf χ := (two_le_orderOf_of_ne_one hχ).1
  by_cases hu : u = 0
  · subst hu
    rw [MulChar.map_zero, star_zero, zero_pow (by omega : orderOf χ - 1 ≠ 0)]
  · rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ orderOf χ),
      ← χ.pow_apply' (by omega : orderOf χ ≠ 0), pow_orderOf_eq_one,
      MulChar.one_apply (IsUnit.mk0 u hu)]

/-- Pointwise reduction of `shiftConjTerm χ h₁ h₂ x` to a single product over `shiftSupport h₁ h₂`
with exponents `shiftSignedExp (orderOf χ) h₁ h₂ s` at every `x : ZMod p`. -/
theorem shiftConjTerm_eq_prod_shiftSupport {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) :
    shiftConjTerm χ h₁ h₂ x =
      ∏ s ∈ shiftSupport h₁ h₂, χ (x + s) ^ shiftSignedExp (orderOf χ) h₁ h₂ s := by
  rw [shiftConjTerm]
  have hp1 : (∏ i : Fin r, χ (x + h₁ i)) =
      ∏ s ∈ shiftSupport h₁ h₂, χ (x + s) ^ (Finset.univ.filter (fun i ↦ h₁ i = s)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (fun i _ ↦ mem_shiftSupport_left h₁ h₂ i) (fun i ↦ χ (x + h₁ i))]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  have hp2 : (∏ j : Fin r, star (χ (x + h₂ j))) =
      ∏ s ∈ shiftSupport h₁ h₂,
        χ (x + s) ^ ((orderOf χ - 1) * (Finset.univ.filter (fun j ↦ h₂ j = s)).card) := by
    rw [Finset.prod_congr rfl (fun j _ ↦ star_apply_eq_pow_orderOf_sub_one hχ (x + h₂ j)),
      ← Finset.prod_fiberwise_of_maps_to
        (fun j _ ↦ mem_shiftSupport_right h₁ h₂ j) (fun j ↦ χ (x + h₂ j) ^ (orderOf χ - 1))]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
      Finset.prod_const, ← pow_mul]
  rw [hp1, hp2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_add, shiftSignedExp]

/-- Exact pointwise equality `shiftRatTerm χ h₁ h₂ x = shiftConjTerm χ h₁ h₂ x` for every
`x : ZMod p` and all shift tuples `h₁, h₂ : Fin r → ZMod p` (in particular when `h₁` and `h₂` are
disjoint). -/
theorem shiftRatTerm_eq_shiftConjTerm {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) :
    shiftRatTerm χ h₁ h₂ x = shiftConjTerm χ h₁ h₂ x := by
  rw [shiftRatTerm, shiftConjTerm]
  set N : ZMod p := ∏ i : Fin r, (x + h₁ i)
  set D : ZMod p := ∏ j : Fin r, (x + h₂ j)
  by_cases hD : D = 0
  · rcases Finset.prod_eq_zero_iff.mp hD with ⟨j, _, hj⟩
    have hstar0 : (∏ k : Fin r, star (χ (x + h₂ k))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, MulChar.map_zero, star_zero])
    rw [hD, div_zero, MulChar.map_zero, hstar0, mul_zero]
  · rw [div_eq_mul_inv, map_mul, ← χ.inv_apply', ← χ.star_apply']
    have hN : χ N = ∏ i : Fin r, χ (x + h₁ i) := map_prod χ _ _
    have hDs : star (χ D) = ∏ j : Fin r, star (χ (x + h₂ j)) := by
      rw [map_prod χ _ _, RCLike.star_def, map_prod (starRingEnd ℂ) _ _]
    rw [hN, hDs]

/-- Signed-exponent product representation of `shiftRatTerm` for any `χ ≠ 1` on `ZMod p`. -/
theorem shiftRatTerm_eq_prod_shiftSupport {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (h₁ h₂ : Fin r → ZMod p) (x : ZMod p) :
    shiftRatTerm χ h₁ h₂ x =
      ∏ s ∈ shiftSupport h₁ h₂, χ (x + s) ^ shiftSignedExp (orderOf χ) h₁ h₂ s := by
  rw [shiftRatTerm_eq_shiftConjTerm, shiftConjTerm_eq_prod_shiftSupport hχ]

/-- Summing `shiftRatTerm` over `ZMod p` coincides identically with summing `shiftConjTerm`. -/
theorem sum_shiftRatTerm_eq_sum_shiftConjTerm {p r : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) :
    (∑ x : ZMod p, shiftRatTerm χ h₁ h₂ x) = ∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x :=
  Finset.sum_congr rfl fun x _ ↦ shiftRatTerm_eq_shiftConjTerm χ h₁ h₂ x

/-- In `(ZMod p)[X]`, `∏ i, (X + C (h₁ i))` and `∏ j, (X + C (h₂ j))` are coprime iff
`∀ i j, h₁ i ≠ h₂ j`. -/
theorem isCoprime_shift_num_den_iff {p r : ℕ} [Fact p.Prime] (h₁ h₂ : Fin r → ZMod p) :
    IsCoprime (∏ i : Fin r, (Polynomial.X + Polynomial.C (h₁ i)))
      (∏ j : Fin r, (Polynomial.X + Polynomial.C (h₂ j))) ↔ ∀ i j : Fin r, h₁ i ≠ h₂ j := by
  refine ⟨fun ⟨u, v, huv⟩ i j hij ↦ ?_, fun hdisj ↦
    IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_⟩
  · have heval := congrArg (Polynomial.eval (-h₁ i)) huv
    have h1 : (∏ k : Fin r, (Polynomial.X + Polynomial.C (h₁ k))).eval (-h₁ i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h2 : (∏ k : Fin r, (Polynomial.X + Polynomial.C (h₂ k))).eval (-h₁ i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij])
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h1, h2,
      mul_zero, add_zero, zero_ne_one] at heval
  · rw [show Polynomial.X + Polynomial.C (h₁ i) = Polynomial.X - Polynomial.C (-h₁ i) by
        simp [sub_neg_eq_add],
      show Polynomial.X + Polynomial.C (h₂ j) = Polynomial.X - Polynomial.C (-h₂ j) by
        simp [sub_neg_eq_add]]
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ fun h0 ↦ hdisj i j (neg_inj.mp (sub_eq_zero.mp h0)))

/-! ### Section 3: GaloisField Norm Lifting and Character Order Preservation -/

/-- Norm-lifted multiplicative character `x ↦ χ (Algebra.norm (ZMod p) x)` on `GaloisField p n`. -/
noncomputable def normLiftMulChar {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ : MulChar (ZMod p) ℂ) : MulChar (GaloisField p n) ℂ where
  toFun x := χ (Algebra.norm (ZMod p) x)
  map_one' := by rw [map_one, MulChar.map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := by
    have hx0 : x = 0 := by
      by_contra hne
      exact hx (IsUnit.mk0 x hne)
    rw [hx0, ← zero_pow (NeZero.ne n), map_pow, Algebra.norm_zero, zero_pow (NeZero.ne n),
      MulChar.map_zero]

/-- Pointwise evaluation formula for `normLiftMulChar`. -/
theorem normLiftMulChar_def {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ : MulChar (ZMod p) ℂ) (x : GaloisField p n) :
    normLiftMulChar (n := n) χ x = χ (Algebra.norm (ZMod p) x) := rfl

/-- Lifting the trivial character on `ZMod p` yields the trivial character on `GaloisField p n`. -/
@[simp] theorem normLiftMulChar_one {p n : ℕ} [Fact p.Prime] [NeZero n] :
    normLiftMulChar (p := p) (n := n) 1 = 1 := by
  ext u
  rw [normLiftMulChar_def, MulChar.one_apply_coe]
  exact MulChar.one_apply ((Units.map (Algebra.norm (ZMod p)) u).isUnit)

/-- `normLiftMulChar` preserves character multiplication. -/
@[simp] theorem normLiftMulChar_mul {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ₁ χ₂ : MulChar (ZMod p) ℂ) :
    normLiftMulChar (n := n) (χ₁ * χ₂) =
      normLiftMulChar (n := n) χ₁ * normLiftMulChar (n := n) χ₂ := by
  ext u
  rfl

/-- `normLiftMulChar` commutes with natural-number character powers. -/
@[simp] theorem normLiftMulChar_pow {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ : MulChar (ZMod p) ℂ) (k : ℕ) :
    normLiftMulChar (n := n) (χ ^ k) = normLiftMulChar (n := n) χ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, normLiftMulChar_mul, ih, pow_succ]

/-- `normLiftMulChar` commutes with character inversion. -/
@[simp] theorem normLiftMulChar_inv {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ : MulChar (ZMod p) ℂ) :
    normLiftMulChar (n := n) χ⁻¹ = (normLiftMulChar (n := n) χ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← normLiftMulChar_mul, inv_mul_cancel, normLiftMulChar_one])

/-- Inside `GaloisField p n`, `Algebra.norm (ZMod p) x` equals `x ^ ((p^n - 1)/(p - 1))`. -/
theorem algebraMap_norm_galoisField_eq_pow {p n : ℕ} [Fact p.Prime] [NeZero n]
    (x : GaloisField p n) :
    algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) x) =
      x ^ ((p ^ n - 1) / (p - 1)) := by
  rw [FiniteField.algebraMap_norm_eq_pow, GaloisField.card p n (NeZero.ne n), Nat.card_zmod]

/-- Surjectivity of `Units.map (Algebra.norm (ZMod p))` from `(GaloisField p n)ˣ` onto `(ZMod p)ˣ`.
-/
theorem unitsMap_norm_galoisField_surjective {p n : ℕ} [Fact p.Prime] :
    Function.Surjective (Units.map (Algebra.norm (ZMod p) : GaloisField p n →* ZMod p)) :=
  FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p n)

/-- Surjectivity of `Algebra.norm (ZMod p) : GaloisField p n →* ZMod p` onto `ZMod p`. -/
theorem norm_galoisField_surjective {p n : ℕ} [Fact p.Prime] :
    Function.Surjective (Algebra.norm (ZMod p) : GaloisField p n →* ZMod p) := fun y ↦ by
  by_cases hy : y = 0
  · exact hy ▸ ⟨0, Algebra.norm_zero⟩
  · rcases unitsMap_norm_galoisField_surjective (p := p) (n := n) (Units.mk0 y hy) with ⟨u, hu⟩
    exact ⟨u.val, congrArg Units.val hu⟩

/-- Injectivity of `normLiftMulChar` for every `n ≥ 1`. -/
theorem normLiftMulChar_injective {p n : ℕ} [Fact p.Prime] [NeZero n] :
    Function.Injective (normLiftMulChar (p := p) (n := n)) := fun _ _ h ↦ by
  ext v
  rcases unitsMap_norm_galoisField_surjective (p := p) (n := n) v with ⟨u, rfl⟩
  exact congrArg (fun ψ : MulChar (GaloisField p n) ℂ ↦ ψ u.val) h

/-- `normLiftMulChar χ = 1` if and only if `χ = 1`. -/
theorem normLiftMulChar_eq_one_iff {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ : MulChar (ZMod p) ℂ) : normLiftMulChar (n := n) χ = 1 ↔ χ = 1 :=
  normLiftMulChar_one (p := p) (n := n) ▸ (normLiftMulChar_injective (p := p) (n := n)).eq_iff

/-- Exact preservation of character order under norm lifting across all extensions `n ≥ 1`. -/
theorem orderOf_normLiftMulChar {p n : ℕ} [Fact p.Prime] [NeZero n]
    (χ : MulChar (ZMod p) ℂ) : orderOf (normLiftMulChar (n := n) χ) = orderOf χ :=
  orderOf_injective
    { toFun := normLiftMulChar (p := p) (n := n)
      map_one' := normLiftMulChar_one
      map_mul' := normLiftMulChar_mul }
    (normLiftMulChar_injective (p := p) (n := n)) χ

/-! ### Section 4: Exponent-GCD Character Order Reduction and Prime-Power-Freeness -/

/-- Any finite product of powers of monic linear factors `∏ s ∈ S, (X + C (f s)) ^ a s` is monic.
-/
private lemma monic_prod_X_add_C_pow {K α : Type*} [Field K] (S : Finset α)
    (f : α → K) (a : α → ℕ) : (∏ s ∈ S, (Polynomial.X + Polynomial.C (f s)) ^ a s).Monic := by
  refine Polynomial.monic_prod_of_monic S _ fun s _ ↦ ?_
  have hsub : Polynomial.X + Polynomial.C (f s) = Polynomial.X - Polynomial.C (-f s) := by
    simp [sub_neg_eq_add]
  exact hsub ▸ (Polynomial.monic_X_sub_C (-f s)).pow (a s)

/-- Root multiplicity of `g ^ q` at `r` equals `q * g.rootMultiplicity r` whenever `g ≠ 0`. -/
private lemma rootMultiplicity_pow_of_ne_zero {K : Type*} [Field K] {g : K[X]}
    (hg : g ≠ 0) (q : ℕ) (r : K) :
    (g ^ q).rootMultiplicity r = q * g.rootMultiplicity r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero q hg) hg),
      ih, Nat.succ_mul]

/-- Exact root multiplicity of `∏ s ∈ S, (X + C (f s)) ^ a s` at `-f s₀` when `f` is injective. -/
private lemma rootMultiplicity_prod_X_add_C_pow {K α : Type*} [Field K]
    {S : Finset α} {f : α → K} (hf : Function.Injective f) (a : α → ℕ) {s₀ : α} (hs₀ : s₀ ∈ S) :
    (∏ s ∈ S, (Polynomial.X + Polynomial.C (f s)) ^ a s).rootMultiplicity (-f s₀) = a s₀ := by
  classical
  rw [← Finset.mul_prod_erase S _ hs₀]
  have hsub : Polynomial.X + Polynomial.C (f s₀) = Polynomial.X - Polynomial.C (-f s₀) := by
    simp [sub_neg_eq_add]
  have hm_head : ((Polynomial.X + Polynomial.C (f s₀)) ^ a s₀).Monic :=
    hsub ▸ (Polynomial.monic_X_sub_C (-f s₀)).pow (a s₀)
  have hm_tail := monic_prod_X_add_C_pow (S.erase s₀) f a
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hm_head.ne_zero hm_tail.ne_zero), hsub,
    Polynomial.rootMultiplicity_X_sub_C_pow]
  have h_tail :
      (∏ s ∈ S.erase s₀, (Polynomial.X + Polynomial.C (f s)) ^ a s).rootMultiplicity (-f s₀) =
        0 := by
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    rcases hroot with ⟨s, hs, hseval⟩
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hseval
    have hzero : -f s₀ + f s = 0 := eq_zero_of_pow_eq_zero hseval
    exact (Finset.mem_erase.mp hs).1 (hf (by linear_combination hzero))
  rw [h_tail, add_zero]

/-- **Exponent-GCD Character Order Reduction (`exists_reduced_shift_char`)**:
Given `χ : MulChar (ZMod p) ℂ`, `S : Finset (ZMod p)`, and `e : ZMod p → ℕ` with
`∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1`, setting `G := S.gcd (fun s ↦ Nat.gcd (orderOf χ) (e s))`,
`ψ := χ ^ G`, and `e' s := e s / G` yields `2 ≤ orderOf ψ`, pointwise product preservation,
norm-lift evaluation compatibility, and prime-power-freeness over every `GaloisField p n`. -/
theorem exists_reduced_shift_char {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) :
    ∃ (ψ : MulChar (ZMod p) ℂ) (e' : ZMod p → ℕ),
      2 ≤ orderOf ψ ∧
      (∃ s₀ ∈ S, ψ ^ (e' s₀) ≠ 1) ∧
      (∀ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s = ∏ s ∈ S, ψ (x + s) ^ e' s) ∧
      (∀ (n : ℕ) [NeZero n] (x : GaloisField p n),
        normLiftMulChar (n := n) ψ
          ((∏ s ∈ S,
              (Polynomial.X +
                Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s).eval x) =
          ψ (Algebra.norm (ZMod p)
            (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p n) s) ^ e' s))) ∧
      (∀ (n : ℕ) [NeZero n] (q : ℕ),
        q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
          ¬ ∃ g : Polynomial (GaloisField p n),
            (∏ s ∈ S,
              (Polynomial.X +
                Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q) := by
  rcases h_nontriv with ⟨s₀, hs₀, hne₀⟩
  set d : ℕ := orderOf χ
  set G : ℕ := S.gcd (fun s ↦ Nat.gcd d (e s))
  set ψ : MulChar (ZMod p) ℂ := χ ^ G
  set e' : ZMod p → ℕ := fun s ↦ e s / G
  have hG_dvd_d : G ∣ d := dvd_trans (Finset.gcd_dvd hs₀) (Nat.gcd_dvd_left d (e s₀))
  have hG_pos : 0 < G := Nat.pos_of_dvd_of_pos hG_dvd_d χ.orderOf_pos
  have hG_dvd_e : ∀ s ∈ S, G ∣ e s := fun s hs ↦
    dvd_trans (Finset.gcd_dvd hs) (Nat.gcd_dvd_right d (e s))
  have hG_ne_d : G ≠ d := fun hGd ↦ hne₀ (orderOf_dvd_iff_pow_eq_one.mp (by
    change d ∣ e s₀
    rw [← hGd]
    exact hG_dvd_e s₀ hs₀))
  have hord_ψ : orderOf ψ = d / G := orderOf_pow_of_dvd hG_pos.ne' hG_dvd_d
  have h2_ψ : 2 ≤ orderOf ψ := by
    rw [hord_ψ]
    rcases hG_dvd_d with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hk_lt
      interval_cases k
      · rw [mul_zero] at hk
        exact absurd hk χ.orderOf_pos.ne'
      · rw [mul_one] at hk
        exact hG_ne_d hk.symm
    rwa [hk, Nat.mul_div_right _ hG_pos]
  have hnontriv_ψ : ∃ s₁ ∈ S, ψ ^ (e' s₁) ≠ 1 := ⟨s₀, hs₀, by
    change (χ ^ G) ^ (e s₀ / G) ≠ 1
    rwa [← pow_mul, Nat.mul_div_cancel' (hG_dvd_e s₀ hs₀)]⟩
  have hprod_eq : ∀ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s = ∏ s ∈ S, ψ (x + s) ^ e' s := fun x ↦
    Finset.prod_congr rfl fun s hs ↦ by
      change χ (x + s) ^ e s = ((χ ^ G) (x + s)) ^ (e s / G)
      rw [χ.pow_apply' hG_pos.ne', ← pow_mul, Nat.mul_div_cancel' (hG_dvd_e s hs)]
  have heval_lift : ∀ (n : ℕ) [NeZero n] (x : GaloisField p n),
      normLiftMulChar (n := n) ψ
        ((∏ s ∈ S, (Polynomial.X +
            Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s).eval x) =
        ψ (Algebra.norm (ZMod p)
          (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p n) s) ^ e' s)) := fun n _ x ↦ by
    rw [normLiftMulChar_def, Polynomial.eval_prod]
    exact congrArg (fun u ↦ ψ (Algebra.norm (ZMod p) u))
      (Finset.prod_congr rfl fun s _ ↦ by simp)
  have hppf : ∀ (n : ℕ) [NeZero n] (q : ℕ), q.Prime →
      q ∣ orderOf (normLiftMulChar (n := n) ψ) → ¬ ∃ g : Polynomial (GaloisField p n),
        (∏ s ∈ S, (Polynomial.X +
            Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q := by
    intro n _ q hq_prime hq_dvd
    rw [orderOf_normLiftMulChar, hord_ψ] at hq_dvd
    have hex_not_dvd : ∃ sq ∈ S, ¬ q ∣ e' sq := by
      by_contra h_all
      push Not at h_all
      rcases hq_dvd with ⟨m, hm⟩
      have hGq_dvd_d : G * q ∣ d := ⟨m, by rw [← Nat.mul_div_cancel' hG_dvd_d, hm, mul_assoc]⟩
      have hGq_dvd_G : G * q ∣ G := Finset.dvd_gcd fun s hs ↦ Nat.dvd_gcd hGq_dvd_d (by
        rcases h_all s hs with ⟨k, hk⟩
        change e s / G = q * k at hk
        exact ⟨k, by rw [← Nat.mul_div_cancel' (hG_dvd_e s hs), hk, mul_assoc]⟩)
      have hle := Nat.le_of_dvd hG_pos hGq_dvd_G
      have hgt := (Nat.lt_mul_iff_one_lt_right hG_pos).mpr hq_prime.one_lt
      omega
    rcases hex_not_dvd with ⟨sq, hsq_mem, hsq_not_dvd⟩
    rintro ⟨g, hg_eq⟩
    let ι := algebraMap (ZMod p) (GaloisField p n)
    have hg_ne : g ≠ 0 := fun hg0 ↦ (monic_prod_X_add_C_pow S ι e').ne_zero
      (by rw [hg_eq, hg0, zero_pow hq_prime.ne_zero])
    have hrm_lhs := rootMultiplicity_prod_X_add_C_pow (RingHom.injective ι) e' hsq_mem
    rw [hg_eq, rootMultiplicity_pow_of_ne_zero hg_ne q (-ι sq)] at hrm_lhs
    exact hsq_not_dvd ⟨g.rootMultiplicity (-ι sq), hrm_lhs.symm⟩
  exact ⟨ψ, e', h2_ψ, hnontriv_ψ, hprod_eq, heval_lift, hppf⟩

/-- Specialization of `exists_reduced_shift_char` to non-degenerate shift pairs `(h₁, h₂)`. -/
theorem exists_reduced_shiftConjTerm_char {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (h_nondeg : ∃ s ∈ shiftSupport h₁ h₂, χ ^ shiftSignedExp (orderOf χ) h₁ h₂ s ≠ 1) :
    ∃ (ψ : MulChar (ZMod p) ℂ) (e' : ZMod p → ℕ),
      2 ≤ orderOf ψ ∧
      (∀ x : ZMod p, shiftConjTerm χ h₁ h₂ x = ∏ s ∈ shiftSupport h₁ h₂, ψ (x + s) ^ e' s) ∧
      (∀ x : ZMod p, shiftRatTerm χ h₁ h₂ x = ∏ s ∈ shiftSupport h₁ h₂, ψ (x + s) ^ e' s) ∧
      (∀ (n : ℕ) [NeZero n] (q : ℕ), q.Prime → q ∣ orderOf (normLiftMulChar (n := n) ψ) →
        ¬ ∃ g : Polynomial (GaloisField p n),
          (∏ s ∈ shiftSupport h₁ h₂, (Polynomial.X +
              Polynomial.C (algebraMap (ZMod p) (GaloisField p n) s)) ^ e' s) = g ^ q) := by
  rcases exists_reduced_shift_char χ (shiftSupport h₁ h₂)
      (shiftSignedExp (orderOf χ) h₁ h₂) h_nondeg with ⟨ψ, e', h2, _, hprod, _, hppf⟩
  exact ⟨ψ, e', h2, fun x ↦ (shiftConjTerm_eq_prod_shiftSupport hχ h₁ h₂ x).trans (hprod x),
    fun x ↦ (shiftRatTerm_eq_prod_shiftSupport hχ h₁ h₂ x).trans (hprod x), hppf⟩

/-! ### Section 5: Burgess `2r`-th Moment Expansion and Diagonal Tuple Counting -/

/-- **Burgess `2r`-th Moment Expansion (`sum_pow_two_mul_eq_shiftConjTerm`)**:
Expands `∑ x : ZMod p, (‖∑ b ∈ B_set, χ (x + b)‖ : ℂ) ^ (2 * r)` into the double sum over
`h₁, h₂ ∈ B_set ^ r` of `∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x`. -/
theorem sum_pow_two_mul_eq_shiftConjTerm {p : ℕ} [NeZero p] (χ : MulChar (ZMod p) ℂ)
    (B_set : Finset (ZMod p)) (r : ℕ) :
    (∑ x : ZMod p, (‖∑ b ∈ B_set, χ (x + b)‖ : ℂ) ^ (2 * r)) =
      ∑ h₁ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
        ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
          ∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x := by
  have hpoint : ∀ x : ZMod p,
      (‖∑ b ∈ B_set, χ (x + b)‖ : ℂ) ^ (2 * r) =
        ∑ h₁ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
          ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set), shiftConjTerm χ h₁ h₂ x := by
    intro x
    set z : ℂ := ∑ b ∈ B_set, χ (x + b)
    have hnorm : (‖z‖ : ℂ) ^ (2 * r) = z ^ r * (star z) ^ r := by
      have hz2 : (‖z‖ : ℂ) ^ 2 = z * star z := by
        simpa only [Complex.normSq_eq_norm_sq, Complex.ofReal_pow, RCLike.star_def] using
          (Complex.mul_conj z).symm
      rw [pow_mul, hz2, mul_pow]
    have hz_pow := Finset.sum_pow' B_set (fun b ↦ χ (x + b)) r
    have hsz_pow : (star z) ^ r =
        ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set), ∏ j : Fin r, star (χ (x + h₂ j)) := by
      rw [show star z = ∑ b ∈ B_set, star (χ (x + b)) from map_sum (starRingEnd ℂ) _ _]
      exact Finset.sum_pow' B_set (fun b ↦ star (χ (x + b))) r
    rw [hnorm, hz_pow, hsz_pow, Finset.sum_mul_sum]
    rfl
  calc
    (∑ x : ZMod p, (‖∑ b ∈ B_set, χ (x + b)‖ : ℂ) ^ (2 * r)) =
        ∑ x : ZMod p, ∑ h₁ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
          ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set), shiftConjTerm χ h₁ h₂ x :=
      Finset.sum_congr rfl fun x _ ↦ hpoint x
    _ = ∑ h₁ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set), ∑ x : ZMod p,
          ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set), shiftConjTerm χ h₁ h₂ x :=
      Finset.sum_comm
    _ = ∑ h₁ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
          ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
            ∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Real-valued version of `sum_pow_two_mul_eq_shiftConjTerm`. -/
theorem sum_norm_pow_two_mul_eq_re_shiftConjTerm {p : ℕ} [NeZero p] (χ : MulChar (ZMod p) ℂ)
    (B_set : Finset (ZMod p)) (r : ℕ) :
    (∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r)) =
      ∑ h₁ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
        ∑ h₂ ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set),
          (∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x).re := by
  have h := congrArg Complex.re (sum_pow_two_mul_eq_shiftConjTerm χ B_set r)
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- Predicate characterizing degenerate shift-tuple pairs `(h₁, h₂)` for `χ`. -/
def isDegenerateShiftPair {p r : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) : Prop :=
  ¬ ∃ s ∈ shiftSupport h₁ h₂, χ ^ shiftSignedExp (orderOf χ) h₁ h₂ s ≠ 1

/-- Classical decidability of `isDegenerateShiftPair` for finite shift-tuple filtering. -/
noncomputable local instance decidableIsDegenerateShiftPair {p r : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) : Decidable (isDegenerateShiftPair χ h₁ h₂) := Classical.dec _

/-- Definitional unfolding of `isDegenerateShiftPair`. -/
theorem isDegenerateShiftPair_def {p r : ℕ} (χ : MulChar (ZMod p) ℂ) (h₁ h₂ : Fin r → ZMod p) :
    isDegenerateShiftPair χ h₁ h₂ ↔
      ¬ ∃ s ∈ shiftSupport h₁ h₂, χ ^ shiftSignedExp (orderOf χ) h₁ h₂ s ≠ 1 := Iff.rfl

/-- Empty `0`-tuples of shifts are vacuously degenerate. -/
@[simp] theorem isDegenerateShiftPair_zero_shifts {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin 0 → ZMod p) : isDegenerateShiftPair χ h₁ h₂ := by simp [isDegenerateShiftPair]

/-- For the trivial character `1`, every shift pair `(h₁, h₂)` is degenerate. -/
@[simp] theorem isDegenerateShiftPair_one_char {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) :
    isDegenerateShiftPair (1 : MulChar (ZMod p) ℂ) h₁ h₂ := by simp [isDegenerateShiftPair]

/-- Degeneracy holds iff `orderOf χ` divides `shiftSignedExp (orderOf χ) h₁ h₂ s` on the support.
-/
theorem isDegenerateShiftPair_iff_forall_dvd {p r : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ h₂ : Fin r → ZMod p) :
    isDegenerateShiftPair χ h₁ h₂ ↔
      ∀ s ∈ shiftSupport h₁ h₂, orderOf χ ∣ shiftSignedExp (orderOf χ) h₁ h₂ s := by
  simp only [isDegenerateShiftPair, not_exists, not_and, Classical.not_not,
    orderOf_dvd_iff_pow_eq_one]

/-- Every diagonal shift pair `(h₁, h₁)` is degenerate for every character `χ`. -/
theorem isDegenerateShiftPair_self {p r : ℕ} (χ : MulChar (ZMod p) ℂ)
    (h₁ : Fin r → ZMod p) : isDegenerateShiftPair χ h₁ h₁ := by
  rw [isDegenerateShiftPair_iff_forall_dvd]
  intro s _
  have heq : shiftSignedExp (orderOf χ) h₁ h₁ s =
      orderOf χ * (Finset.univ.filter (fun i ↦ h₁ i = s)).card := by
    rw [shiftSignedExp]
    set c := (Finset.univ.filter (fun i ↦ h₁ i = s)).card
    rw [show c + (orderOf χ - 1) * c = (1 + (orderOf χ - 1)) * c by ring,
      Nat.add_sub_of_le χ.orderOf_pos]
  exact heq ▸ dvd_mul_right _ _

/-- Coordinate multiplicity of `s` in `Fin.append h₁ h₂` equals numerator plus denominator counts.
-/
private lemma card_filter_append_eq_add {p r : ℕ} (h₁ h₂ : Fin r → ZMod p) (s : ZMod p) :
    (Finset.univ.filter (fun k : Fin (r + r) ↦ Fin.append h₁ h₂ k = s)).card =
      (Finset.univ.filter (fun i : Fin r ↦ h₁ i = s)).card +
        (Finset.univ.filter (fun j : Fin r ↦ h₂ j = s)).card := by
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **Coordinate Multiplicity `≥ 2` for Degenerate Shift Pairs**:
When `χ ≠ 1` on `ZMod p` and `(h₁, h₂)` is degenerate, every `s ∈ shiftSupport h₁ h₂` occurs at
least twice across the `2r` coordinates of `Fin.append h₁ h₂`. -/
theorem two_le_card_append_of_degenerate {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (hdeg : ¬ ∃ s ∈ shiftSupport h₁ h₂, χ ^ shiftSignedExp (orderOf χ) h₁ h₂ s ≠ 1)
    {s : ZMod p} (hs : s ∈ shiftSupport h₁ h₂) :
    2 ≤ (Finset.univ.filter (fun k : Fin (r + r) ↦ Fin.append h₁ h₂ k = s)).card := by
  have hd : 2 ≤ orderOf χ := (two_le_orderOf_of_ne_one hχ).1
  have hdvd := (isDegenerateShiftPair_iff_forall_dvd χ h₁ h₂).mp hdeg s hs
  rw [card_filter_append_eq_add]
  set c₁ := (Finset.univ.filter (fun i : Fin r ↦ h₁ i = s)).card
  set c₂ := (Finset.univ.filter (fun j : Fin r ↦ h₂ j = s)).card
  have hpos : 1 ≤ c₁ + c₂ := by
    rcases mem_shiftSupport_iff.mp hs with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hc₁ : 0 < c₁ := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    · have hc₂ : 0 < c₂ := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
  by_contra hlt
  rw [shiftSignedExp] at hdvd
  change orderOf χ ∣ c₁ + (orderOf χ - 1) * c₂ at hdvd
  rcases (show (c₁ = 1 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = 1) by omega) with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · rw [hc₁, hc₂, mul_zero, add_zero] at hdvd
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  · rw [hc₁, hc₂, mul_one, zero_add] at hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < orderOf χ - 1) hdvd
    omega

/-- On any degenerate shift pair `(h₁, h₂)` with `χ ≠ 1`,
`∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x = p - (shiftSupport h₁ h₂).card`. -/
theorem sum_shiftConjTerm_of_degenerate {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ h₂ : Fin r → ZMod p}
    (hdeg : isDegenerateShiftPair χ h₁ h₂) :
    (∑ x : ZMod p, shiftConjTerm χ h₁ h₂ x) = ((p - (shiftSupport h₁ h₂).card : ℕ) : ℂ) := by
  have hd : 2 ≤ orderOf χ := (two_le_orderOf_of_ne_one hχ).1
  have hdvd_all := (isDegenerateShiftPair_iff_forall_dvd χ h₁ h₂).mp hdeg
  let negSupport : Finset (ZMod p) := (shiftSupport h₁ h₂).image (fun s ↦ -s)
  have hval : ∀ x : ZMod p, shiftConjTerm χ h₁ h₂ x = if x ∉ negSupport then 1 else 0 := fun x ↦ by
    rw [shiftConjTerm_eq_prod_shiftSupport hχ]
    by_cases hx : x ∈ negSupport
    · simp only [hx, not_true_eq_false, ↓reduceIte]
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      exact Finset.prod_eq_zero hs (by
        rw [neg_add_cancel, MulChar.map_zero, zero_pow (pos_shiftSignedExp_of_mem hd hs).ne'])
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      refine Finset.prod_eq_one fun s hs ↦ ?_
      have hx_ne : x + s ≠ 0 := fun h0 ↦
        hx (Finset.mem_image.mpr ⟨s, hs, (eq_neg_of_add_eq_zero_left h0).symm⟩)
      rw [← χ.pow_apply' (pos_shiftSignedExp_of_mem hd hs).ne',
        orderOf_dvd_iff_pow_eq_one.mp (hdvd_all s hs), MulChar.one_apply (IsUnit.mk0 _ hx_ne)]
  rw [Finset.sum_congr rfl fun x _ ↦ hval x, Finset.sum_boole,
    show Finset.univ.filter (fun x ↦ x ∉ negSupport) = Finset.univ \ negSupport by
      ext x
      simp,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card p,
    Finset.card_image_of_injective _ neg_injective]

/-- Auxiliary finset of functions `v : Fin n → α` restricted to coordinates `I ⊆ Fin n` (pinned to
`b₀` outside `I`) such that every coordinate `k ∈ I` has fiber size at least `2` inside `I`. -/
private def restrictedTwiceTuples {α : Type*} [DecidableEq α] (n : ℕ) (B_set : Finset α)
    (b₀ : α) (I : Finset (Fin n)) : Finset (Fin n → α) :=
  (Fintype.piFinset (α := Fin n) (fun k ↦ if k ∈ I then B_set else {b₀})).filter
    (fun v : Fin n → α ↦ ∀ k ∈ I, 2 ≤ (I.filter (fun j ↦ v j = v k)).card)

/-- Fiber-peeling recurrence bound on `restrictedTwiceTuples` by strong induction on `I.card`. -/
private lemma card_restrictedTwiceTuples_le {α : Type*} [DecidableEq α] (n : ℕ)
    (B_set : Finset α) {b₀ : α} (hb₀ : b₀ ∈ B_set) :
    ∀ m : ℕ, ∀ I : Finset (Fin n), I.card = m →
      (restrictedTwiceTuples n B_set b₀ I).card ≤ m.factorial * B_set.card ^ (m / 2) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro I hI_card
    rcases m with _ | _ | m'
    · rw [Finset.card_eq_zero.mp hI_card]
      have hsub : restrictedTwiceTuples n B_set b₀ ∅ ⊆ {Function.const (Fin n) b₀} := fun v hv ↦ by
        simp only [restrictedTwiceTuples, Finset.notMem_empty, ↓reduceIte,
          Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton] at hv ⊢
        exact funext hv.1
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have h_empty : restrictedTwiceTuples n B_set b₀ I = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
        rcases Finset.card_pos.mp (by omega : 0 < I.card) with ⟨k₀, hk₀⟩
        have hge2 := (Finset.mem_filter.mp hv).2 k₀ hk₀
        have hle1 : (I.filter (fun j ↦ v j = v k₀)).card ≤ I.card := Finset.card_filter_le _ _
        omega
      simp [h_empty]
    · set m := m' + 2
      have hI_pos : 0 < I.card := by omega
      let k₀ : Fin n := I.min' (Finset.card_pos.mp hI_pos)
      have hk₀ : k₀ ∈ I := Finset.min'_mem I (Finset.card_pos.mp hI_pos)
      have hB_pos : 0 < B_set.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
      let S_sizes : Finset ℕ := Finset.Icc 2 m
      let stitch (K : Finset (Fin n)) (q : α × (Fin n → α)) : Fin n → α :=
        fun k ↦ if k ∈ insert k₀ K then q.1 else q.2 k
      have h_cover : restrictedTwiceTuples n B_set b₀ I ⊆
          S_sizes.biUnion (fun s ↦ ((I.erase k₀).powersetCard (s - 1)).biUnion (fun K ↦
            (B_set ×ˢ restrictedTwiceTuples n B_set b₀ (I \ insert k₀ K)).image (stitch K))) := by
        intro v hv
        simp only [restrictedTwiceTuples, Finset.mem_filter, Fintype.mem_piFinset] at hv
        rcases hv with ⟨hv_dom, hv_twice⟩
        let J : Finset (Fin n) := I.filter (fun j ↦ v j = v k₀)
        let K : Finset (Fin n) := J.erase k₀
        have hk₀_J : k₀ ∈ J := Finset.mem_filter.mpr ⟨hk₀, rfl⟩
        have hJ_eq : insert k₀ K = J := Finset.insert_erase hk₀_J
        have hs_mem : J.card ∈ S_sizes := Finset.mem_Icc.mpr
          ⟨hv_twice k₀ hk₀, hI_card ▸ Finset.card_filter_le _ _⟩
        have hK_mem : K ∈ (I.erase k₀).powersetCard (J.card - 1) :=
          Finset.mem_powersetCard.mpr ⟨fun j hj ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hj).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1⟩,
            Finset.card_erase_of_mem hk₀_J⟩
        let v' : Fin n → α := fun k ↦ if k ∈ I \ J then v k else b₀
        have hv'_mem : v' ∈ restrictedTwiceTuples n B_set b₀ (I \ J) := by
          simp only [restrictedTwiceTuples, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
          · by_cases hkIJ : k ∈ I \ J
            · have hkI : k ∈ I := (Finset.mem_sdiff.mp hkIJ).1
              simpa only [v', hkIJ, hkI, ↓reduceIte] using hv_dom k
            · simp only [v', hkIJ, ↓reduceIte, Finset.mem_singleton]
          · have hkI : k ∈ I := (Finset.mem_sdiff.mp hk).1
            have hv_ne : v k ≠ v k₀ := fun heq ↦
              (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨hkI, heq⟩)
            have hfib_eq :
                (I \ J).filter (fun j ↦ v' j = v' k) = I.filter (fun j ↦ v j = v k) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_sdiff]
              refine ⟨fun ⟨⟨hjI, hj_notJ⟩, hj_eq⟩ ↦ ⟨hjI, ?_⟩, fun ⟨hjI, hj_eq⟩ ↦ ?_⟩
              · have hjIJ : j ∈ I \ J := Finset.mem_sdiff.mpr ⟨hjI, hj_notJ⟩
                simpa only [v', hjIJ, hk, ↓reduceIte] using hj_eq
              · have hj_notJ : j ∉ J := fun hjJ ↦
                  hv_ne (hj_eq.symm.trans (Finset.mem_filter.mp hjJ).2)
                have hjIJ : j ∈ I \ J := Finset.mem_sdiff.mpr ⟨hjI, hj_notJ⟩
                exact ⟨⟨hjI, hj_notJ⟩, by simp only [v', hjIJ, hk, ↓reduceIte, hj_eq]⟩
            exact hfib_eq ▸ hv_twice k hkI
        have hprod_mem : (v k₀, v') ∈
            B_set ×ˢ restrictedTwiceTuples n B_set b₀ (I \ insert k₀ K) :=
          hJ_eq ▸ Finset.mem_product.mpr ⟨by simpa [hk₀] using hv_dom k₀, hv'_mem⟩
        refine Finset.mem_biUnion.mpr ⟨J.card, hs_mem, Finset.mem_biUnion.mpr ⟨K, hK_mem, ?_⟩⟩
        refine Finset.mem_image.mpr ⟨(v k₀, v'), hprod_mem, funext fun k ↦ ?_⟩
        simp only [stitch, hJ_eq]
        by_cases hkJ : k ∈ J
        · simp only [hkJ, ↓reduceIte, ((Finset.mem_filter.mp hkJ).2).symm]
        · simp only [hkJ, ↓reduceIte]
          by_cases hkI : k ∈ I
          · simp only [v', Finset.mem_sdiff.mpr ⟨hkI, hkJ⟩, ↓reduceIte]
          · have hk_notIJ : k ∉ I \ J := fun h ↦ hkI (Finset.mem_sdiff.mp h).1
            simp only [v', hk_notIJ, ↓reduceIte, show v k = b₀ by simpa [hkI] using hv_dom k]
      calc
        (restrictedTwiceTuples n B_set b₀ I).card ≤
            ∑ s ∈ S_sizes, ∑ K ∈ (I.erase k₀).powersetCard (s - 1),
              ((B_set ×ˢ restrictedTwiceTuples n B_set b₀ (I \ insert k₀ K)).image
                (stitch K)).card :=
          le_trans (Finset.card_le_card h_cover)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        _ ≤ ∑ s ∈ S_sizes, ∑ K ∈ (I.erase k₀).powersetCard (s - 1),
              B_set.card * ((m - s).factorial * B_set.card ^ ((m - s) / 2)) := by
          refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun K hK ↦ ?_
          rcases Finset.mem_Icc.mp hs with ⟨hs2, hsm⟩
          rcases Finset.mem_powersetCard.mp hK with ⟨hK_sub, hK_card⟩
          have hins_sub : insert k₀ K ⊆ I := fun j hj ↦ (Finset.mem_insert.mp hj).elim
            (fun h ↦ h ▸ hk₀) (fun hjK ↦ Finset.mem_of_mem_erase (hK_sub hjK))
          have hk₀_notK : k₀ ∉ K := fun h ↦ (Finset.mem_erase.mp (hK_sub h)).1 rfl
          have hcard_rem : (I \ insert k₀ K).card = m - s := by
            rw [Finset.card_sdiff_of_subset hins_sub, hI_card,
              Finset.card_insert_of_notMem hk₀_notK, hK_card]
            omega
          exact le_trans Finset.card_image_le (Finset.card_product _ _ ▸
            Nat.mul_le_mul_left _ (ih (m - s) (by omega) (I \ insert k₀ K) hcard_rem))
        _ ≤ ∑ s ∈ S_sizes,
              Nat.choose (m - 1) (s - 1) * ((m - s).factorial * B_set.card ^ (m / 2)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rcases Finset.mem_Icc.mp hs with ⟨hs2, hsm⟩
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem hk₀,
            hI_card, smul_eq_mul]
          refine Nat.mul_le_mul_left _ ?_
          rw [show B_set.card * ((m - s).factorial * B_set.card ^ ((m - s) / 2)) =
            (m - s).factorial * B_set.card ^ (1 + (m - s) / 2) by
              rw [pow_add, pow_one]
              ring]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos (by omega))
        _ ≤ ∑ _s ∈ S_sizes, (m - 1).factorial * B_set.card ^ (m / 2) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rcases Finset.mem_Icc.mp hs with ⟨hs2, hsm⟩
          have hid := Nat.choose_mul_factorial_mul_factorial (by omega : s - 1 ≤ m - 1)
          rw [show m - 1 - (s - 1) = m - s by omega] at hid
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (hid ▸ Nat.mul_le_mul_right _
            (Nat.le_mul_of_pos_right _ (Nat.factorial_pos (s - 1))))
        _ ≤ m.factorial * B_set.card ^ (m / 2) := by
          rw [Finset.sum_const, smul_eq_mul, show S_sizes.card = m - 1 by
            simp only [S_sizes, Nat.card_Icc]
            omega, ← mul_assoc]
          exact Nat.mul_le_mul_right _ ((Nat.factorial_succ (m' + 1)) ▸
            Nat.mul_le_mul_right _ (by omega : m - 1 ≤ m))

/-- For every `m : ℕ` and `B_set : Finset α`, at most `m.factorial * B_set.card ^ (m / 2)`
functions `v : Fin m → α` in `B_set ^ m` have every fiber of size at least `2`. -/
theorem card_every_value_twice_fin_le {α : Type*} [DecidableEq α] (B_set : Finset α) (m : ℕ) :
    ((Fintype.piFinset (α := Fin m) (fun _ ↦ B_set)).filter
      (fun v : Fin m → α ↦ ∀ k : Fin m,
        2 ≤ (Finset.univ.filter (fun j ↦ v j = v k)).card)).card ≤
      m.factorial * B_set.card ^ (m / 2) := by
  set target : Finset (Fin m → α) :=
    (Fintype.piFinset (α := Fin m) (fun _ ↦ B_set)).filter
      (fun v : Fin m → α ↦ ∀ k : Fin m, 2 ≤ (Finset.univ.filter (fun j ↦ v j = v k)).card)
  by_cases hne : Finset.Nonempty target
  · rcases hne with ⟨v₀, hv₀⟩
    rcases m with _ | m'
    · exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    · have hb₀ : v₀ 0 ∈ B_set := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv₀).1) 0
      have heq : target = restrictedTwiceTuples (m' + 1) B_set (v₀ 0) Finset.univ := by
        ext v
        simp [target, restrictedTwiceTuples]
      rw [heq]
      exact card_restrictedTwiceTuples_le (m' + 1) B_set hb₀ (m' + 1) Finset.univ
        (Finset.card_fin (m' + 1))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma natCard_every_value_twice_eq {α : Type*} [DecidableEq α] (B_set : Finset α)
    (m : ℕ) :
    Nat.card { v : Fin m → α | (∀ k, v k ∈ B_set) ∧
      ∀ a ∈ Set.range v, 2 ≤ (Finset.univ.filter (fun k ↦ v k = a)).card } =
    ((Fintype.piFinset (α := Fin m) (fun _ ↦ B_set)).filter
      (fun v : Fin m → α ↦ ∀ k : Fin m,
        2 ≤ (Finset.univ.filter (fun j ↦ v j = v k)).card)).card := by
  let S : Finset (Fin m → α) :=
    (Fintype.piFinset (α := Fin m) (fun _ ↦ B_set)).filter
      (fun v : Fin m → α ↦ ∀ k : Fin m, 2 ≤ (Finset.univ.filter (fun j ↦ v j = v k)).card)
  have hset : { v : Fin m → α | (∀ k, v k ∈ B_set) ∧
      ∀ a ∈ Set.range v, 2 ≤ (Finset.univ.filter (fun k ↦ v k = a)).card } =
        (S : Set (Fin m → α)) := by
    ext v
    simp only [Set.mem_ofPred, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, S,
      Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
  rw [hset]
  exact Nat.card_eq_finsetCard S

/-- **Combinatorial No-Singleton `2r`-Tuple Bound (`card_every_value_twice_le`)**:
For any `B_set : Finset α` and `r : ℕ`, the number of functions `v : Fin (2 * r) → α` with
`∀ k, v k ∈ B_set` such that every `a ∈ Set.range v` satisfies
`2 ≤ (Finset.univ.filter (fun k ↦ v k = a)).card` is at most `(2 * r).factorial * B_set.card ^ r`.
-/
theorem card_every_value_twice_le {α : Type*} [DecidableEq α] (B_set : Finset α) (r : ℕ) :
    Nat.card { v : Fin (2 * r) → α | (∀ k, v k ∈ B_set) ∧
      ∀ a ∈ Set.range v, 2 ≤ (Finset.univ.filter (fun k ↦ v k = a)).card } ≤
      (2 * r).factorial * B_set.card ^ r := by
  rw [natCard_every_value_twice_eq B_set (2 * r)]
  have h := card_every_value_twice_fin_le B_set (2 * r)
  rwa [Nat.mul_div_right r two_pos] at h

/-- **Sharpness Lower Bound on No-Singleton `2r`-Tuples (`card_pow_le_card_every_value_twice`)**:
Repeating each coordinate of `w : Fin r → α` twice yields `B_set.card ^ r` distinct `2r`-tuples in
which every value occurs at least twice, proving that the exponent `r` on `B_set.card` is sharp. -/
theorem card_pow_le_card_every_value_twice {α : Type*} [DecidableEq α]
    (B_set : Finset α) (r : ℕ) :
    B_set.card ^ r ≤
      Nat.card { v : Fin (2 * r) → α | (∀ k, v k ∈ B_set) ∧
        ∀ a ∈ Set.range v, 2 ≤ (Finset.univ.filter (fun k ↦ v k = a)).card } := by
  rw [natCard_every_value_twice_eq B_set (2 * r)]
  let S : Finset (Fin (2 * r) → α) :=
    (Fintype.piFinset (α := Fin (2 * r)) (fun _ ↦ B_set)).filter
      (fun v : Fin (2 * r) → α ↦ ∀ k : Fin (2 * r),
        2 ≤ (Finset.univ.filter (fun j ↦ v j = v k)).card)
  let dup (w : Fin r → α) : Fin (2 * r) → α :=
    fun k ↦ Fin.append w w (Fin.cast (Nat.two_mul r) k)
  have hdup_inj : Function.Injective dup := fun w₁ w₂ h ↦ funext fun i ↦ by
    have hi := congrFun h (Fin.cast (Nat.two_mul r).symm (Fin.castAdd r i))
    simpa only [dup, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left] using hi
  have hmaps : ∀ w ∈ Fintype.piFinset (α := Fin r) (fun _ ↦ B_set), dup w ∈ S := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, fun k ↦ ?_⟩
    · exact @Fin.addCases r r (fun m ↦ Fin.append w w m ∈ B_set)
        (fun i ↦ (Fin.append_left w w i).symm ▸ Fintype.mem_piFinset.mp hw i)
        (fun j ↦ (Fin.append_right w w j).symm ▸ Fintype.mem_piFinset.mp hw j)
        (Fin.cast (Nat.two_mul r) k)
    · rcases @Fin.addCases r r (fun m ↦ ∃ i : Fin r, Fin.append w w m = w i)
          (fun i ↦ ⟨i, Fin.append_left w w i⟩) (fun j ↦ ⟨j, Fin.append_right w w j⟩)
          (Fin.cast (Nat.two_mul r) k) with ⟨i, hi⟩
      rw [show dup w k = w i from hi]
      let k₁ : Fin (2 * r) := Fin.cast (Nat.two_mul r).symm (Fin.castAdd r i)
      let k₂ : Fin (2 * r) := Fin.cast (Nat.two_mul r).symm (Fin.natAdd r i)
      have hk_ne : k₁ ≠ k₂ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        simp only [k₁, k₂, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
        have hi_lt : i.val < r := i.isLt
        omega
      have hpair_sub : {k₁, k₂} ⊆ Finset.univ.filter (fun m ↦ dup w m = w i) := fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [dup, k₁, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]⟩
        · rw [Finset.mem_singleton.mp hm2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [dup, k₂, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]⟩
      exact le_trans (Finset.card_pair hk_ne).ge (Finset.card_le_card hpair_sub)
  calc
    B_set.card ^ r = (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set)).card := by
      simp [Fintype.card_piFinset]
    _ ≤ S.card := Finset.card_le_card_of_injOn dup hmaps (fun _ _ _ _ h ↦ hdup_inj h)

/-- **Burgess Degenerate Shift-Tuple Bound (`card_degenerate_shift_tuples_le`)**:
For `χ ≠ 1` on `ZMod p` and `B_set : Finset (ZMod p)`, at most `(2 * r).factorial * B_set.card ^ r`
shift pairs `(h₁, h₂) ∈ B_set^r × B_set^r` are degenerate. -/
theorem card_degenerate_shift_tuples_le {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (B_set : Finset (ZMod p)) (r : ℕ) :
    (((Fintype.piFinset (α := Fin r) (fun _ ↦ B_set)) ×ˢ
        (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set))).filter
      (fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦ ¬ ∃ s ∈ shiftSupport h.1 h.2,
        χ ^ shiftSignedExp (orderOf χ) h.1 h.2 s ≠ 1)).card ≤
      (2 * r).factorial * B_set.card ^ r := by
  let pack (h : (Fin r → ZMod p) × (Fin r → ZMod p)) : Fin (2 * r) → ZMod p :=
    fun k ↦ Fin.append h.1 h.2 (Fin.cast (Nat.two_mul r) k)
  have hpack_inj : Function.Injective pack := by
    rintro ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ heq
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · have hi := congrFun heq (Fin.cast (Nat.two_mul r).symm (Fin.castAdd r i))
      simpa only [pack, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left] using hi
    · have hj := congrFun heq (Fin.cast (Nat.two_mul r).symm (Fin.natAdd r j))
      simpa only [pack, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right] using hj
  have hmaps :
      ∀ h ∈ ((Fintype.piFinset (α := Fin r) (fun _ ↦ B_set)) ×ˢ
          (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set))).filter
        (fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦ ¬ ∃ s ∈ shiftSupport h.1 h.2,
          χ ^ shiftSignedExp (orderOf χ) h.1 h.2 s ≠ 1),
        pack h ∈ (Fintype.piFinset (α := Fin (2 * r)) (fun _ ↦ B_set)).filter
          (fun v : Fin (2 * r) → ZMod p ↦ ∀ k : Fin (2 * r),
            2 ≤ (Finset.univ.filter (fun j ↦ v j = v k)).card) := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hh_prod, hh_deg⟩
    rcases Finset.mem_product.mp hh_prod with ⟨hh₁, hh₂⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, fun k ↦ ?_⟩
    · exact @Fin.addCases r r (fun m ↦ Fin.append h.1 h.2 m ∈ B_set)
        (fun i ↦ (Fin.append_left h.1 h.2 i).symm ▸ Fintype.mem_piFinset.mp hh₁ i)
        (fun j ↦ (Fin.append_right h.1 h.2 j).symm ▸ Fintype.mem_piFinset.mp hh₂ j)
        (Fin.cast (Nat.two_mul r) k)
    · have hmem_supp : pack h k ∈ shiftSupport h.1 h.2 :=
        @Fin.addCases r r (fun m ↦ Fin.append h.1 h.2 m ∈ shiftSupport h.1 h.2)
          (fun i ↦ (Fin.append_left h.1 h.2 i).symm ▸ mem_shiftSupport_left h.1 h.2 i)
          (fun j ↦ (Fin.append_right h.1 h.2 j).symm ▸ mem_shiftSupport_right h.1 h.2 j)
          (Fin.cast (Nat.two_mul r) k)
      have h2 := two_le_card_append_of_degenerate hχ hh_deg hmem_supp
      have hcard_eq :
          (Finset.univ.filter (fun m : Fin (2 * r) ↦ pack h m = pack h k)).card =
            (Finset.univ.filter (fun m : Fin (r + r) ↦ Fin.append h.1 h.2 m = pack h k)).card := by
        refine Finset.card_bij (fun m _ ↦ Fin.cast (Nat.two_mul r) m)
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
          (fun _ _ _ _ hm ↦ (Fin.castOrderIso (Nat.two_mul r)).injective hm)
          (fun m hm ↦ ⟨Fin.cast (Nat.two_mul r).symm m, ?_, by simp⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [pack, Fin.cast_cast, Fin.cast_eq_self] using (Finset.mem_filter.mp hm).2
      omega
  have hfin := card_every_value_twice_fin_le B_set (2 * r)
  rw [Nat.mul_div_right r two_pos] at hfin
  exact le_trans (Finset.card_le_card_of_injOn pack hmaps (fun _ _ _ _ heq ↦ hpack_inj heq)) hfin

/-- **Complete Burgess `2r`-th Moment Diagonal / Off-Diagonal Bound**:
Separating degenerate and non-degenerate shift pairs bounds `∑ x, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2*r)`
by `(2 * r)! * |B|^r * p` plus the off-diagonal sum of `‖∑ x, shiftConjTerm χ h.1 h.2 x‖`. -/
theorem sum_norm_pow_two_mul_le_diag_add_offdiag {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (B_set : Finset (ZMod p)) (r : ℕ) :
    (∑ x : ZMod p, ‖∑ b ∈ B_set, χ (x + b)‖ ^ (2 * r)) ≤
      (((2 * r).factorial * B_set.card ^ r * p : ℕ) : ℝ) +
        ∑ h ∈ ((Fintype.piFinset (α := Fin r) (fun _ ↦ B_set)) ×ˢ
            (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set))).filter
          (fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦ ¬ isDegenerateShiftPair χ h.1 h.2),
          ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖ := by
  let P := (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set)) ×ˢ
    (Fintype.piFinset (α := Fin r) (fun _ ↦ B_set))
  let D := P.filter fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦ isDegenerateShiftPair χ h.1 h.2
  let ND := P.filter fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦ ¬ isDegenerateShiftPair χ h.1 h.2
  rw [sum_norm_pow_two_mul_eq_re_shiftConjTerm, ← Finset.sum_product']
  change (∑ h ∈ P, (∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x).re) ≤
    (((2 * r).factorial * B_set.card ^ r * p : ℕ) : ℝ) +
      ∑ h ∈ ND, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖
  have hle_norm : (∑ h ∈ P, (∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x).re) ≤
      ∑ h ∈ P, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖ :=
    Finset.sum_le_sum fun _ _ ↦ Complex.re_le_norm _
  have hsplit := (Finset.sum_filter_add_sum_filter_not P
    (fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦ isDegenerateShiftPair χ h.1 h.2)
    (fun h ↦ ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖)).symm
  have hdiag : (∑ h ∈ D, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖) ≤
      (((2 * r).factorial * B_set.card ^ r * p : ℕ) : ℝ) := by
    calc
      (∑ h ∈ D, ‖∑ x : ZMod p, shiftConjTerm χ h.1 h.2 x‖) ≤ ∑ _h ∈ D, (p : ℝ) :=
        Finset.sum_le_sum fun h hh ↦ by
          rw [sum_shiftConjTerm_of_degenerate hχ (Finset.mem_filter.mp hh).2, Complex.norm_natCast]
          exact_mod_cast Nat.sub_le p (shiftSupport h.1 h.2).card
      _ = (D.card : ℝ) * (p : ℝ) := by simp
      _ ≤ (((2 * r).factorial * B_set.card ^ r : ℕ) : ℝ) * (p : ℝ) := by
        gcongr
        rw [show D = P.filter (fun h : (Fin r → ZMod p) × (Fin r → ZMod p) ↦
            ¬ ∃ s ∈ shiftSupport h.1 h.2, χ ^ shiftSignedExp (orderOf χ) h.1 h.2 s ≠ 1) by
          ext h
          simp [D, isDegenerateShiftPair]]
        exact_mod_cast card_degenerate_shift_tuples_le hχ B_set r
      _ = (((2 * r).factorial * B_set.card ^ r * p : ℕ) : ℝ) := by
        push_cast
        ring
  linarith

/-! ### Section 6: Concrete Unconditional Witnesses and Sharpness Counterexamples -/

/-- Complex-valued Legendre multiplicative character on `ZMod p`. -/
noncomputable def legendreComplexChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Definitional unfolding of `legendreComplexChar`. -/
theorem legendreComplexChar_def (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    legendreComplexChar p x = (quadraticChar (ZMod p) x : ℂ) := rfl

/-- In characteristic `2`, the quadratic character is trivial, so `legendreComplexChar 2 = 1`. -/
@[simp] theorem legendreComplexChar_two : legendreComplexChar 2 = 1 := by
  ext u
  rw [legendreComplexChar_def, MulChar.one_apply_coe,
    quadraticChar_eq_one_of_char_two (ZMod.ringChar_zmod_n 2) u.ne_zero, Int.cast_one]

/-- For every odd prime `p ≠ 2`, `legendreComplexChar p` is nontrivial (`≠ 1`). -/
theorem legendreComplexChar_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreComplexChar p ≠ 1 := by
  rw [legendreComplexChar, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  exact quadraticChar_ne_one ((ZMod.ringChar_zmod_n p).symm ▸ hp)

/-- For every odd prime `p ≠ 2`, `legendreComplexChar p` has exact multiplicative order `2`. -/
theorem orderOf_legendreComplexChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    orderOf (legendreComplexChar p) = 2 :=
  @orderOf_eq_prime_iff _ _ (legendreComplexChar p) 2 ⟨Nat.prime_two⟩ |>.mpr
    ⟨((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one,
      legendreComplexChar_ne_one hp⟩

local instance factPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Concrete Witness 1 (`p = 3, r = 1, n = 2`)**:
Unconditional witness under standard Lean axioms for `shiftSupport`, `shiftSignedExp`,
`isDegenerateShiftPair`, `shiftRatTerm`, `normLiftMulChar` on `GaloisField 3 2`, and sum `-1`. -/
theorem concrete_witness_mod_three_disjoint_shifts :
    let χ := legendreComplexChar 3
    let h₁ : Fin 1 → ZMod 3 := ![0]
    let h₂ : Fin 1 → ZMod 3 := ![1]
    (shiftSupport h₁ h₂).card = 2 ∧
      shiftSignedExp (orderOf χ) h₁ h₂ 0 = 1 ∧
      ¬ isDegenerateShiftPair χ h₁ h₂ ∧
      orderOf (normLiftMulChar (p := 3) (n := 2) χ) = 2 ∧
      (∑ x : ZMod 3, shiftRatTerm χ h₁ h₂ x) = -1 := by
  set χ := legendreComplexChar 3
  set h₁ : Fin 1 → ZMod 3 := ![0]
  set h₂ : Fin 1 → ZMod 3 := ![1]
  have hord : orderOf χ = 2 := orderOf_legendreComplexChar (by decide : (3 : ℕ) ≠ 2)
  have hdisj : ∀ i j : Fin 1, h₁ i ≠ h₂ j := by decide
  have hexp0 : shiftSignedExp (orderOf χ) h₁ h₂ 0 = 1 :=
    shiftSignedExp_of_disjoint_left (orderOf χ) (Function.injective_of_subsingleton h₁) hdisj 0
  have hnondeg : ¬ isDegenerateShiftPair χ h₁ h₂ := fun hd ↦ by
    have hdvd := (isDegenerateShiftPair_iff_forall_dvd χ h₁ h₂).mp hd 0
      (mem_shiftSupport_left h₁ h₂ 0)
    rw [hexp0, hord] at hdvd
    exact absurd hdvd (by decide)
  have hsum : (∑ x : ZMod 3, shiftRatTerm χ h₁ h₂ x) = -1 := by
    have h0 : shiftRatTerm χ h₁ h₂ 0 = 0 := by simpa [h₁] using shiftRatTerm_neg_left χ h₁ h₂ 0
    have h2 : shiftRatTerm χ h₁ h₂ 2 = 0 := by
      rw [show (2 : ZMod 3) = -h₂ 0 by decide]
      exact shiftRatTerm_neg_right χ h₁ h₂ 0
    have h1 : shiftRatTerm χ h₁ h₂ 1 = -1 := by
      rw [shiftRatTerm_def, Fin.prod_univ_one, Fin.prod_univ_one,
        show (1 : ZMod 3) + h₁ 0 = 1 from rfl, show (1 : ZMod 3) + h₂ 0 = 2 from rfl,
        one_div, inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 3) * 2 = 1),
        legendreComplexChar_def,
        quadraticChar_neg_one_iff_not_isSquare.mpr (by decide : ¬ IsSquare (2 : ZMod 3)),
        Int.cast_neg, Int.cast_one]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton, h0, h1, h2]
    ring
  exact ⟨card_shiftSupport_eq_two_mul (Function.injective_of_subsingleton h₁)
    (Function.injective_of_subsingleton h₂) hdisj, hexp0, hnondeg,
    (orderOf_normLiftMulChar χ).trans hord, hsum⟩

/-- **Concrete Witness 2 (`p = 5, r = 2, n = 3`)**:
Unconditional witness under standard Lean axioms on `ZMod 5` and `GaloisField 5 3` for four
distinct shifts `h₁ = ![0, 1]`, `h₂ = ![2, 3]`. -/
theorem concrete_witness_mod_five_four_shifts :
    let χ := legendreComplexChar 5
    let h₁ : Fin 2 → ZMod 5 := ![0, 1]
    let h₂ : Fin 2 → ZMod 5 := ![2, 3]
    (shiftSupport h₁ h₂).card = 4 ∧
      ¬ isDegenerateShiftPair χ h₁ h₂ ∧
      orderOf (normLiftMulChar (p := 5) (n := 3) χ) = 2 ∧
      ¬ ∃ g : Polynomial (GaloisField 5 3),
        (∏ s ∈ shiftSupport h₁ h₂,
          (Polynomial.X + Polynomial.C (algebraMap (ZMod 5) (GaloisField 5 3) s))) = g ^ 2 := by
  set χ := legendreComplexChar 5
  set h₁ : Fin 2 → ZMod 5 := ![0, 1]
  set h₂ : Fin 2 → ZMod 5 := ![2, 3]
  have hord : orderOf χ = 2 := orderOf_legendreComplexChar (by decide : (5 : ℕ) ≠ 2)
  have h₁_inj : Function.Injective h₁ := by decide
  have h₂_inj : Function.Injective h₂ := by decide
  have hdisj : ∀ i j : Fin 2, h₁ i ≠ h₂ j := by decide
  have hnondeg : ¬ isDegenerateShiftPair χ h₁ h₂ := fun hd ↦ by
    have hdvd := (isDegenerateShiftPair_iff_forall_dvd χ h₁ h₂).mp hd (h₁ 0)
      (mem_shiftSupport_left h₁ h₂ 0)
    rw [shiftSignedExp_of_disjoint_left (orderOf χ) h₁_inj hdisj 0, hord] at hdvd
    exact absurd hdvd (by decide)
  refine ⟨card_shiftSupport_eq_two_mul h₁_inj h₂_inj hdisj, hnondeg,
    (orderOf_normLiftMulChar χ).trans hord, fun ⟨g, hg⟩ ↦ ?_⟩
  have hpow1 : (∏ s ∈ shiftSupport h₁ h₂,
      (Polynomial.X + Polynomial.C (algebraMap (ZMod 5) (GaloisField 5 3) s)) ^ 1) = g ^ 2 := by
    simpa using hg
  have hm := monic_prod_X_add_C_pow (shiftSupport h₁ h₂)
    (algebraMap (ZMod 5) (GaloisField 5 3)) (fun _ ↦ 1)
  have hg_ne : g ≠ 0 := fun hg0 ↦ hm.ne_zero (by rw [hpow1, hg0, zero_pow two_ne_zero])
  have hrm1 := rootMultiplicity_prod_X_add_C_pow
    (RingHom.injective (algebraMap (ZMod 5) (GaloisField 5 3)))
    (fun _ ↦ 1) (mem_shiftSupport_left h₁ h₂ 0)
  rw [hpow1, rootMultiplicity_pow_of_ne_zero hg_ne 2
    (-algebraMap (ZMod 5) (GaloisField 5 3) (h₁ 0))] at hrm1
  omega

/-- **Concrete Witness 3 (Genuine `G = 2 > 1` Order Reduction on `ZMod 5`)**:
Unconditional witness under standard Lean axioms constructing `χ : MulChar (ZMod 5) ℂ` of order `4`
with doubled shift exponents `e = 2` on `{0, 1}`, reducing to `orderOf ψ = 2`. -/
theorem concrete_witness_quartic_order_reduction_mod_five :
    ∃ (χ ψ : MulChar (ZMod 5) ℂ) (e' : ZMod 5 → ℕ),
      orderOf χ = 4 ∧
      orderOf ψ = 2 ∧
      (∀ x : ZMod 5, χ x ^ 2 * χ (x + 1) ^ 2 = ψ x ^ e' 0 * ψ (x + 1) ^ e' 1) ∧
      ¬ ∃ g : Polynomial (GaloisField 5 2),
        (Polynomial.X ^ e' 0 * (Polynomial.X + 1) ^ e' 1) = g ^ 2 := by
  have hdvd : 4 ∣ Fintype.card (ZMod 5) - 1 := by rw [ZMod.card 5]
  rcases MulChar.exists_mulChar_orderOf (ZMod 5) hdvd Complex.isPrimitiveRoot_I with ⟨χ, hχ4⟩
  let S : Finset (ZMod 5) := {0, 1}
  set ψ : MulChar (ZMod 5) ℂ := χ ^ 2
  set e' : ZMod 5 → ℕ := fun _ ↦ 1
  have hψ2 : orderOf ψ = 2 := by
    change orderOf (χ ^ 2) = 2
    rw [orderOf_pow_of_dvd two_ne_zero (hχ4 ▸ (by decide : 2 ∣ 4)), hχ4]
  refine ⟨χ, ψ, e', hχ4, hψ2, fun x ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · simp only [ψ, e', pow_one, χ.pow_apply' two_ne_zero]
  · simp only [e', pow_one] at hg
    have hprod : (∏ s ∈ S,
        (Polynomial.X + Polynomial.C (algebraMap (ZMod 5) (GaloisField 5 2) s)) ^ 1) = g ^ 2 := by
      rw [Finset.prod_pair (by decide : (0 : ZMod 5) ≠ 1)]
      simpa using hg
    have hm := monic_prod_X_add_C_pow S (algebraMap (ZMod 5) (GaloisField 5 2)) (fun _ ↦ 1)
    have hg_ne : g ≠ 0 := fun hg0 ↦ hm.ne_zero (by rw [hprod, hg0, zero_pow two_ne_zero])
    have hrm1 := rootMultiplicity_prod_X_add_C_pow
      (RingHom.injective (algebraMap (ZMod 5) (GaloisField 5 2)))
      (fun _ ↦ 1) (by simp [S] : (0 : ZMod 5) ∈ S)
    rw [hprod, rootMultiplicity_pow_of_ne_zero hg_ne 2
      (-algebraMap (ZMod 5) (GaloisField 5 2) 0)] at hrm1
    omega

/-- **Sharpness Counterexample 1a (`sum_shiftRatTerm_self_of_injective`)**:
When `h₂ = h₁` for an injective `r`-tuple `h₁ : Fin r → ZMod p`, the rational shift sum
`∑ x : ZMod p, shiftRatTerm χ h₁ h₁ x` equals `p - r` for every nontrivial `χ ≠ 1` on `ZMod p`. -/
theorem sum_shiftRatTerm_self_of_injective {p r : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {h₁ : Fin r → ZMod p}
    (h₁_inj : Function.Injective h₁) :
    (∑ x : ZMod p, shiftRatTerm χ h₁ h₁ x) = ((p - r : ℕ) : ℂ) := by
  rw [sum_shiftRatTerm_eq_sum_shiftConjTerm,
    sum_shiftConjTerm_of_degenerate hχ (isDegenerateShiftPair_self χ h₁),
    shiftSupport_self, Finset.card_image_of_injective _ h₁_inj, Finset.card_fin]

/-- **Sharpness Counterexample 1b (`exists_prime_shiftRatTerm_diag_gt_weil`)**:
For every `r ≥ 1`, there exist a prime `p`, a nontrivial character `χ : MulChar (ZMod p) ℂ`, and an
injective `r`-tuple `h₁ : Fin r → ZMod p` such that `‖∑ x, shiftRatTerm χ h₁ h₁ x‖ = p - r`
strictly exceeds `(2r - 1) √p`, demonstrating that disjointness / non-degeneracy is indispensable.
-/
theorem exists_prime_shiftRatTerm_diag_gt_weil {r : ℕ} (hr : 1 ≤ r) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (χ : MulChar (ZMod p) ℂ) (h₁ : Fin r → ZMod p),
      χ ≠ 1 ∧ Function.Injective h₁ ∧
        ((2 * r - 1 : ℕ) : ℝ) * Real.sqrt p <
          ‖∑ x : ZMod p, @shiftRatTerm p r hp χ h₁ h₁ x‖ := by
  rcases Nat.exists_infinite_primes ((2 * r + 1) ^ 2) with ⟨p, hp_ge, hp_prime⟩
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_ne2 : p ≠ 2 := by
    have h9 : 9 ≤ (2 * r + 1) ^ 2 := by nlinarith
    omega
  let χ : MulChar (ZMod p) ℂ := legendreComplexChar p
  have hχ_ne : χ ≠ 1 := legendreComplexChar_ne_one hp_ne2
  let h₁ : Fin r → ZMod p := fun i ↦ (i.val : ZMod p)
  have hr_le_p : r ≤ p := by nlinarith
  have h₁_inj : Function.Injective h₁ := fun i j hij ↦ Fin.ext (by
    have hval := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hr_le_p),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hr_le_p)] at hval)
  refine ⟨p, hp_fact, χ, h₁, hχ_ne, h₁_inj, ?_⟩
  rw [sum_shiftRatTerm_self_of_injective hχ_ne h₁_inj, Complex.norm_natCast,
    Nat.cast_sub hr_le_p]
  set u : ℝ := Real.sqrt p
  have hu_sq : u ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hu_ge : 2 * (r : ℝ) + 1 ≤ u := by
    have hcast : (((2 * r + 1) ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    rw [Nat.cast_pow] at hcast
    have h1 : 2 * (r : ℝ) + 1 = Real.sqrt (((2 * r + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Real.sqrt_sq (Nat.cast_nonneg _)]
      push_cast
      ring
    exact h1.trans_le (Real.sqrt_le_sqrt hcast)
  have hsub_cast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  rw [hsub_cast, ← hu_sq]
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

end MultiplicativeShiftSum
