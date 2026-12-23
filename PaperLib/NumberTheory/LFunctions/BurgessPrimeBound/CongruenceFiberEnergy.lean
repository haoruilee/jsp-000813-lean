module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.NormNum.Prime

/-!
# Multiplicative Ratio Fiber Multiplicities and Uniform Congruence Dispersion Bounds

This module develops the multiplicative ratio fiber multiplicity theory and uniform arbitrary-origin
$L^1$, $L^2$, and $2r$-th moment congruence dispersion estimates underlying D. A. Burgess's
amplification method for short character sums modulo a prime $p$. Dilating an integer interval
$(M, M + N] \cap \mathbb{Z}$ across multipliers $a \in [1, A]$ and fibering over modular ratios
$x \equiv n a^{-1} \pmod{p}$ in $\mathbb{Z}/p\mathbb{Z}$, we establish:

1. **Shifted ratio fiber multiplicities (`shiftFiberCount`)**: boundary identities, row
   decomposition, monotonicity, periodicity, reflection, period `N = p`, and origin collapse.
2. **Exact $L^1$ conservation and weighted transfer**: `sum_weighted_shiftFiberCount_semiring`,
   `sum_weighted_shiftFiberCount`, `sum_shiftFiberCount`, and `abs_sum_weighted_shiftFiberCount_le`.
3. **Congruence pair multiplicities and $L^2$ energy (`congruencePairCount`, `shiftFiberEnergy`)**:
   quadruple reduction to $p \mid a_2 n_1 - a_1 n_2$, diagonal, and Cauchy--Schwarz lower bounds.
4. **Iwaniec--Kowalski subtraction**: subtracting a minimal-abscissa basepoint cancels
   $(a_2 - a_1) M$ and bounds `congruencePairCount` uniformly in $M$ when $(a_1 + a_2)(N - 1) < p$.
5. **GCD-stratified harmonic sums, $L^2$ dispersion, and $2r$-moment Hölder amplification**:
   `sum_Icc_gcd_div_le`, `sum_sq_shiftFiberCount_le`, and
   `abs_sum_weighted_shiftFiberCount_pow_two_mul_le`.
6. **Concrete non-vacuity witnesses and sharpness**: unconditional witnesses under standard Lean
   axioms at $p = 7, 13$ ($M = -5$), plus counterexamples when $2 A N < p$ or $A \le N$ is dropped.

## Main declarations

* `BurgessPrimeBound.shiftFiberCount`, `BurgessPrimeBound.sum_shiftFiberCount`,
  `BurgessPrimeBound.sum_weighted_shiftFiberCount`, `BurgessPrimeBound.congruencePairCount`,
  `BurgessPrimeBound.shiftFiberEnergy`, `BurgessPrimeBound.congruencePairCount_le_one_add_div`.
* `BurgessPrimeBound.sum_Icc_gcd_div_le`, `BurgessPrimeBound.sum_sq_shiftFiberCount_le_two`,
  `BurgessPrimeBound.sum_sq_shiftFiberCount_le`,
  `BurgessPrimeBound.abs_sum_weighted_shiftFiberCount_pow_two_mul_le`.
* `BurgessPrimeBound.lt_sum_sq_shiftFiberCount_of_ge_1024`,
  `BurgessPrimeBound.lt_sum_sq_shiftFiberCount_mod_199`,
  `BurgessPrimeBound.lt_sum_sq_shiftFiberCount_mod_557_without_scale_le_len`.

*
  (`\label{subsec:lf-burgess-congruence-fiber-energy}`, D. A. Burgess, *Proc. London Math. Soc.*
  (3) 12, 1962, Lemma 3, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq.
  Publ. 53, 2004, Section 12.4, Lemma 12.7, p. 328):
  - `\label{def:lf-burgess-shift-fiber-count}`: `shiftFiberCount`, `shiftFiberCount_def`.
  - `\label{prop:lf-burgess-shift-fiber-basic}`: `shiftFiberCount_zero_len`,
    `shiftFiberCount_zero_scale`, `shiftFiberCount_eq_sum_Icc`, `shiftFiberCount_mono_scale`,
    `shiftFiberCount_mono_len`, `shiftFiberCount_le_mul`, `shiftFiberCount_add_mul_mod`,
    `shiftFiberCount_neg_origin`, `shiftFiberCount_period`, `shiftFiberCount_neg_one_one_zero`.
  - `\label{thm:lf-burgess-shift-fiber-l1}`: `sum_weighted_shiftFiberCount_semiring`,
    `sum_weighted_shiftFiberCount`, `sum_shiftFiberCount`, `abs_sum_weighted_shiftFiberCount_le`.
  - `\label{def:lf-burgess-congruence-pair-energy}`: `congruencePairCount`,
    `congruencePairCount_def`, `shiftFiberEnergy`, `shiftFiberEnergy_def`.
  - `\label{prop:lf-burgess-energy-reduction}`: `congruencePairCount_zero_len`,
    `congruencePairCount_zero_scales`, `congruencePairCount_comm`,
    `congruencePairCount_add_mul_mod`, `le_congruencePairCount_self`,
    `congruencePairCount_self_eq`, `shiftFiberEnergy_zero_len`, `shiftFiberEnergy_zero_scale`,
    `shiftFiberEnergy_add_mul_mod`, `shiftFiberEnergy_neg_origin`, `shiftFiberEnergy_period`,
    `shiftFiberEnergy_eq_sum_congruencePairCount`, `mul_le_shiftFiberEnergy`,
    `sq_div_prime_le_shiftFiberEnergy`.
  - `\label{lem:lf-burgess-pair-subtraction}`: `congruencePairCount_le_one_add_div`,
    `congruencePairCount_le_one_add_nat_div`, `congruencePairCount_cast_le`.
  - `\label{lem:lf-burgess-harmonic-gcd}`: `sum_Icc_inv_le_one_add_log`,
    `log_add_one_le_sum_Icc_one_div`, `sum_Icc_gcd_div_le`.
  - `\label{thm:lf-burgess-shift-fiber-l2}`: `sum_sq_shiftFiberCount_le_two`,
    `sum_sq_shiftFiberCount_le`, `sq_sum_weighted_shiftFiberCount_le`,
    `abs_sum_weighted_shiftFiberCount_pow_two_mul_le`.
  - `\label{prop:lf-burgess-witnesses-sharpness}`: `shiftFiberCount_mod_seven_witness`,
    `shiftFiberCount_mod_thirteen_shifted_witness`, `congruencePairCount_mod_seven_witness`,
    `congruencePairCount_mod_thirteen_witness`, `shiftFiberEnergy_mod_seven_witness`,
    `shiftFiberEnergy_mod_thirteen_shifted_witness`, `lt_sum_sq_shiftFiberCount_of_ge_1024`,
    `lt_sum_sq_shiftFiberCount_mod_199`,
    `lt_sum_sq_shiftFiberCount_mod_557_without_scale_le_len`.
-/

@[expose] public section

namespace BurgessPrimeBound

/-! ### Section 1: Shifted Ratio Fiber Multiplicities -/

/-- For a modulus `p : ℕ`, an interval origin `M : ℤ`, an interval length `N : ℕ`, a multiplier
scale `A : ℕ`, and a residue class `x : ZMod p`, `shiftFiberCount p M N A x` is the number of pairs
`(a, n) ∈ [1, A] × (M, M + N]` satisfying `(n : ZMod p) = (a : ZMod p) * x`. -/
def shiftFiberCount (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) : ℕ :=
  ((Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
    fun an : ℕ × ℤ ↦ (an.2 : ZMod p) = (an.1 : ZMod p) * x).card

/-- Definitional unfolding of `shiftFiberCount`. -/
theorem shiftFiberCount_def (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) :
    shiftFiberCount p M N A x =
      ((Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
        fun an : ℕ × ℤ ↦ (an.2 : ZMod p) = (an.1 : ZMod p) * x).card := rfl

private lemma Ioc_add_natCast_eq_image_Icc (M : ℤ) (N : ℕ) :
    Finset.Ioc M (M + (N : ℤ)) = (Finset.Icc 1 N).image (fun u : ℕ ↦ M + (u : ℤ)) := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨_, _⟩ ↦ ⟨(n - M).toNat, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
  rintro ⟨u, ⟨_, _⟩, rfl⟩
  omega

private lemma card_Ioc_add_natCast (M : ℤ) (N : ℕ) :
    (Finset.Ioc M (M + (N : ℤ))).card = N := by
  have hinj : Function.Injective (fun u : ℕ ↦ M + (u : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)
  rw [Ioc_add_natCast_eq_image_Icc, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

private lemma card_Icc_one (A : ℕ) : (Finset.Icc 1 A).card = A := by
  rw [Nat.card_Icc]
  omega

@[simp]
theorem shiftFiberCount_zero_len (p : ℕ) (M : ℤ) (A : ℕ) (x : ZMod p) :
    shiftFiberCount p M 0 A x = 0 := by simp [shiftFiberCount]

@[simp]
theorem shiftFiberCount_zero_scale (p : ℕ) (M : ℤ) (N : ℕ) (x : ZMod p) :
    shiftFiberCount p M N 0 x = 0 := by simp [shiftFiberCount]

/-- Row-by-row decomposition of `shiftFiberCount` over multipliers `a ∈ Finset.Icc 1 A`. -/
theorem shiftFiberCount_eq_sum_Icc (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) :
    shiftFiberCount p M N A x =
      ∑ a ∈ Finset.Icc 1 A,
        ((Finset.Ioc M (M + (N : ℤ))).filter fun n : ℤ ↦ (n : ZMod p) = (a : ZMod p) * x).card := by
  rw [shiftFiberCount_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

/-- `shiftFiberCount` is monotone in the multiplier scale `A`. -/
theorem shiftFiberCount_mono_scale (p : ℕ) (M : ℤ) (N : ℕ) {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂)
    (x : ZMod p) :
    shiftFiberCount p M N A₁ x ≤ shiftFiberCount p M N A₂ x := by
  rw [shiftFiberCount_def, shiftFiberCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product_left (Finset.Icc_subset_Icc_right hA)))

/-- `shiftFiberCount` is monotone in the interval length `N`. -/
theorem shiftFiberCount_mono_len (p : ℕ) (M : ℤ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (A : ℕ) (x : ZMod p) :
    shiftFiberCount p M N₁ A x ≤ shiftFiberCount p M N₂ A x := by
  rw [shiftFiberCount_def, shiftFiberCount_def]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.product_subset_product_right (Finset.Ioc_subset_Ioc_right (by omega))

/-- Trivial upper bound `shiftFiberCount p M N A x ≤ A * N` valid for all parameters. -/
theorem shiftFiberCount_le_mul (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) :
    shiftFiberCount p M N A x ≤ A * N := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, card_Icc_one, card_Ioc_add_natCast]

/-- Shifting the interval origin `M` by any integer multiple `k * p` of the modulus `p` leaves
`shiftFiberCount` unchanged. -/
theorem shiftFiberCount_add_mul_mod (p : ℕ) (M k : ℤ) (N A : ℕ) (x : ZMod p) :
    shiftFiberCount p (M + k * (p : ℤ)) N A x = shiftFiberCount p M N A x := by
  rw [shiftFiberCount_eq_sum_Icc, shiftFiberCount_eq_sum_Icc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.card_bij (fun n _ ↦ n - k * (p : ℤ)) (fun n hn ↦ ?_)
    (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero]
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    refine ⟨m + k * (p : ℤ), ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩

/-- Reflection symmetry of `shiftFiberCount` under negating both `(M, M + N]` to
`(-M - N - 1, -M - 1]` and `x` to `-x`. -/
theorem shiftFiberCount_neg_origin (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) :
    shiftFiberCount p (-M - (N : ℤ) - 1) N A (-x) = shiftFiberCount p M N A x := by
  rw [shiftFiberCount_eq_sum_Icc, shiftFiberCount_eq_sum_Icc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.card_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
  · rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_neg, hn.2, mul_neg, neg_neg]
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    refine ⟨-m, ?_, neg_neg m⟩
    rw [Finset.mem_filter, Finset.mem_Ioc, Int.cast_neg, hm.2, mul_neg]
    exact ⟨⟨by omega, by omega⟩, rfl⟩

private lemma card_filter_Ioc_period (p : ℕ) [NeZero p] (M : ℤ) (y : ZMod p) :
    ((Finset.Ioc M (M + (p : ℤ))).filter fun n : ℤ ↦ (n : ZMod p) = y).card = 1 := by
  let z : ZMod p := y - ((M + 1 : ℤ) : ZMod p)
  have hz_lt : z.val < p := ZMod.val_lt z
  let n₀ : ℤ := M + 1 + (z.val : ℤ)
  suffices hset : ((Finset.Ioc M (M + (p : ℤ))).filter fun n : ℤ ↦ (n : ZMod p) = y) = {n₀} by
    rw [hset, Finset.card_singleton]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hmod⟩
    have hdiff : ((n - n₀ : ℤ) : ZMod p) = 0 := by
      simp only [n₀, z, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast,
        ZMod.natCast_zmod_val, hmod]
      ring
    have hdvd : (p : ℤ) ∣ n - n₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - n₀) p).mp hdiff
    have habs : |n - n₀| < (p : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hzero : n - n₀ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega
  · rintro rfl
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simp only [n₀, z, Int.cast_add, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- Over a complete period `N = p` with `p ≠ 0`, every residue class `x : ZMod p` occurs with
exact multiplicity `A` regardless of the origin `M : ℤ`. -/
theorem shiftFiberCount_period (p : ℕ) [NeZero p] (M : ℤ) (A : ℕ) (x : ZMod p) :
    shiftFiberCount p M p A x = A := by
  rw [shiftFiberCount_eq_sum_Icc]
  have hrow : ∀ a ∈ Finset.Icc 1 A,
      ((Finset.Ioc M (M + (p : ℤ))).filter
        fun n : ℤ ↦ (n : ZMod p) = (a : ZMod p) * x).card = 1 :=
    fun a _ ↦ card_filter_Ioc_period p M ((a : ZMod p) * x)
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one, card_Icc_one]

/-- When `M = -1` and `N = 1`, the interval `Ioc (-1) 0 = {0}` consists solely of `0`, so every
multiplier `a ∈ [1, A]` lands on the zero fiber `x = 0`, producing multiplicity `A`. -/
theorem shiftFiberCount_neg_one_one_zero (p : ℕ) (A : ℕ) :
    shiftFiberCount p (-1) 1 A 0 = A := by
  rw [shiftFiberCount_eq_sum_Icc]
  have hIoc : Finset.Ioc (-1 : ℤ) (-1 + ((1 : ℕ) : ℤ)) = {0} := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  rw [hIoc]
  have hrow : ∀ a ∈ Finset.Icc 1 A,
      (({0} : Finset ℤ).filter fun n : ℤ ↦ (n : ZMod p) = (a : ZMod p) * 0).card = 1 := by
    intro _ _
    simp only [mul_zero, Finset.filter_singleton, Int.cast_zero, ↓reduceIte, Finset.card_singleton]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one, card_Icc_one]

/-! ### Section 2: $L^1$ Fiber Conservation and Weighted Ratio Transfer -/

private lemma natCast_zmod_ne_zero_of_mem_Icc {p A a : ℕ} [Fact p.Prime]
    (hAp : A < p) (ha : a ∈ Finset.Icc 1 A) : (a : ZMod p) ≠ 0 := by
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haA⟩
  intro hzero
  have hple : p ≤ a := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a p).mp hzero)
  omega

private lemma zmod_eq_mul_iff_eq_mul_inv {p : ℕ} [Fact p.Prime] {a : ℕ}
    (ha : (a : ZMod p) ≠ 0) (n : ℤ) (x : ZMod p) :
    (n : ZMod p) = (a : ZMod p) * x ↔ x = (n : ZMod p) * ((a : ZMod p))⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mul_comm (a : ZMod p) x, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  · rw [h, ← mul_assoc, mul_comm (a : ZMod p) (n : ZMod p), mul_assoc, mul_inv_cancel₀ ha, mul_one]

/-- Semiring-valued weighted fiber-transfer identity: for prime `p`, `A < p`, and any weight
`G : ZMod p → R` into a semiring `R`, summing `G (n * a⁻¹)` over `(a, n) ∈ [1, A] × (M, M + N]`
equals summing `shiftFiberCount p M N A x * G x` over `x : ZMod p`. -/
theorem sum_weighted_shiftFiberCount_semiring {R : Type*} [Semiring R]
    {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ) {A : ℕ} (hAp : A < p) (G : ZMod p → R) :
    ∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        G ((n : ZMod p) * ((a : ZMod p))⁻¹) =
      ∑ x : ZMod p, (shiftFiberCount p M N A x : R) * G x := by
  symm
  calc
    ∑ x : ZMod p, (shiftFiberCount p M N A x : R) * G x
      = ∑ x : ZMod p,
          (∑ an ∈ Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ)),
            if (an.2 : ZMod p) = (an.1 : ZMod p) * x then (1 : R) else 0) * G x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [shiftFiberCount_def, Finset.card_filter, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs
        · exact Nat.cast_one
        · exact Nat.cast_zero
    _ = ∑ x : ZMod p, ∑ an ∈ Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ)),
          if (an.2 : ZMod p) = (an.1 : ZMod p) * x then G x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs
        · exact one_mul (G x)
        · exact zero_mul (G x)
    _ = ∑ an ∈ Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ)), ∑ x : ZMod p,
          if (an.2 : ZMod p) = (an.1 : ZMod p) * x then G x else 0 := Finset.sum_comm
    _ = ∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          G ((n : ZMod p) * ((a : ZMod p))⁻¹) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha0 : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_mem_Icc hAp ha
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp_rw [zmod_eq_mul_iff_eq_mul_inv ha0 n]
        exact Fintype.sum_ite_eq' ((n : ZMod p) * ((a : ZMod p))⁻¹) G

/-- Real-valued weighted ratio fiber-transfer identity: for prime `p`, `A < p`, and any function
`G : ZMod p → ℝ`, the double sum of `G (n * a⁻¹)` over `a ∈ [1, A]` and `n ∈ (M, M + N]` equals
the fiber-multiplicity weighted sum over `ZMod p`. -/
theorem sum_weighted_shiftFiberCount {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) (G : ZMod p → ℝ) :
    ∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        G ((n : ZMod p) * ((a : ZMod p))⁻¹) =
      ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * G x :=
  sum_weighted_shiftFiberCount_semiring M N hAp G

/-- Exact $L^1$ fiber conservation: for prime `p` and `A < p`, the total multiplicity of
`shiftFiberCount p M N A` across `ZMod p` equals `A * N` uniformly in `M : ℤ`. -/
theorem sum_shiftFiberCount {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) :
    ∑ x : ZMod p, shiftFiberCount p M N A x = A * N := by
  have h := sum_weighted_shiftFiberCount_semiring M N hAp (fun _ : ZMod p ↦ (1 : ℕ))
  simpa [card_Ioc_add_natCast, card_Icc_one] using h.symm

/-- $L^1$--$L^\infty$ triangle inequality bound for weighted ratio sums via fiber conservation. -/
theorem abs_sum_weighted_shiftFiberCount_le {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) (G : ZMod p → ℝ) {B : ℝ} (hB : ∀ x : ZMod p, |G x| ≤ B) :
    |∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        G ((n : ZMod p) * ((a : ZMod p))⁻¹)| ≤ (A : ℝ) * (N : ℝ) * B := by
  rw [sum_weighted_shiftFiberCount M N hAp G]
  calc
    |∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * G x|
      ≤ ∑ x : ZMod p, |(shiftFiberCount p M N A x : ℝ) * G x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * |G x| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * B :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hB x) (Nat.cast_nonneg _)
    _ = (A : ℝ) * (N : ℝ) * B := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_shiftFiberCount M N hAp, Nat.cast_mul]

/-! ### Section 3: Congruence Pair Multiplicities and $L^2$ Fiber Energy -/

/-- For a modulus `p : ℕ`, origin `M : ℤ`, length `N : ℕ`, and multipliers `a₁, a₂ : ℕ`,
`congruencePairCount p M N a₁ a₂` counts ordered pairs `(n₁, n₂) ∈ (M, M + N] × (M, M + N]`
satisfying the linear congruence `a₂ * n₁ ≡ a₁ * n₂ (mod p)`. -/
def congruencePairCount (p : ℕ) (M : ℤ) (N a₁ a₂ : ℕ) : ℕ :=
  ((Finset.Ioc M (M + (N : ℤ)) ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
    fun nn : ℤ × ℤ ↦ ((p : ℤ) ∣ (a₂ : ℤ) * nn.1 - (a₁ : ℤ) * nn.2)).card

/-- Definitional unfolding of `congruencePairCount`. -/
theorem congruencePairCount_def (p : ℕ) (M : ℤ) (N a₁ a₂ : ℕ) :
    congruencePairCount p M N a₁ a₂ =
      ((Finset.Ioc M (M + (N : ℤ)) ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
        fun nn : ℤ × ℤ ↦ ((p : ℤ) ∣ (a₂ : ℤ) * nn.1 - (a₁ : ℤ) * nn.2)).card := rfl

@[simp]
theorem congruencePairCount_zero_len (p : ℕ) (M : ℤ) (a₁ a₂ : ℕ) :
    congruencePairCount p M 0 a₁ a₂ = 0 := by simp [congruencePairCount]

@[simp]
theorem congruencePairCount_zero_scales (p : ℕ) (M : ℤ) (N : ℕ) :
    congruencePairCount p M N 0 0 = N ^ 2 := by
  rw [congruencePairCount_def]
  have htrue :
      ((Finset.Ioc M (M + (N : ℤ)) ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
        fun nn : ℤ × ℤ ↦ ((p : ℤ) ∣ ((0 : ℕ) : ℤ) * nn.1 - ((0 : ℕ) : ℤ) * nn.2)) =
      Finset.Ioc M (M + (N : ℤ)) ×ˢ Finset.Ioc M (M + (N : ℤ)) := by
    ext nn
    simp
  rw [htrue, Finset.card_product, card_Ioc_add_natCast, sq]

/-- `congruencePairCount` is symmetric under swapping `a₁` and `a₂`. -/
theorem congruencePairCount_comm (p : ℕ) (M : ℤ) (N a₁ a₂ : ℕ) :
    congruencePairCount p M N a₁ a₂ = congruencePairCount p M N a₂ a₁ := by
  rw [congruencePairCount_def, congruencePairCount_def]
  refine Finset.card_bij (fun nn _ ↦ (nn.2, nn.1)) (fun nn hnn ↦ ?_) (fun _ _ _ _ h ↦ ?_) ?_
  · rw [Finset.mem_filter, Finset.mem_product] at hnn ⊢
    have hneg : (a₁ : ℤ) * nn.2 - (a₂ : ℤ) * nn.1 = -((a₂ : ℤ) * nn.1 - (a₁ : ℤ) * nn.2) := by ring
    exact ⟨⟨hnn.1.2, hnn.1.1⟩, hneg ▸ dvd_neg.mpr hnn.2⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro mm hmm
    rw [Finset.mem_filter, Finset.mem_product] at hmm
    refine ⟨(mm.2, mm.1), ?_, Prod.mk.eta⟩
    rw [Finset.mem_filter, Finset.mem_product]
    have hneg : (a₂ : ℤ) * mm.2 - (a₁ : ℤ) * mm.1 = -((a₁ : ℤ) * mm.1 - (a₂ : ℤ) * mm.2) := by ring
    exact ⟨⟨hmm.1.2, hmm.1.1⟩, hneg ▸ dvd_neg.mpr hmm.2⟩

/-- Shifting `M` by any integer multiple of `p` preserves `congruencePairCount`. -/
theorem congruencePairCount_add_mul_mod (p : ℕ) (M k : ℤ) (N a₁ a₂ : ℕ) :
    congruencePairCount p (M + k * (p : ℤ)) N a₁ a₂ = congruencePairCount p M N a₁ a₂ := by
  rw [congruencePairCount_def, congruencePairCount_def]
  refine Finset.card_bij (fun nn _ ↦ (nn.1 - k * (p : ℤ), nn.2 - k * (p : ℤ)))
    (fun nn hnn ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun mm hmm ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hnn ⊢
    rcases hnn with ⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, hdvd⟩
    have hrel : (a₂ : ℤ) * (nn.1 - k * (p : ℤ)) - (a₁ : ℤ) * (nn.2 - k * (p : ℤ)) =
        ((a₂ : ℤ) * nn.1 - (a₁ : ℤ) * nn.2) - (p : ℤ) * (((a₂ : ℤ) - (a₁ : ℤ)) * k) := by ring
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      hrel ▸ dvd_sub hdvd (dvd_mul_right (p : ℤ) _)⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hmm
    rcases hmm with ⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, hdvd⟩
    refine ⟨(mm.1 + k * (p : ℤ), mm.2 + k * (p : ℤ)), ?_, Prod.ext (by omega) (by omega)⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc]
    have hrel : (a₂ : ℤ) * (mm.1 + k * (p : ℤ)) - (a₁ : ℤ) * (mm.2 + k * (p : ℤ)) =
        ((a₂ : ℤ) * mm.1 - (a₁ : ℤ) * mm.2) + (p : ℤ) * (((a₂ : ℤ) - (a₁ : ℤ)) * k) := by ring
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      hrel ▸ dvd_add hdvd (dvd_mul_right (p : ℤ) _)⟩

/-- Every diagonal pair `(n, n)` with `n ∈ (M, M + N]` satisfies `p ∣ a * n - a * n`, giving
`N ≤ congruencePairCount p M N a a`. -/
theorem le_congruencePairCount_self (p : ℕ) (M : ℤ) (N a : ℕ) :
    N ≤ congruencePairCount p M N a a := by
  rw [congruencePairCount_def]
  conv_lhs => rw [← card_Ioc_add_natCast M N]
  refine Finset.card_le_card_of_injOn (fun n : ℤ ↦ (n, n)) (fun n hn ↦ ?_)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
  rw [Finset.mem_coe] at hn ⊢
  simp only [Finset.mem_filter, Finset.mem_product, sub_self, dvd_zero]
  exact ⟨⟨hn, hn⟩, trivial⟩

/-- When `p` is prime, `1 ≤ a < p`, and `N ≤ p`, the only solutions to `a * n₁ ≡ a * n₂ (mod p)`
with `n₁, n₂ ∈ (M, M + N]` are the diagonal pairs `n₁ = n₂`, so
`congruencePairCount p M N a a = N`. -/
theorem congruencePairCount_self_eq {p : ℕ} [Fact p.Prime] (M : ℤ) {N a : ℕ}
    (ha1 : 1 ≤ a) (hap : a < p) (hNp : N ≤ p) :
    congruencePairCount p M N a a = N := by
  apply le_antisymm _ (le_congruencePairCount_self p M N a)
  rw [congruencePairCount_def]
  conv_rhs => rw [← card_Ioc_add_natCast M N]
  refine Finset.card_le_card_of_injOn Prod.fst (fun nn hnn ↦ ?_) (fun x hx y hy hfst ↦ ?_)
  · rw [Finset.mem_coe] at hnn ⊢
    exact (Finset.mem_product.mp (Finset.mem_of_mem_filter _ hnn)).1
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
    have ha0 : (a : ZMod p) ≠ 0 := fun hzero ↦ by
      have hple : p ≤ a := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a p).mp hzero)
      omega
    have hpair_eq : ∀ z : ℤ × ℤ,
        z.1 ∈ Finset.Ioc M (M + (N : ℤ)) → z.2 ∈ Finset.Ioc M (M + (N : ℤ)) →
          ((p : ℤ) ∣ (a : ℤ) * z.1 - (a : ℤ) * z.2) → z.1 = z.2 := by
      intro z hz1 hz2 hzdvd
      have hz : (((a : ℤ) * z.1 - (a : ℤ) * z.2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hzdvd
      have hmul : (a : ZMod p) * ((z.1 - z.2 : ℤ) : ZMod p) = 0 := by simpa [mul_sub] using hz
      have hdvd : (p : ℤ) ∣ z.1 - z.2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp hmul).resolve_left ha0)
      rw [Finset.mem_Ioc] at hz1 hz2
      have hsub0 : z.1 - z.2 = 0 :=
        Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    have hx_eq : x.1 = x.2 := hpair_eq x hx.1.1 hx.1.2 hx.2
    have hy_eq : y.1 = y.2 := hpair_eq y hy.1.1 hy.1.2 hy.2
    exact Prod.ext hfst (by omega)

/-- The integer $L^2$ congruence fiber energy `∑ x : ZMod p, shiftFiberCount p M N A x ^ 2` for a
nonzero modulus `p`. -/
def shiftFiberEnergy (p : ℕ) [NeZero p] (M : ℤ) (N A : ℕ) : ℕ :=
  ∑ x : ZMod p, shiftFiberCount p M N A x ^ 2

/-- Definitional unfolding of `shiftFiberEnergy`. -/
theorem shiftFiberEnergy_def (p : ℕ) [NeZero p] (M : ℤ) (N A : ℕ) :
    shiftFiberEnergy p M N A = ∑ x : ZMod p, shiftFiberCount p M N A x ^ 2 := rfl

@[simp]
theorem shiftFiberEnergy_zero_len (p : ℕ) [NeZero p] (M : ℤ) (A : ℕ) :
    shiftFiberEnergy p M 0 A = 0 := by simp [shiftFiberEnergy]

@[simp]
theorem shiftFiberEnergy_zero_scale (p : ℕ) [NeZero p] (M : ℤ) (N : ℕ) :
    shiftFiberEnergy p M N 0 = 0 := by simp [shiftFiberEnergy]

/-- `shiftFiberEnergy` is periodic in the origin `M` with period `p`. -/
theorem shiftFiberEnergy_add_mul_mod (p : ℕ) [NeZero p] (M k : ℤ) (N A : ℕ) :
    shiftFiberEnergy p (M + k * (p : ℤ)) N A = shiftFiberEnergy p M N A := by
  simp_rw [shiftFiberEnergy_def, shiftFiberCount_add_mul_mod]

/-- `shiftFiberEnergy` is invariant under reflecting `(M, M + N]` to `(-M - N - 1, -M - 1]`. -/
theorem shiftFiberEnergy_neg_origin (p : ℕ) [NeZero p] (M : ℤ) (N A : ℕ) :
    shiftFiberEnergy p (-M - (N : ℤ) - 1) N A = shiftFiberEnergy p M N A := by
  rw [shiftFiberEnergy_def, shiftFiberEnergy_def]
  refine (Equiv.sum_comp (Equiv.neg (ZMod p))
    (fun x : ZMod p ↦ shiftFiberCount p (-M - (N : ℤ) - 1) N A x ^ 2)).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.neg_apply, shiftFiberCount_neg_origin]

/-- Over a complete residue period `N = p`, `shiftFiberEnergy p M p A = p * A ^ 2` for every
origin `M : ℤ`. -/
theorem shiftFiberEnergy_period (p : ℕ) [NeZero p] (M : ℤ) (A : ℕ) :
    shiftFiberEnergy p M p A = p * A ^ 2 := by
  simp [shiftFiberEnergy_def, shiftFiberCount_period, ZMod.card]

private lemma inv_ratio_eq_iff_dvd {p : ℕ} [Fact p.Prime] {a₁ a₂ : ℕ}
    (ha₁ : (a₁ : ZMod p) ≠ 0) (ha₂ : (a₂ : ZMod p) ≠ 0) (n₁ n₂ : ℤ) :
    (n₁ : ZMod p) * ((a₁ : ZMod p))⁻¹ = (n₂ : ZMod p) * ((a₂ : ZMod p))⁻¹ ↔
      ((p : ℤ) ∣ (a₂ : ℤ) * n₁ - (a₁ : ℤ) * n₂) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  constructor
  · intro h
    calc
      (a₂ : ZMod p) * (n₁ : ZMod p)
        = (a₂ : ZMod p) * ((n₁ : ZMod p) * ((a₁ : ZMod p))⁻¹) * (a₁ : ZMod p) := by
          rw [mul_assoc, inv_mul_cancel_right₀ ha₁]
      _ = ((a₂ : ZMod p) * ((a₂ : ZMod p))⁻¹) * ((a₁ : ZMod p) * (n₂ : ZMod p)) := by
          rw [h]
          ring
      _ = (a₁ : ZMod p) * (n₂ : ZMod p) := by rw [mul_inv_cancel₀ ha₂, one_mul]
  · intro h
    calc
      (n₁ : ZMod p) * ((a₁ : ZMod p))⁻¹
        = ((a₂ : ZMod p))⁻¹ * ((a₂ : ZMod p) * (n₁ : ZMod p)) * ((a₁ : ZMod p))⁻¹ := by
          rw [inv_mul_cancel_left₀ ha₂]
      _ = ((n₂ : ZMod p) * ((a₂ : ZMod p))⁻¹) * ((a₁ : ZMod p) * ((a₁ : ZMod p))⁻¹) := by
          rw [h]
          ring
      _ = (n₂ : ZMod p) * ((a₂ : ZMod p))⁻¹ := by rw [mul_inv_cancel₀ ha₁, mul_one]

/-- Fiber-to-pair identity: for prime `p` and `A < p`, the $L^2$ congruence fiber energy equals
the double sum of `congruencePairCount p M N a₁ a₂` over `1 ≤ a₁, a₂ ≤ A`. -/
theorem shiftFiberEnergy_eq_sum_congruencePairCount {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) :
    shiftFiberEnergy p M N A =
      ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, congruencePairCount p M N a₁ a₂ := by
  let S := Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ))
  have hexpand : shiftFiberEnergy p M N A = ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ x : ZMod p,
      (if (p₁.2 : ZMod p) = (p₁.1 : ZMod p) * x then 1 else 0) *
        (if (p₂.2 : ZMod p) = (p₂.1 : ZMod p) * x then 1 else 0) := by
    rw [shiftFiberEnergy_def]
    calc ∑ x : ZMod p, shiftFiberCount p M N A x ^ 2 = ∑ x : ZMod p,
            (∑ p₁ ∈ S, if (p₁.2 : ZMod p) = (p₁.1 : ZMod p) * x then 1 else 0) *
              (∑ p₂ ∈ S, if (p₂.2 : ZMod p) = (p₂.1 : ZMod p) * x then 1 else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [sq, shiftFiberCount_def, Finset.card_filter]
      _ = ∑ x : ZMod p, ∑ p₁ ∈ S, ∑ p₂ ∈ S,
            (if (p₁.2 : ZMod p) = (p₁.1 : ZMod p) * x then 1 else 0) *
              (if (p₂.2 : ZMod p) = (p₂.1 : ZMod p) * x then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul_sum _ _ _ _
      _ = ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ x : ZMod p,
            (if (p₁.2 : ZMod p) = (p₁.1 : ZMod p) * x then 1 else 0) *
              (if (p₂.2 : ZMod p) = (p₂.1 : ZMod p) * x then 1 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hexpand, Finset.sum_product]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  have ha₁0 : (a₁ : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_mem_Icc hAp ha₁
  trans ∑ a₂ ∈ Finset.Icc 1 A, ∑ n₁ ∈ Finset.Ioc M (M + (N : ℤ)),
    ∑ n₂ ∈ Finset.Ioc M (M + (N : ℤ)), ∑ x : ZMod p,
      (if (n₁ : ZMod p) = (a₁ : ZMod p) * x then 1 else 0) *
        (if (n₂ : ZMod p) = (a₂ : ZMod p) * x then 1 else 0)
  · dsimp only [S]
    simp_rw [Finset.sum_product]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    have ha₂0 : (a₂ : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_mem_Icc hAp ha₂
    rw [congruencePairCount_def, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    let r₁ : ZMod p := (n₁ : ZMod p) * ((a₁ : ZMod p))⁻¹
    let r₂ : ZMod p := (n₂ : ZMod p) * ((a₂ : ZMod p))⁻¹
    have hinner : ∀ x : ZMod p,
        (if (n₁ : ZMod p) = (a₁ : ZMod p) * x then 1 else 0) *
          (if (n₂ : ZMod p) = (a₂ : ZMod p) * x then 1 else 0) =
        if x = r₁ then (if r₁ = r₂ then 1 else 0) else 0 := by
      intro x
      simp only [zmod_eq_mul_iff_eq_mul_inv ha₁0 n₁ x, zmod_eq_mul_iff_eq_mul_inv ha₂0 n₂ x]
      change (if x = r₁ then 1 else 0) * (if x = r₂ then 1 else 0) =
        if x = r₁ then (if r₁ = r₂ then 1 else 0) else 0
      by_cases hx1 : x = r₁
      · subst hx1
        simp
      · simp [hx1]
    simp_rw [hinner]
    rw [Fintype.sum_ite_eq' r₁]
    dsimp only [r₁, r₂]
    simp only [inv_ratio_eq_iff_dvd ha₁0 ha₂0 n₁ n₂]

/-- Diagonal lower bound: for prime `p` and `A < p`, `A * N ≤ shiftFiberEnergy p M N A`. -/
theorem mul_le_shiftFiberEnergy {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) :
    A * N ≤ shiftFiberEnergy p M N A := by
  rw [← sum_shiftFiberCount M N hAp, shiftFiberEnergy_def]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.le_self_pow (by omega) _

/-- Cauchy--Schwarz lower bound: for prime `p` and `A < p`,
`((A * N : ℝ) ^ 2) / p ≤ shiftFiberEnergy p M N A`. -/
theorem sq_div_prime_le_shiftFiberEnergy {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) :
    ((A : ℝ) * (N : ℝ)) ^ 2 / (p : ℝ) ≤ (shiftFiberEnergy p M N A : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [div_le_iff₀ hp_pos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : ZMod p ↦ (shiftFiberCount p M N A x : ℝ)) (fun _ : ZMod p ↦ (1 : ℝ))
  have hsum1 : ∑ _x : ZMod p, (1 : ℝ) ^ 2 = (p : ℝ) := by simp [ZMod.card]
  have hsum_f : ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * 1 = (A : ℝ) * (N : ℝ) := by
    simp_rw [mul_one]
    rw [← Nat.cast_sum, sum_shiftFiberCount M N hAp, Nat.cast_mul]
  rw [hsum1, hsum_f] at hcs
  rw [shiftFiberEnergy_def, Nat.cast_sum]
  simpa only [Nat.cast_pow] using hcs

/-! ### Section 4: Uniform Arbitrary-Origin Congruence Pair Bound via Archimedean Subtraction -/

/-- Iwaniec--Kowalski uniform pair bound: for any modulus `p`, arbitrary origin `M : ℤ`, length
`N : ℕ`, `a₁ ≥ 1`, and `a₂ : ℕ` satisfying `(a₁ + a₂) * (N - 1) < p`, the number of congruence
pairs `(n₁, n₂) ∈ (M, M + N]²` with `p ∣ a₂ * n₁ - a₁ * n₂` is at most
`1 + (N - 1) / (a₁ / gcd(a₁, a₂))`, completely independent of `M`. -/
theorem congruencePairCount_le_one_add_div {p : ℕ} (M : ℤ) (N : ℕ) {a₁ : ℕ}
    (ha₁ : 1 ≤ a₁) (a₂ : ℕ) (hp : (a₁ + a₂) * (N - 1) < p) :
    congruencePairCount p M N a₁ a₂ ≤ 1 + (N - 1) / (a₁ / a₁.gcd a₂) := by
  let F : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun uu : ℕ × ℕ ↦
      ((p : ℤ) ∣ (a₂ : ℤ) * (M + (uu.1 : ℤ)) - (a₁ : ℤ) * (M + (uu.2 : ℤ)))
  have hcard_eq : congruencePairCount p M N a₁ a₂ = F.card := by
    rw [congruencePairCount_def]
    refine Finset.card_bij (fun nn _ ↦ ((nn.1 - M).toNat, (nn.2 - M).toNat))
      (fun nn hnn ↦ ?_) (fun x hx y hy h ↦ ?_) (fun uu huu ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hnn
      rcases hnn with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hcast1 : M + (((nn.1 - M).toNat : ℕ) : ℤ) = nn.1 := by omega
      have hcast2 : M + (((nn.2 - M).toNat : ℕ) : ℤ) = nn.2 := by omega
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hcast1.symm ▸ hcast2.symm ▸ hdvd⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hx hy
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at huu
      rcases huu with ⟨⟨⟨hu1, huN⟩, ⟨hv1, hvN⟩⟩, hdvd⟩
      refine ⟨(M + (uu.1 : ℤ), M + (uu.2 : ℤ)), ?_, Prod.ext (by omega) (by omega)⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hdvd⟩
  rw [hcard_eq]
  rcases F.eq_empty_or_nonempty with hFempty | hFne
  · rw [hFempty, Finset.card_empty]
    exact Nat.zero_le _
  · have himg_ne : (F.image Prod.fst).Nonempty := hFne.image Prod.fst
    rcases Finset.mem_image.mp (Finset.min'_mem _ himg_ne) with ⟨⟨u₁', u20⟩, h0_mem, hfst_eq⟩
    dsimp only at hfst_eq
    have hu10_min' : ∀ w ∈ F.image Prod.fst, u₁' ≤ w := fun w hw ↦ hfst_eq ▸ Finset.min'_le _ w hw
    have h0_filter := Finset.mem_filter.mp h0_mem
    rcases Finset.mem_product.mp h0_filter.1 with ⟨hu10_Icc, hu20_Icc⟩
    dsimp only at hu10_Icc hu20_Icc
    rw [Finset.mem_Icc] at hu10_Icc hu20_Icc
    let g : ℕ := a₁.gcd a₂
    let d₁ : ℕ := a₁ / g
    let d₂ : ℕ := a₂ / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₂ ha₁
    have hg_mul_d₁ : g * d₁ = a₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂)
    have hg_mul_d₂ : g * d₂ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ a₂)
    have hcop : d₁.Coprime d₂ := Nat.coprime_div_gcd_div_gcd hg_pos
    have hexact : ∀ uu ∈ F, u₁' ≤ uu.1 ∧ u20 ≤ uu.2 ∧
        a₂ * (uu.1 - u₁') = a₁ * (uu.2 - u20) ∧ d₁ ∣ (uu.1 - u₁') := by
      intro uu huu
      have hu_le : u₁' ≤ uu.1 := hu10_min' uu.1 (Finset.mem_image_of_mem Prod.fst huu)
      have hu_filter := Finset.mem_filter.mp huu
      rcases Finset.mem_product.mp hu_filter.1 with ⟨hu1_Icc, hu2_Icc⟩
      rw [Finset.mem_Icc] at hu1_Icc hu2_Icc
      have hdvd_diff : (p : ℤ) ∣
          (a₂ : ℤ) * ((uu.1 : ℤ) - (u₁' : ℤ)) - (a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ)) := by
        have hsub := dvd_sub hu_filter.2 h0_filter.2
        dsimp only at hsub
        have hring : ((a₂ : ℤ) * (M + (uu.1 : ℤ)) - (a₁ : ℤ) * (M + (uu.2 : ℤ))) -
            ((a₂ : ℤ) * (M + (u₁' : ℤ)) - (a₁ : ℤ) * (M + (u20 : ℤ))) =
            (a₂ : ℤ) * ((uu.1 : ℤ) - (u₁' : ℤ)) - (a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ)) := by ring
        rwa [hring] at hsub
      have habs_lt : |(a₂ : ℤ) * ((uu.1 : ℤ) - (u₁' : ℤ)) -
          (a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ))| < (p : ℤ) := by
        have h1_abs : |(uu.1 : ℤ) - (u₁' : ℤ)| ≤ ((N - 1 : ℕ) : ℤ) :=
          abs_le.mpr ⟨by omega, by omega⟩
        have h2_abs : |(uu.2 : ℤ) - (u20 : ℤ)| ≤ ((N - 1 : ℕ) : ℤ) :=
          abs_le.mpr ⟨by omega, by omega⟩
        have htri := abs_sub ((a₂ : ℤ) * ((uu.1 : ℤ) - (u₁' : ℤ)))
          ((a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ)))
        have hX : |(a₂ : ℤ) * ((uu.1 : ℤ) - (u₁' : ℤ))| =
            (a₂ : ℤ) * |(uu.1 : ℤ) - (u₁' : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a₂)]
        have hY : |(a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ))| =
            (a₁ : ℤ) * |(uu.2 : ℤ) - (u20 : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a₁)]
        rw [hX, hY] at htri
        have hp_int : (((a₁ + a₂) * (N - 1) : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hp
        push_cast at hp_int
        nlinarith
      have heq_int :
          (a₂ : ℤ) * ((uu.1 : ℤ) - (u₁' : ℤ)) = (a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ)) := by
        linarith [Int.eq_zero_of_abs_lt_dvd hdvd_diff habs_lt]
      have hv_le : u20 ≤ uu.2 := by
        have hnonneg : (0 : ℤ) ≤ (a₁ : ℤ) * ((uu.2 : ℤ) - (u20 : ℤ)) :=
          heq_int ▸ mul_nonneg (Nat.cast_nonneg a₂) (by omega)
        have hdiff2 : (0 : ℤ) ≤ (uu.2 : ℤ) - (u20 : ℤ) :=
          nonneg_of_mul_nonneg_right hnonneg (by omega : (0 : ℤ) < (a₁ : ℤ))
        omega
      have heq_nat : a₂ * (uu.1 - u₁') = a₁ * (uu.2 - u20) := by
        have hcast : ((a₂ * (uu.1 - u₁') : ℕ) : ℤ) = ((a₁ * (uu.2 - u20) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hu_le, Nat.cast_sub hv_le]
          exact heq_int
        exact Int.ofNat.inj hcast
      have hcop_eq : d₂ * (uu.1 - u₁') = d₁ * (uu.2 - u20) := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc
          g * (d₂ * (uu.1 - u₁')) = (g * d₂) * (uu.1 - u₁') := (mul_assoc _ _ _).symm
          _ = a₁ * (uu.2 - u20) := by rw [hg_mul_d₂, heq_nat]
          _ = g * (d₁ * (uu.2 - u20)) := by rw [← hg_mul_d₁, mul_assoc]
      exact ⟨hu_le, hv_le, heq_nat, hcop.dvd_of_dvd_mul_left ⟨uu.2 - u20, hcop_eq⟩⟩
    have hcard_range : (Finset.range ((N - 1) / d₁ + 1)).card = 1 + (N - 1) / d₁ := by
      rw [Finset.card_range, add_comm]
    rw [← hcard_range]
    refine Finset.card_le_card_of_injOn (fun uu : ℕ × ℕ ↦ (uu.1 - u₁') / d₁)
      (fun uu huu ↦ ?_) (fun x hx y hy hq ↦ ?_)
    · rw [Finset.mem_coe] at huu ⊢
      rcases Finset.mem_product.mp (Finset.mem_filter.mp huu).1 with ⟨hu1_Icc, _⟩
      rw [Finset.mem_Icc] at hu1_Icc
      dsimp only
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rw [Finset.mem_coe] at hx hy
      dsimp only at hq
      obtain ⟨hx1, hx2, hxeq, hxdvd⟩ := hexact x hx
      obtain ⟨hy1, hy2, hyeq, hydvd⟩ := hexact y hy
      have hsub1_eq : x.1 - u₁' = y.1 - u₁' := by
        rw [← Nat.div_mul_cancel hxdvd, ← Nat.div_mul_cancel hydvd, hq]
      have hfst : x.1 = y.1 := by omega
      have hmul2 : a₁ * (x.2 - u20) = a₁ * (y.2 - u20) := by rw [← hxeq, ← hyeq, hfst]
      have hsub2_eq : x.2 - u20 = y.2 - u20 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < a₁) hmul2
      exact Prod.ext hfst (by omega)

/-- Relaxed integer quotient form `congruencePairCount p M N a₁ a₂ ≤ 1 + N / (a₁ / gcd(a₁, a₂))`
under `1 ≤ a₁` and `(a₁ + a₂) * (N - 1) < p`. -/
theorem congruencePairCount_le_one_add_nat_div {p : ℕ} (M : ℤ) (N : ℕ) {a₁ : ℕ}
    (ha₁ : 1 ≤ a₁) (a₂ : ℕ) (hp : (a₁ + a₂) * (N - 1) < p) :
    congruencePairCount p M N a₁ a₂ ≤ 1 + N / (a₁ / a₁.gcd a₂) :=
  (congruencePairCount_le_one_add_div M N ha₁ a₂ hp).trans
    (Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le N 1)) 1)

/-- Real-valued upper bound `congruencePairCount p M N a₁ a₂ ≤ 1 + N * gcd(a₁, a₂) / a₁`
uniformly in `M : ℤ` whenever `1 ≤ a₁` and `(a₁ + a₂) * (N - 1) < p`. -/
theorem congruencePairCount_cast_le {p : ℕ} (M : ℤ) (N : ℕ) {a₁ : ℕ}
    (ha₁ : 1 ≤ a₁) (a₂ : ℕ) (hp : (a₁ + a₂) * (N - 1) < p) :
    (congruencePairCount p M N a₁ a₂ : ℝ) ≤
      1 + (N : ℝ) * (a₁.gcd a₂ : ℝ) / (a₁ : ℝ) := by
  let g : ℕ := a₁.gcd a₂
  let d₁ : ℕ := a₁ / g
  have hg_mul : g * d₁ = a₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂)
  have ha₁_real_pos : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr ha₁
  have hcast : (congruencePairCount p M N a₁ a₂ : ℝ) ≤ 1 + ((N / d₁ : ℕ) : ℝ) := by
    exact_mod_cast congruencePairCount_le_one_add_nat_div M N ha₁ a₂ hp
  have hdiv_le : ((N / d₁ : ℕ) : ℝ) ≤ (N : ℝ) * (g : ℝ) / (a₁ : ℝ) := by
    rw [le_div_iff₀ ha₁_real_pos]
    have hmul_eq : (a₁ : ℝ) = (g : ℝ) * (d₁ : ℝ) := by exact_mod_cast hg_mul.symm
    have hnd_real : ((N / d₁ : ℕ) : ℝ) * (d₁ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N d₁
    calc
      ((N / d₁ : ℕ) : ℝ) * (a₁ : ℝ) = (((N / d₁ : ℕ) : ℝ) * (d₁ : ℝ)) * (g : ℝ) := by
        rw [hmul_eq]
        ring
      _ ≤ (N : ℝ) * (g : ℝ) := mul_le_mul_of_nonneg_right hnd_real (Nat.cast_nonneg g)
  linarith

/-! ### Section 5: Harmonic Sums, GCD Stratification, and $L^2$ Congruence Dispersion -/

/-- Upper bound `∑_{k=1}^A 1 / k ≤ 1 + log A` for every `A ≥ 1`. -/
theorem sum_Icc_inv_le_one_add_log {A : ℕ} (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Icc 1 A, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (A : ℝ) := by
  induction A with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [inv_div, Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
      have hlhs : (1 : ℝ) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      linarith [ih hm1]

/-- Companion lower bound `log (A + 1) ≤ ∑_{k=1}^A 1 / k` for every `A : ℕ`. -/
theorem log_add_one_le_sum_Icc_one_div (A : ℕ) :
    Real.log ((A + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 A, (1 : ℝ) / (k : ℝ) := by
  induction A with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
    rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
    have hrhs : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 =
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    linarith

private lemma filter_dvd_Icc_eq_image_Icc {A g : ℕ} (hg : 1 ≤ g) :
    ((Finset.Icc 1 A).filter fun a : ℕ ↦ g ∣ a) =
      (Finset.Icc 1 (A / g)).image (fun k : ℕ ↦ g * k) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨ha1, haA⟩, ⟨k, rfl⟩⟩
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at ha1
      · exact hkpos
    exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rwa [mul_comm])⟩, rfl⟩
  · rintro ⟨k, ⟨hk1, hk_le⟩, rfl⟩
    have hmul_le : g * k ≤ A := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp hk_le
    exact ⟨⟨by nlinarith, hmul_le⟩, dvd_mul_right g k⟩

/-- GCD-stratified double harmonic bound: for every `A ≥ 1`,
`∑_{a₁=1}^A ∑_{a₂=1}^A gcd(a₁, a₂) / a₁ ≤ A * (1 + log A)²`. -/
theorem sum_Icc_gcd_div_le {A : ℕ} (hA : 1 ≤ A) :
    ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ) ≤
      (A : ℝ) * (1 + Real.log (A : ℝ)) ^ 2 := by
  let H : ℝ := ∑ k ∈ Finset.Icc 1 A, (1 : ℝ) / (k : ℝ)
  have hH_nonneg : 0 ≤ H :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg k)
  have hH_le : H ≤ 1 + Real.log (A : ℝ) := sum_Icc_inv_le_one_add_log hA
  have hstrat : ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ) ≤
      ∑ g ∈ Finset.Icc 1 A,
        (∑ a₁ ∈ (Finset.Icc 1 A).filter (fun a ↦ g ∣ a), (g : ℝ) / (a₁ : ℝ)) *
          (((Finset.Icc 1 A).filter (fun a ↦ g ∣ a)).card : ℝ) := by
    have hpoint : ∀ a₁ ∈ Finset.Icc 1 A, ∀ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ) ≤
        ∑ g ∈ Finset.Icc 1 A, if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / (a₁ : ℝ) else 0 := by
      intro a₁ ha₁ a₂ _
      rcases Finset.mem_Icc.mp ha₁ with ⟨ha₁1, ha₁A⟩
      have hg_mem : a₁.gcd a₂ ∈ Finset.Icc 1 A := Finset.mem_Icc.mpr
        ⟨Nat.gcd_pos_of_pos_left a₂ ha₁1, (Nat.gcd_le_left a₂ ha₁1).trans ha₁A⟩
      have hnonneg : ∀ g ∈ Finset.Icc 1 A,
          (0 : ℝ) ≤ if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / (a₁ : ℝ) else 0 := fun _ _ ↦ by
        split_ifs
        · positivity
        · exact le_rfl
      have hdvd_both : a₁.gcd a₂ ∣ a₁ ∧ a₁.gcd a₂ ∣ a₂ :=
        ⟨Nat.gcd_dvd_left a₁ a₂, Nat.gcd_dvd_right a₁ a₂⟩
      simpa [hdvd_both] using Finset.single_le_sum hnonneg hg_mem
    calc ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ)
        ≤ ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, ∑ g ∈ Finset.Icc 1 A,
            if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / (a₁ : ℝ) else 0 :=
          Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂ ha₂ ↦ hpoint a₁ ha₁ a₂ ha₂
      _ = ∑ a₁ ∈ Finset.Icc 1 A, ∑ g ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A,
            if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / (a₁ : ℝ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ g ∈ Finset.Icc 1 A, ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A,
            if g ∣ a₁ ∧ g ∣ a₂ then (g : ℝ) / (a₁ : ℝ) else 0 := Finset.sum_comm
      _ = ∑ g ∈ Finset.Icc 1 A,
            (∑ a₁ ∈ (Finset.Icc 1 A).filter (fun a ↦ g ∣ a), (g : ℝ) / (a₁ : ℝ)) *
              (((Finset.Icc 1 A).filter (fun a ↦ g ∣ a)).card : ℝ) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
          by_cases h1 : g ∣ a₁
          · by_cases h2 : g ∣ a₂
            · simp [h1, h2]
            · simp [h1, h2]
          · simp [h1]
  have hg_bound : ∀ g ∈ Finset.Icc 1 A,
      (∑ a₁ ∈ (Finset.Icc 1 A).filter (fun a ↦ g ∣ a), (g : ℝ) / (a₁ : ℝ)) *
        (((Finset.Icc 1 A).filter (fun a ↦ g ∣ a)).card : ℝ) ≤
        (A : ℝ) * H * ((1 : ℝ) / (g : ℝ)) := by
    intro g hg
    rcases Finset.mem_Icc.mp hg with ⟨hg1, _⟩
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
    have hinj : Function.Injective (fun k : ℕ ↦ g * k) :=
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) h
    rw [filter_dvd_Icc_eq_image_Icc hg1, Finset.card_image_of_injective _ hinj, card_Icc_one,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsum_le : ∑ k ∈ Finset.Icc 1 (A / g), (g : ℝ) / (((g * k : ℕ) : ℝ)) ≤ H := by
      have hsimp :
          ∑ k ∈ Finset.Icc 1 (A / g), (g : ℝ) / (((g * k : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Icc 1 (A / g), (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        have hne : (g : ℝ) ≠ 0 := hg_pos.ne'
        field_simp [hne]
      rw [hsimp]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.div_le_self A g))
        (fun k _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg k))
    have hcard_le : ((A / g : ℕ) : ℝ) ≤ (A : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos]
      exact_mod_cast Nat.div_mul_le_self A g
    exact (mul_le_mul hsum_le hcard_le (Nat.cast_nonneg _) hH_nonneg).trans_eq (by ring)
  calc
    ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ)
      ≤ ∑ g ∈ Finset.Icc 1 A, (A : ℝ) * H * ((1 : ℝ) / (g : ℝ)) :=
        hstrat.trans (Finset.sum_le_sum hg_bound)
    _ = (A : ℝ) * (H * H) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (A : ℝ) * (1 + Real.log (A : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hH_le hH_le hH_nonneg (by linarith)) (Nat.cast_nonneg A)

/-- Sharpened uniform $L^2$ congruence fiber dispersion bound with leading constant `2`: for prime
`p`, arbitrary origin `M : ℤ`, `1 ≤ A ≤ N`, and `2 * A * N < p`,
`∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 ≤ 2 * A * N * (1 + log p) ^ 2`. -/
theorem sum_sq_shiftFiberCount_le_two {p : ℕ} [Fact p.Prime] (M : ℤ) {N A : ℕ}
    (hA1 : 1 ≤ A) (hAN : A ≤ N) (h2AN : 2 * A * N < p) :
    ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 ≤
      2 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
  have hN1 : 1 ≤ N := hA1.trans hAN
  have hAp : A < p := by nlinarith
  have hlhs : ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 =
      ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (congruencePairCount p M N a₁ a₂ : ℝ) := by
    have hcast : ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 =
        (shiftFiberEnergy p M N A : ℝ) := by
      rw [shiftFiberEnergy_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Nat.cast_pow _ 2).symm
    rw [hcast, shiftFiberEnergy_eq_sum_congruencePairCount M N hAp]
    push_cast
    rfl
  rw [hlhs]
  have hpair : ∀ a₁ ∈ Finset.Icc 1 A, ∀ a₂ ∈ Finset.Icc 1 A,
      (congruencePairCount p M N a₁ a₂ : ℝ) ≤ 1 + (N : ℝ) * ((a₁.gcd a₂ : ℝ) / (a₁ : ℝ)) := by
    intro a₁ ha₁ a₂ ha₂
    rcases Finset.mem_Icc.mp ha₁ with ⟨ha₁1, ha₁A⟩
    rcases Finset.mem_Icc.mp ha₂ with ⟨_, ha₂A⟩
    have hp_sub : (a₁ + a₂) * (N - 1) < p := by
      have h3 : (a₁ + a₂) * (N - 1) ≤ (2 * A) * (N - 1) :=
        Nat.mul_le_mul_right _ (by omega : a₁ + a₂ ≤ 2 * A)
      have h4 : (2 * A) * (N - 1) < 2 * A * N := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) hA1) (by omega)
      omega
    simpa only [mul_div_assoc] using congruencePairCount_cast_le M N ha₁1 a₂ hp_sub
  have hsum_le : ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A,
      (congruencePairCount p M N a₁ a₂ : ℝ) ≤ (A : ℝ) * (A : ℝ) +
        (N : ℝ) * ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ) := by
    refine (Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂ ha₂ ↦
      hpair a₁ ha₁ a₂ ha₂).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_Icc_one,
      nsmul_eq_mul, mul_one]
  have hAA_le : (A : ℝ) * (A : ℝ) ≤ (A : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hAN) (Nat.cast_nonneg A)
  have hlogA_nonneg : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA1)
  have hlog_mono : Real.log (A : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hA1) (by exact_mod_cast hAp.le)
  have hsq_mono : (1 + Real.log (A : ℝ)) ^ 2 ≤ (1 + Real.log (p : ℝ)) ^ 2 := by nlinarith
  have hone_le_sq : (1 : ℝ) ≤ (1 + Real.log (p : ℝ)) ^ 2 := by nlinarith
  have hAN_nonneg : 0 ≤ (A : ℝ) * (N : ℝ) := by positivity
  have hpart2 : (N : ℝ) * ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A,
      (a₁.gcd a₂ : ℝ) / (a₁ : ℝ) ≤ (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
    calc (N : ℝ) * ∑ a₁ ∈ Finset.Icc 1 A, ∑ a₂ ∈ Finset.Icc 1 A, (a₁.gcd a₂ : ℝ) / (a₁ : ℝ)
        ≤ (N : ℝ) * ((A : ℝ) * (1 + Real.log (A : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Icc_gcd_div_le hA1) (Nat.cast_nonneg N)
      _ = (A : ℝ) * (N : ℝ) * (1 + Real.log (A : ℝ)) ^ 2 := by ring
      _ ≤ (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_mono hAN_nonneg
  nlinarith

/-- Uniform arbitrary-origin $L^2$ congruence fiber dispersion bound (Burgess 1962, Lemma 3, and
Iwaniec--Kowalski 2004, Lemma 12.7): for prime `p`, arbitrary origin `M : ℤ`, `1 ≤ A ≤ N`, and
`2 * A * N < p`, we have
`∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 ≤ 4 * A * N * (1 + log p) ^ 2`. -/
theorem sum_sq_shiftFiberCount_le {p : ℕ} [Fact p.Prime] (M : ℤ) {N A : ℕ}
    (hA1 : 1 ≤ A) (hAN : A ≤ N) (h2AN : 2 * A * N < p) :
    ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 ≤
      4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
  have htwo := sum_sq_shiftFiberCount_le_two M hA1 hAN h2AN
  have hAN_nonneg : 0 ≤ (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by positivity
  linarith

/-- Cauchy--Schwarz $L^2$ bilinear amplification inequality for shifted modular ratio sums. -/
theorem sq_sum_weighted_shiftFiberCount_le {p : ℕ} [Fact p.Prime] (M : ℤ) {N A : ℕ}
    (hA1 : 1 ≤ A) (hAN : A ≤ N) (h2AN : 2 * A * N < p) (G : ZMod p → ℝ) :
    (∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        G ((n : ZMod p) * ((a : ZMod p))⁻¹)) ^ 2 ≤
      4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 * ∑ x : ZMod p, G x ^ 2 := by
  have hAp : A < p := by
    have hN1 : 1 ≤ N := hA1.trans hAN
    nlinarith
  rw [sum_weighted_shiftFiberCount M N hAp G]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : ZMod p ↦ (shiftFiberCount p M N A x : ℝ)) G).trans ?_
  exact mul_le_mul_of_nonneg_right (sum_sq_shiftFiberCount_le M hA1 hAN h2AN)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_mul_pow_two_mul_le {ι : Type*} (s : Finset ι) {r : ℕ} (hr : 1 ≤ r)
    {u v : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, u i * v i) ^ (2 * r) ≤
      (∑ i ∈ s, u i) ^ (2 * r - 2) * (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ (2 * r)) := by
  let S₁ : ℝ := ∑ i ∈ s, u i
  let S₂ : ℝ := ∑ i ∈ s, u i ^ 2
  let S₃ : ℝ := ∑ i ∈ s, v i ^ (2 * r)
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg hu
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hv i hi) _
  have h2r_ne : 2 * r ≠ 0 := by omega
  rcases hS₁_nn.eq_or_lt with hS₁0 | hS₁_pos
  · have hu0 : ∀ i ∈ s, u i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hS₁0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hu0 i hi, zero_mul], zero_pow h2r_ne]
    positivity
  rcases hS₂_nn.eq_or_lt with hS₂0 | hS₂_pos
  · have hu20 : ∀ i ∈ s, u i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS₂0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [sq_eq_zero_iff.mp (hu20 i hi), zero_mul],
      zero_pow h2r_ne]
    positivity
  rcases hS₃_nn.eq_or_lt with hS₃0 | hS₃_pos
  · have hv0 : ∀ i ∈ s, v i ^ (2 * r) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ pow_nonneg (hv i hi) _).mp hS₃0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [eq_zero_of_pow_eq_zero (hv0 i hi), mul_zero],
      zero_pow h2r_ne]
    positivity
  let P : ℝ := S₁ ^ (2 * r - 2) * S₂ * S₃
  have hP_pos : 0 < P := by positivity
  let L : ℝ := Real.exp (Real.log P / (2 * (r : ℝ)))
  have hL_pos : 0 < L := Real.exp_pos _
  have hL_pow : L ^ (2 * r) = P := by
    dsimp only [L]
    rw [← Real.exp_nat_mul]
    have h2r_real : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by
      push_cast
      ring
    rw [h2r_real, mul_div_cancel₀ _ (by positivity), Real.exp_log hP_pos]
  have hw_sum : ((2 * r - 2 : ℕ) : ℝ) + 1 + 1 = 2 * (r : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]
    push_cast
    ring
  have hterm : ∀ i ∈ s,
      u i * v i ≤
        L * (((2 * r - 2 : ℕ) : ℝ) * (u i / S₁) + u i ^ 2 / S₂ + v i ^ (2 * r) / S₃) /
          (2 * (r : ℝ)) := by
    intro i hi
    rcases (hu i hi).eq_or_lt with hui0 | hui_pos
    · rw [← hui0, zero_mul]
      have h1 : 0 ≤ u i := hu i hi
      have h2 : 0 ≤ v i := hv i hi
      positivity
    rcases (hv i hi).eq_or_lt with hvi0 | hvi_pos
    · rw [← hvi0, mul_zero]
      have h1 : 0 ≤ u i := hu i hi
      have h2 : 0 ≤ v i := hv i hi
      positivity
    let a : ℝ := u i / S₁
    let b : ℝ := u i ^ 2 / S₂
    let c : ℝ := v i ^ (2 * r) / S₃
    let z : ℝ := u i * v i / L
    have ha_pos : 0 < a := div_pos hui_pos hS₁_pos
    have hb_pos : 0 < b := div_pos (sq_pos_of_pos hui_pos) hS₂_pos
    have hc_pos : 0 < c := div_pos (pow_pos hvi_pos _) hS₃_pos
    have hz_pos : 0 < z := div_pos (mul_pos hui_pos hvi_pos) hL_pos
    have hprod_eq : (a / z) ^ (2 * r - 2) * (b / z) * (c / z) = 1 := by
      have hexp : 2 * r - 2 + 2 = 2 * r := by omega
      have hnum : a ^ (2 * r - 2) * b * c = z ^ (2 * r) := by
        dsimp only [a, b, c, z]
        rw [div_pow, div_mul_div_comm, div_mul_div_comm, ← pow_add, hexp, ← mul_pow,
          div_pow, hL_pow]
      have hden : z ^ (2 * r - 2) * z * z = z ^ (2 * r) := by
        calc
          z ^ (2 * r - 2) * z * z = z ^ (2 * r - 2) * z ^ 2 := by ring
          _ = z ^ (2 * r) := by rw [← pow_add, hexp]
      rw [div_pow, div_mul_div_comm, div_mul_div_comm, hnum, hden,
        div_self (pow_ne_zero _ hz_pos.ne')]
    have hlog0 :
        ((2 * r - 2 : ℕ) : ℝ) * Real.log (a / z) + Real.log (b / z) + Real.log (c / z) = 0 := by
      have h1 : Real.log ((a / z) ^ (2 * r - 2) * (b / z) * (c / z)) = 0 := by
        rw [hprod_eq, Real.log_one]
      rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ (div_pos ha_pos hz_pos).ne')
        (div_pos hb_pos hz_pos).ne') (div_pos hc_pos hz_pos).ne',
        Real.log_mul (pow_ne_zero _ (div_pos ha_pos hz_pos).ne') (div_pos hb_pos hz_pos).ne',
        Real.log_pow] at h1
      exact h1
    have hla := Real.log_le_sub_one_of_pos (div_pos ha_pos hz_pos)
    have hlb := Real.log_le_sub_one_of_pos (div_pos hb_pos hz_pos)
    have hlc := Real.log_le_sub_one_of_pos (div_pos hc_pos hz_pos)
    have hcomb : 0 ≤ ((2 * r - 2 : ℕ) : ℝ) * (a / z - 1) + (b / z - 1) + (c / z - 1) := by
      have hm := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (2 * r - 2))
      linarith
    have hmul_z : 2 * (r : ℝ) * z ≤ ((2 * r - 2 : ℕ) : ℝ) * a + b + c := by
      have hz_mul := mul_le_mul_of_nonneg_right hcomb hz_pos.le
      rw [zero_mul] at hz_mul
      have hexpand :
          (((2 * r - 2 : ℕ) : ℝ) * (a / z - 1) + (b / z - 1) + (c / z - 1)) * z =
            ((2 * r - 2 : ℕ) : ℝ) * a + b + c - (((2 * r - 2 : ℕ) : ℝ) + 1 + 1) * z := by
        field_simp [hz_pos.ne']
        ring
      rw [hexpand, hw_sum] at hz_mul
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
    have hzL : z * L = u i * v i := div_mul_cancel₀ _ hL_pos.ne'
    have hmul_L := mul_le_mul_of_nonneg_left hmul_z hL_pos.le
    have hlhs_eq : L * (2 * (r : ℝ) * z) = u i * v i * (2 * (r : ℝ)) := by
      calc
        L * (2 * (r : ℝ) * z) = (z * L) * (2 * (r : ℝ)) := by ring
        _ = u i * v i * (2 * (r : ℝ)) := by rw [hzL]
    rwa [hlhs_eq] at hmul_L
  have hsum_le_L : ∑ i ∈ s, u i * v i ≤ L := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change L * (((2 * r - 2 : ℕ) : ℝ) * (S₁ * S₁⁻¹) + S₂ * S₂⁻¹ + S₃ * S₃⁻¹) *
      (2 * (r : ℝ))⁻¹ = L
    rw [mul_inv_cancel₀ hS₁_pos.ne', mul_inv_cancel₀ hS₂_pos.ne', mul_inv_cancel₀ hS₃_pos.ne',
      mul_one, hw_sum, mul_assoc, mul_inv_cancel₀ (by positivity : (2 * (r : ℝ)) ≠ 0), mul_one]
  have hsum_nn : 0 ≤ ∑ i ∈ s, u i * v i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hu i hi) (hv i hi)
  exact (pow_le_pow_left₀ hsum_nn hsum_le_L (2 * r)).trans_eq hL_pow

/-- Burgess's $2r$-th moment Hölder amplification bound (Iwaniec--Kowalski 2004, Section 12.4,
eq. (12.55)): for any `r ≥ 1`, prime `p`, arbitrary origin `M : ℤ`, `1 ≤ A ≤ N`, `2 * A * N < p`,
and any real weight `G : ZMod p → ℝ`,
`(∑_{a=1}^A ∑_{n ∈ (M, M+N]} G(n a⁻¹))^(2r) ≤ 4 (A N)^(2r - 1) (1 + log p)^2 ∑_x G(x)^(2r)`. -/
theorem abs_sum_weighted_shiftFiberCount_pow_two_mul_le {p : ℕ} [Fact p.Prime] (M : ℤ)
    {N A r : ℕ} (hr : 1 ≤ r) (hA1 : 1 ≤ A) (hAN : A ≤ N) (h2AN : 2 * A * N < p)
    (G : ZMod p → ℝ) :
    (∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        G ((n : ZMod p) * ((a : ZMod p))⁻¹)) ^ (2 * r) ≤
      4 * ((A : ℝ) * (N : ℝ)) ^ (2 * r - 1) * (1 + Real.log (p : ℝ)) ^ 2 *
        ∑ x : ZMod p, G x ^ (2 * r) := by
  have hN1 : 1 ≤ N := hA1.trans hAN
  have hAp : A < p := by nlinarith
  rw [sum_weighted_shiftFiberCount M N hAp G]
  have heven_lhs :
      (∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * G x) ^ (2 * r) ≤
        (∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) * |G x|) ^ (2 * r) := by
    have hpow_abs : ∀ t : ℝ, t ^ (2 * r) = |t| ^ (2 * r) := fun t ↦ by rw [pow_mul, pow_mul, sq_abs]
    rw [hpow_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (2 * r)
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hholder := sum_mul_pow_two_mul_le Finset.univ hr
    (fun x _ ↦ Nat.cast_nonneg (shiftFiberCount p M N A x)) (fun x _ ↦ abs_nonneg (G x))
  have hS₁ : ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) = (A : ℝ) * (N : ℝ) := by
    rw [← Nat.cast_sum, sum_shiftFiberCount M N hAp, Nat.cast_mul]
  have hS₃ : ∑ x : ZMod p, |G x| ^ (2 * r) = ∑ x : ZMod p, G x ^ (2 * r) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [pow_mul, pow_mul, sq_abs]
  rw [hS₁, hS₃] at hholder
  have hpow_AN :
      ((A : ℝ) * (N : ℝ)) ^ (2 * r - 2) * ((A : ℝ) * (N : ℝ)) =
        ((A : ℝ) * (N : ℝ)) ^ (2 * r - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  refine heven_lhs.trans (hholder.trans ?_)
  have hmid :
      ((A : ℝ) * (N : ℝ)) ^ (2 * r - 2) * (∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2) ≤
        4 * ((A : ℝ) * (N : ℝ)) ^ (2 * r - 1) * (1 + Real.log (p : ℝ)) ^ 2 := by
    calc
      ((A : ℝ) * (N : ℝ)) ^ (2 * r - 2) * (∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2)
        ≤ ((A : ℝ) * (N : ℝ)) ^ (2 * r - 2) *
            (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sq_shiftFiberCount_le M hA1 hAN h2AN) (by positivity)
      _ = 4 * (((A : ℝ) * (N : ℝ)) ^ (2 * r - 2) * ((A : ℝ) * (N : ℝ))) *
            (1 + Real.log (p : ℝ)) ^ 2 := by ring
      _ = 4 * ((A : ℝ) * (N : ℝ)) ^ (2 * r - 1) * (1 + Real.log (p : ℝ)) ^ 2 := by rw [hpow_AN]
  refine mul_le_mul_of_nonneg_right hmid (Finset.sum_nonneg fun x _ ↦ ?_)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg (G x)) r

/-! ### Section 6: Concrete Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

/-- Concrete unconditional producer for `shiftFiberCount` modulo `p = 7` at `M = 0, N = 2, A = 1`
(satisfying `1 ≤ A ≤ N` and `2 * A * N = 4 < 7`). -/
theorem shiftFiberCount_mod_seven_witness :
    shiftFiberCount 7 0 2 1 0 = 0 ∧ shiftFiberCount 7 0 2 1 1 = 1 ∧
      shiftFiberCount 7 0 2 1 2 = 1 ∧ ∑ x : ZMod 7, shiftFiberCount 7 0 2 1 x = 2 ∧
      ∑ x : ZMod 7, (shiftFiberCount 7 0 2 1 x : ℝ) ^ 2 ≤
        4 * (1 : ℝ) * (2 : ℝ) * (1 + Real.log (7 : ℝ)) ^ 2 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨by decide, by decide, by decide, @sum_shiftFiberCount 7 hp7 0 2 1 (by decide), ?_⟩
  simpa using @sum_sq_shiftFiberCount_le 7 hp7 0 2 1 (by decide) (by decide) (by decide)

/-- Concrete unconditional producer for `shiftFiberCount` modulo `p = 13` with negative origin
`M = -5`, `N = 3`, `A = 2` at the sharp threshold `2 * A * N = 12 = p - 1 < p`, exhibiting a
genuine multiplicity-`2` collision at residue `x = 11` (`1 * 11 ≡ -2` and `2 * 11 ≡ -4 mod 13`). -/
theorem shiftFiberCount_mod_thirteen_shifted_witness :
    shiftFiberCount 13 (-5) 3 2 11 = 2 ∧ shiftFiberCount 13 (-5) 3 2 9 = 1 ∧
      shiftFiberCount 13 (-5) 3 2 0 = 0 ∧ ∑ x : ZMod 13, shiftFiberCount 13 (-5) 3 2 x = 6 ∧
      ∑ x : ZMod 13, (shiftFiberCount 13 (-5) 3 2 x : ℝ) ^ 2 ≤
        4 * (2 : ℝ) * (3 : ℝ) * (1 + Real.log (13 : ℝ)) ^ 2 := by
  have hp13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine ⟨by decide, by decide, by decide, @sum_shiftFiberCount 13 hp13 (-5) 3 2 (by decide), ?_⟩
  simpa using @sum_sq_shiftFiberCount_le 13 hp13 (-5) 3 2 (by decide) (by decide) (by decide)

/-- Concrete unconditional producer for `congruencePairCount` modulo `p = 7` at `M = 0, N = 3`. -/
theorem congruencePairCount_mod_seven_witness :
    congruencePairCount 7 0 3 1 2 = 1 ∧ congruencePairCount 7 0 3 2 1 = 1 ∧
      congruencePairCount 7 0 3 2 2 = 3 := ⟨by decide, by decide, by decide⟩

/-- Concrete unconditional producer for `congruencePairCount` modulo `p = 13` at `M = -5, N = 3`,
isolating the unique off-diagonal collision `(-2, -4)` for `(a₁, a₂) = (1, 2)`. -/
theorem congruencePairCount_mod_thirteen_witness :
    congruencePairCount 13 (-5) 3 1 2 = 1 ∧ congruencePairCount 13 (-5) 3 2 1 = 1 ∧
      congruencePairCount 13 (-5) 3 2 2 = 3 := ⟨by decide, by decide, by decide⟩

/-- Concrete unconditional producer for `shiftFiberEnergy` modulo `p = 7` at `M = 0`. -/
theorem shiftFiberEnergy_mod_seven_witness :
    shiftFiberEnergy 7 0 2 1 = 2 ∧ shiftFiberEnergy 7 0 7 2 = 28 :=
  ⟨by decide, shiftFiberEnergy_period 7 0 2⟩

/-- Concrete unconditional producer for `shiftFiberEnergy` modulo `p = 13` at `M = -5, N = 3,
A = 2`, showing strict off-diagonal excess `8 > 6 = A * N` inside `2 * A * N = 12 < 13`. -/
theorem shiftFiberEnergy_mod_thirteen_shifted_witness :
    shiftFiberEnergy 13 (-5) 3 2 = 8 ∧ 2 * 3 < shiftFiberEnergy 13 (-5) 3 2 :=
  ⟨by decide, by decide⟩

private lemma log_lt_div_of_lt_pow {x d : ℝ} {m : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hp : x < (1 + 1 / d) ^ m) : Real.log x < (m : ℝ) / d := by
  rw [Real.log_lt_iff_lt_exp hx]
  have hexp : 1 + 1 / d ≤ Real.exp (1 / d) := by linarith [Real.add_one_le_exp (1 / d)]
  have hpow : (1 + 1 / d) ^ m ≤ (Real.exp (1 / d)) ^ m :=
    pow_le_pow_left₀ (by positivity) hexp m
  rw [← Real.exp_nat_mul, mul_one_div] at hpow
  exact hp.trans_le hpow

/-- Infinite-family hypothesis-sharpness counterexample: for every prime `p ≥ 1024` and every
origin `M : ℤ`, setting `A = p - 1` and `N = p` satisfies `1 ≤ A`, `A < p`, and `A ≤ N`, while
dropping `2 * A * N < p` causes the congruence fiber energy to exceed
`4 * A * N * (1 + log p) ^ 2`. -/
theorem lt_sum_sq_shiftFiberCount_of_ge_1024 {p : ℕ} [Fact p.Prime] (hp : 1024 ≤ p) (M : ℤ) :
    1 ≤ p - 1 ∧ p - 1 < p ∧ p - 1 ≤ p ∧
      4 * ((p - 1 : ℕ) : ℝ) * (p : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 <
        ∑ x : ZMod p, (shiftFiberCount p M p (p - 1) x : ℝ) ^ 2 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hsum_eq : ∑ x : ZMod p, (shiftFiberCount p M p (p - 1) x : ℝ) ^ 2 =
      (p : ℝ) * ((p - 1 : ℕ) : ℝ) ^ 2 := by simp [shiftFiberCount_period, ZMod.card]
  rw [hsum_eq]
  have hp_real : (1024 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_ge : (32 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog8 : Real.log (8 : ℝ) < (10 : ℕ) / (4 : ℝ) :=
    log_lt_div_of_lt_pow (by norm_num) (by norm_num) (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := by linarith
  have hlog_div : Real.log (Real.sqrt (p : ℝ) / 8) ≤ Real.sqrt (p : ℝ) / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hsqrt_pos.ne' (by norm_num), Real.log_sqrt hp_pos.le] at hlog_div
  have h1log_lt : 1 + Real.log (p : ℝ) < (3 / 8 : ℝ) * Real.sqrt (p : ℝ) := by linarith
  have h1log_nn : 0 ≤ 1 + Real.log (p : ℝ) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (p : ℝ))]
  have hsq_lt : (1 + Real.log (p : ℝ)) ^ 2 < ((3 / 8 : ℝ) * Real.sqrt (p : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ h1log_lt h1log_nn (by decide)
  have hrhs_sq : ((3 / 8 : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = (9 / 64 : ℝ) * (p : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
    ring
  rw [hrhs_sq] at hsq_lt
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hfour_lt : 4 * (1 + Real.log (p : ℝ)) ^ 2 < (p : ℝ) - 1 := by linarith
  have hfac_pos : 0 < ((p : ℝ) - 1) * (p : ℝ) := by nlinarith
  nlinarith

/-- Concrete prime sharpness counterexample at `p = 199` (`A = 198, N = 199`, arbitrary `M : ℤ`):
`199` is prime and `1 ≤ A ≤ N` with `A < p`, yet omitting `2 * A * N < p` violates
`sum_sq_shiftFiberCount_le`. -/
theorem lt_sum_sq_shiftFiberCount_mod_199 (M : ℤ) :
    Nat.Prime 199 ∧ (1 : ℕ) ≤ 198 ∧ 198 < 199 ∧ 198 ≤ 199 ∧
      4 * (198 : ℝ) * (199 : ℝ) * (1 + Real.log (199 : ℝ)) ^ 2 <
        ∑ x : ZMod 199, (shiftFiberCount 199 M 199 198 x : ℝ) ^ 2 := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  have hsum_eq :
      ∑ x : ZMod 199, (shiftFiberCount 199 M 199 198 x : ℝ) ^ 2 = (199 : ℝ) * (198 : ℝ) ^ 2 := by
    simp [shiftFiberCount_period, ZMod.card]
  rw [hsum_eq]
  have hlog199 : Real.log (199 : ℝ) < (45 : ℕ) / (8 : ℝ) :=
    log_lt_div_of_lt_pow (by norm_num) (by norm_num) (by norm_num)
  have h1log_nn : 0 ≤ 1 + Real.log (199 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 199)]
  have hsq_lt : (1 + Real.log (199 : ℝ)) ^ 2 < (53 / 8 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) h1log_nn (by decide)
  nlinarith

/-- Concrete prime sharpness counterexample for the hypothesis `A ≤ N` in arbitrary-origin intervals
at `p = 557, M = -1, N = 1, A = 278`: here `557` is prime, `1 ≤ A`, and `2 * A * N = 556 < 557`
holds strictly, yet omitting `A ≤ N` allows `0 ∈ Ioc (-1) 0` to concentrate all `278` multipliers
onto `x = 0`, violating `4 * A * N * (1 + log p) ^ 2`. -/
theorem lt_sum_sq_shiftFiberCount_mod_557_without_scale_le_len :
    Nat.Prime 557 ∧ (1 : ℕ) ≤ 278 ∧ 2 * 278 * 1 < 557 ∧
      4 * (278 : ℝ) * (1 : ℝ) * (1 + Real.log (557 : ℝ)) ^ 2 <
        ∑ x : ZMod 557, (shiftFiberCount 557 (-1) 1 278 x : ℝ) ^ 2 := by
  refine ⟨by norm_num, by decide, by decide, ?_⟩
  have h0_le : (278 : ℝ) ^ 2 ≤ ∑ x : ZMod 557, (shiftFiberCount 557 (-1) 1 278 x : ℝ) ^ 2 := by
    have hsingle := Finset.single_le_sum
      (f := fun x : ZMod 557 ↦ (shiftFiberCount 557 (-1) 1 278 x : ℝ) ^ 2)
      (fun x _ ↦ sq_nonneg _) (Finset.mem_univ (0 : ZMod 557))
    rwa [shiftFiberCount_neg_one_one_zero 557 278, Nat.cast_ofNat] at hsingle
  have hlog557 : Real.log (557 : ℝ) < (29 : ℕ) / (4 : ℝ) :=
    log_lt_div_of_lt_pow (by norm_num) (by norm_num) (by norm_num)
  have h1log_nn : 0 ≤ 1 + Real.log (557 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 557)]
  have hsq_lt : (1 + Real.log (557 : ℝ)) ^ 2 < (33 / 4 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) h1log_nn (by decide)
  nlinarith

end BurgessPrimeBound
