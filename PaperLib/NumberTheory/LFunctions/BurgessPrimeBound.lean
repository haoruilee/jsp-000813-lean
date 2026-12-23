module

public import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum
public import PaperLib.NumberTheory.LFunctions.BurgessPrimeBound.BilinearHolderStep
public import PaperLib.NumberTheory.LFunctions.BurgessPrimeBound.CongruenceFiberEnergy
public import PaperLib.NumberTheory.LFunctions.BurgessPrimeBound.PolyaVinogradovPrime
public import PaperLib.NumberTheory.LFunctions.BurgessPrimeBound.ScaleParameterBalance

/-!
# Burgess Prime Character Sum Subconvexity Bounds

This module combines `MultiplicativeShiftSum` with the four submodules of
`PaperLib.NumberTheory.LFunctions.BurgessPrimeBound` to prove Burgess's unconditional character
sum subconvexity bound over intervals modulo a prime `p` (Burgess, *Proc. London Math. Soc.* (3)
**12**, 1962, 193–206, Theorem 1; Burgess, *Mathematika* **4**, 1957, 106–112; Iwaniec and
Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**, 2004, Section 12.4,
Theorem 12.6, pp. 326–330).

## Mathematical synthesis

1. **Fiber Multiplicity Bridge, Short-Sum Moment Bridge, and Scale Admissibility**:
   When `A < p`, every multiplier `a ∈ [1, A]` projects to a nonzero unit in the prime field
   `ZMod p`, identifying the inverse-ratio multiplicity `shiftMultiplicity p M N A x` with the
   congruence fiber count `shiftFiberCount p M N A x` (`shiftMultiplicity_eq_shiftFiberCount`) and
   transferring the `L²` dispersion bound `4 * A * N * (1 + log p) ^ 2`
   (`sum_sq_shiftMultiplicity_le`). Likewise, when `B < p`, `Nat.cast : ℕ → ZMod p` is injective on
   `[1, B]`, identifying `shiftedShortSum χ B x` with a `Finset` shift sum of cardinality `B`
   (`shiftedShortSum_eq_sum_image`) and importing the Burgess `2r`-th moment inequality
   `MultiplicativeShiftSum.sum_norm_pow_two_mul_le_factorial_moment`
   (`sum_norm_shiftedShortSum_pow_two_mul_le`). Furthermore, `burgessScaleB p r < p` holds for all
   `p ≥ 2` and `r ≥ 1` (`burgessScaleB_lt_prime`).

2. **Explicit Burgess Constants, Single-Step Amplification, and Logarithmic Burgess Bound**:
   Defining the explicit rank-`r` constants `burgessCharLogConst r := burgessMasterConst r (2r)!`
   and `burgessCharConst r ε := burgessEpsConst r (2r)! ε`, we combine the bilinear three-factor
   Hölder dispersion step (`norm_intervalCharSum_mul_le_holder_dispersion`), the fiber `L²` bound,
   the `2r`-th moment bound, the trivial bound `N`, and the prime Pólya–Vinogradov bound inside the
   strong-induction closure lemma `burgess_strong_induction_closure` to prove the unconditional
   logarithmic Burgess bound (`norm_sum_Ioc_mulChar_le_burgess_log`):
   `‖∑ n ∈ Ioc M (M + N), χ n‖ ≤
     burgessCharLogConst r * N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 r ^ 2)) * (1 + log p)`.

3. **Main `p ^ ((r + 1) / (4 r ^ 2) + ε)` Bounds and `p ^ (1 / 4 + δ)` Subconvexity**:
   Absorbing `1 + log p` into `p ^ ε` yields both explicit-constant and uniform existential-constant
   (`∃ C > 0`, independent of `p`, `χ`, `M`, `N`) Burgess bounds for `MulChar (ZMod p) ℂ` and
   `DirichletCharacter ℂ p` over both integer origins `M : ℤ` and natural-number intervals
   (`norm_sum_Ioc_mulChar_le_burgess`, `exists_burgess_mulChar_bound`,
   `norm_sum_Ioc_dirichletCharacter_le_burgess`, `exists_burgess_dirichletCharacter_bound`,
   `norm_sum_Ioc_nat_dirichletCharacter_le_burgess`), together with the sub-quarter `p ^ (1/4 + δ)`
   power-saving corollary `‖∑ n ∈ Ioc M (M + N), χ n‖ ≤ C * N * p ^ (-η)`
   (`exists_burgess_subquarter_power_saving`).

4. **Concrete Non-Vacuity Witnesses and Sharpness Counterexamples**:
   We establish concrete witnesses for `primeLegendreChar 5` and `primeLegendreChar 7`, construct
   an unconditional prime `p` and interval length `N ≈ p ^ (3 / 8)` strictly beating both the
   trivial bound `N` and the `√p` Pólya–Vinogradov barrier simultaneously across all origins `M`,
   and prove sharpness theorems showing failure of the Burgess bound for the principal character
   `χ = 1` (even on strictly sub-period intervals `1 ≤ N < p` when `r ≥ 2` and `ε < 1 / (4 r)`)
   as well as below the threshold `N < p ^ ((r + 1) / (4 r))`.
-/

open Finset Real

namespace BurgessPrimeBound

/-! ### Section 1: Multiplicity Bridge, Short-Sum Image Reduction, and Scale Admissibility -/

private lemma lt_prime_of_two_mul_lt {p N A : ℕ} (hA1 : 1 ≤ A) (hAN : A ≤ N)
    (h2AN : 2 * A * N < p) : A < p := by
  have hN1 : 1 ≤ N := le_trans hA1 hAN
  have hA_le_AN : A ≤ A * N := Nat.le_mul_of_pos_right A hN1
  have hAN_le_two : A * N ≤ 2 * A * N := by
    rw [Nat.mul_assoc, Nat.two_mul]
    exact Nat.le_add_left _ _
  exact lt_of_le_of_lt (le_trans hA_le_AN hAN_le_two) h2AN

private lemma injOn_natCast_Icc_of_lt {p B : ℕ} (hBp : B < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 B : Set ℕ) := by
  intro b₁ hb₁ b₂ hb₂ heq
  have hb₁_lt : b₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hb₁).2 hBp
  have hb₂_lt : b₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hb₂).2 hBp
  have hval := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hb₁_lt, ZMod.val_natCast_of_lt hb₂_lt] at hval

private lemma card_image_natCast_Icc_of_lt {p B : ℕ} (hBp : B < p) :
    ((Finset.Icc 1 B).image (Nat.cast : ℕ → ZMod p)).card = B := by
  rw [Finset.card_image_of_injOn (injOn_natCast_Icc_of_lt hBp), Nat.card_Icc]
  omega

private lemma sum_Ioc_nat_eq_sum_Ioc_int {p : ℕ} (f : ZMod p → ℂ) (M N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + N), f (n : ZMod p)) =
      ∑ z ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + (N : ℤ)), f (z : ZMod p) := by
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
    exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · intro n₁ _ n₂ _ heq
    exact Int.ofNat.inj heq
  · intro z hz
    rcases Finset.mem_Ioc.mp hz with ⟨hlo, hhi⟩
    have hz_nonneg : 0 ≤ z := le_trans (Nat.cast_nonneg M) hlo.le
    refine ⟨z.toNat, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Int.toNat_of_nonneg hz_nonneg⟩
    · omega
    · omega
  · intro n _
    rw [Int.cast_natCast]

private lemma sum_Icc_one_eq_sum_Ioc_zero_int {p : ℕ} (f : ZMod p → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f (n : ZMod p)) =
      ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℤ)), f (z : ZMod p) := by
  have hset : Finset.Icc 1 N = Finset.Ioc 0 (0 + N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, zero_add]
    omega
  rw [hset]
  exact sum_Ioc_nat_eq_sum_Ioc_int f 0 N

/-- **Multiplicity-to-Fiber-Count Bridge (`shiftMultiplicity_eq_shiftFiberCount`)**:
For prime `p` and `A < p`, every `a ∈ [1, A]` casts to a unit in `ZMod p`, so the inverse-ratio
multiplicity `(n : ZMod p) * (a : ZMod p)⁻¹ = x` coincides identically with the linear congruence
fiber count `(n : ZMod p) = (a : ZMod p) * x`. -/
public theorem shiftMultiplicity_eq_shiftFiberCount {p : ℕ} [Fact p.Prime] (M : ℤ) (N : ℕ)
    {A : ℕ} (hAp : A < p) (x : ZMod p) :
    shiftMultiplicity p M N A x = shiftFiberCount p M N A x := by
  rw [shiftMultiplicity_def, shiftFiberCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun an han ↦ ?_)
  rcases Finset.mem_Icc.mp (Finset.mem_product.mp han).1 with ⟨ha1, haA⟩
  have ha_ne : (an.1 : ZMod p) ≠ 0 :=
    natCast_zmod_ne_zero_of_pos_of_lt ha1 (lt_of_le_of_lt haA hAp)
  constructor
  · intro h
    calc
      (an.2 : ZMod p) = (an.2 : ZMod p) * ((an.1 : ZMod p))⁻¹ * (an.1 : ZMod p) := by
        rw [inv_mul_cancel_right₀ ha_ne]
      _ = x * (an.1 : ZMod p) := by rw [h]
      _ = (an.1 : ZMod p) * x := mul_comm _ _
  · intro h
    rw [h, mul_comm (an.1 : ZMod p) x, mul_inv_cancel_right₀ ha_ne]

/-- Sharp `2 * A * N * (1 + log p) ^ 2` second-moment bound for `shiftMultiplicity` when `1 ≤ A ≤ N`
and `2 * A * N < p`. -/
public theorem sum_sq_shiftMultiplicity_le_two {p : ℕ} [Fact p.Prime] (M : ℤ) {N A : ℕ}
    (hA1 : 1 ≤ A) (hAN : A ≤ N) (h2AN : 2 * A * N < p) :
    ∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2 ≤
      2 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
  have hAp : A < p := lt_prime_of_two_mul_lt hA1 hAN h2AN
  have hcongr :
      (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2) =
        ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [shiftMultiplicity_eq_shiftFiberCount M N hAp x]
  rw [hcongr]
  exact sum_sq_shiftFiberCount_le_two M hA1 hAN h2AN

/-- **Dispersion `L²` Bound for `shiftMultiplicity` (`sum_sq_shiftMultiplicity_le`)**:
Under `[Fact p.Prime]`, `1 ≤ A`, `A ≤ N`, and `2 * A * N < p`,
`∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2 ≤ 4 * A * N * (1 + log p) ^ 2`. -/
public theorem sum_sq_shiftMultiplicity_le {p : ℕ} [Fact p.Prime] (M : ℤ) {N A : ℕ}
    (hA1 : 1 ≤ A) (hAN : A ≤ N) (h2AN : 2 * A * N < p) :
    ∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2 ≤
      4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
  have hAp : A < p := lt_prime_of_two_mul_lt hA1 hAN h2AN
  have hcongr :
      (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2) =
        ∑ x : ZMod p, (shiftFiberCount p M N A x : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [shiftMultiplicity_eq_shiftFiberCount M N hAp x]
  rw [hcongr]
  exact sum_sq_shiftFiberCount_le M hA1 hAN h2AN

/-- **Short-Sum Image Reduction (`shiftedShortSum_eq_sum_image`)**:
Whenever `B < p`, `(Nat.cast : ℕ → ZMod p)` embeds `Finset.Icc 1 B` injectively into `ZMod p`, so
`shiftedShortSum χ B x` equals the `Finset` character shift sum over `(Icc 1 B).image Nat.cast`
of exact cardinality `B`. -/
public theorem shiftedShortSum_eq_sum_image {p B : ℕ} (χ : MulChar (ZMod p) ℂ) (hBp : B < p)
    (x : ZMod p) :
    shiftedShortSum χ B x =
      ∑ z ∈ (Finset.Icc 1 B).image (Nat.cast : ℕ → ZMod p), χ (x + z) := by
  rw [shiftedShortSum_def]
  exact (Finset.sum_image (f := fun z : ZMod p ↦ χ (x + z)) fun b₁ hb₁ b₂ hb₂ heq ↦
    injOn_natCast_Icc_of_lt hBp hb₁ hb₂ heq).symm

/-- Sharp two-term Burgess `2r`-th moment bound for `shiftedShortSum χ B` when `B < p`:
`∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r) ≤ (2r)! * p * B ^ r + (2r - 1) * B ^ (2r) * √p`. -/
public theorem sum_norm_shiftedShortSum_pow_two_mul_le_burgess_moment {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {B r : ℕ} (hr : 1 ≤ r) (hBp : B < p) :
    (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) ≤
      ((2 * r).factorial : ℝ) * (p : ℝ) * (B : ℝ) ^ r +
        ((2 * r - 1 : ℕ) : ℝ) * (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) := by
  set B_set : Finset (ZMod p) := (Finset.Icc 1 B).image (Nat.cast : ℕ → ZMod p)
  have hcongr :
      (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) =
        ∑ x : ZMod p, ‖∑ z ∈ B_set, χ (x + z)‖ ^ (2 * r) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [shiftedShortSum_eq_sum_image χ hBp x]
  rw [hcongr]
  have hmom := MultiplicativeShiftSum.sum_norm_pow_two_mul_le_burgess_moment hχ B_set hr
  rwa [card_image_natCast_Icc_of_lt hBp] at hmom

/-- **Factorial-Constant Burgess `2r`-th Moment Bound for `shiftedShortSum`
(`sum_norm_shiftedShortSum_pow_two_mul_le`)**:
For prime `p`, nonprincipal `χ ≠ 1`, `r ≥ 1`, and `B < p`,
`∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r) ≤ (2r)! * (p * B ^ r + B ^ (2r) * √p)`. -/
public theorem sum_norm_shiftedShortSum_pow_two_mul_le {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {B r : ℕ} (hr : 1 ≤ r) (hBp : B < p) :
    (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) ≤
      ((2 * r).factorial : ℝ) *
        ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)) := by
  set B_set : Finset (ZMod p) := (Finset.Icc 1 B).image (Nat.cast : ℕ → ZMod p)
  have hcongr :
      (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) =
        ∑ x : ZMod p, ‖∑ z ∈ B_set, χ (x + z)‖ ^ (2 * r) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [shiftedShortSum_eq_sum_image χ hBp x]
  rw [hcongr]
  have hmom := MultiplicativeShiftSum.sum_norm_pow_two_mul_le_factorial_moment hχ B_set hr
  rwa [card_image_natCast_Icc_of_lt hBp] at hmom

/-- **Modulus Admissibility of `burgessScaleB` (`burgessScaleB_lt_prime`)**:
For every `p ≥ 2` and `r ≥ 1`, `burgessScaleB p r < p`
(since `(1 / 2) * p ^ (1 / (2r)) ≤ p / 2 < p`). -/
public theorem burgessScaleB_lt_prime {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) :
    burgessScaleB p r < p := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hexp_le : 1 / (2 * (r : ℝ)) ≤ (1 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrpow_le : (p : ℝ) ^ (1 / (2 * (r : ℝ))) ≤ (p : ℝ) := by
    calc
      (p : ℝ) ^ (1 / (2 * (r : ℝ))) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
      _ = (p : ℝ) := Real.rpow_one _
  have hB_le : (burgessScaleB p r : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) :=
    (burgessScaleB_le p r).trans (by linarith)
  have hB_lt : (burgessScaleB p r : ℝ) < (p : ℝ) := by linarith
  exact_mod_cast hB_lt

/-! ### Section 2: Explicit Burgess Constants, Amplification Step, and Logarithmic Burgess Bound -/

/-- Explicit logarithmic Burgess character constant `burgessMasterConst r ((2 * r).factorial)`
specialized to the factorial moment constant `K_mom = (2r)!` from Lemma 12.8. -/
noncomputable def burgessCharLogConst (r : ℕ) : ℝ :=
  burgessMasterConst r ((2 * r).factorial : ℝ)

/-- Definitional expansion of `burgessCharLogConst`. -/
theorem burgessCharLogConst_def (r : ℕ) :
    burgessCharLogConst r = burgessMasterConst r ((2 * r).factorial : ℝ) := rfl

/-- At `r = 0`, `burgessCharLogConst 0 = 2048`. -/
@[simp]
theorem burgessCharLogConst_zero : burgessCharLogConst 0 = 2048 := by
  rw [burgessCharLogConst_def]
  simp

/-- At `r = 1`, `burgessCharLogConst 1 = 4096`. -/
@[simp]
theorem burgessCharLogConst_one : burgessCharLogConst 1 = 4096 := by
  rw [burgessCharLogConst_def, burgessMasterConst_def]
  norm_num [Nat.factorial]

/-- At `r = 2`, `burgessCharLogConst 2 = 49152` (`2048 * 4! = 2048 * 24`). -/
theorem burgessCharLogConst_two : burgessCharLogConst 2 = 49152 := by
  rw [burgessCharLogConst_def, burgessMasterConst_def]
  norm_num [Nat.factorial]

/-- Strict positivity `0 < burgessCharLogConst r` for every `r : ℕ`. -/
theorem burgessCharLogConst_pos (r : ℕ) : 0 < burgessCharLogConst r := by
  rw [burgessCharLogConst_def]
  have hfac : (1 : ℝ) ≤ ((2 * r).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * r)
  exact burgessMasterConst_pos r hfac

/-- Unconditional concrete witnesses for `burgessCharLogConst`. -/
theorem witness_burgessCharLogConst :
    burgessCharLogConst 1 = 4096 ∧
      burgessCharLogConst 2 = 49152 ∧
      burgessCharLogConst 1 < burgessCharLogConst 2 := by
  rw [burgessCharLogConst_one, burgessCharLogConst_two]
  norm_num

/-- Explicit `p ^ ε`-absorbed Burgess character constant
`burgessEpsConst r ((2 * r).factorial) ε = burgessCharLogConst r * (1 + 1 / ε)`. -/
noncomputable def burgessCharConst (r : ℕ) (ε : ℝ) : ℝ :=
  burgessEpsConst r ((2 * r).factorial : ℝ) ε

/-- Definitional expansion of `burgessCharConst`. -/
theorem burgessCharConst_def (r : ℕ) (ε : ℝ) :
    burgessCharConst r ε = burgessEpsConst r ((2 * r).factorial : ℝ) ε := rfl

/-- Factorization `burgessCharConst r ε = burgessCharLogConst r * (1 + 1 / ε)`. -/
theorem burgessCharConst_eq_mul_logConst (r : ℕ) (ε : ℝ) :
    burgessCharConst r ε = burgessCharLogConst r * (1 + 1 / ε) := by
  rw [burgessCharConst_def, burgessEpsConst_def, burgessCharLogConst_def]

/-- At `(r, ε) = (0, 1)`, `burgessCharConst 0 1 = 4096`. -/
@[simp]
theorem burgessCharConst_zero_one : burgessCharConst 0 1 = 4096 := by
  rw [burgessCharConst_eq_mul_logConst, burgessCharLogConst_zero]
  norm_num

/-- At `(r, ε) = (1, 1)`, `burgessCharConst 1 1 = 8192`. -/
@[simp]
theorem burgessCharConst_one_one : burgessCharConst 1 1 = 8192 := by
  rw [burgessCharConst_eq_mul_logConst, burgessCharLogConst_one]
  norm_num

/-- At `(r, ε) = (2, 1 / 2)`, `burgessCharConst 2 2⁻¹ = 147456`. -/
theorem burgessCharConst_two_half : burgessCharConst 2 2⁻¹ = 147456 := by
  rw [burgessCharConst_eq_mul_logConst, burgessCharLogConst_two]
  norm_num

/-- Strict positivity `0 < burgessCharConst r ε` for every `r : ℕ` and `0 < ε`. -/
theorem burgessCharConst_pos (r : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < burgessCharConst r ε := by
  rw [burgessCharConst_def]
  have hfac : (1 : ℝ) ≤ ((2 * r).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * r)
  exact burgessEpsConst_pos r hfac hε

/-- Unconditional concrete witnesses for `burgessCharConst`. -/
theorem witness_burgessCharConst :
    burgessCharConst 1 1 = 8192 ∧
      burgessCharConst 2 2⁻¹ = 147456 ∧
      0 < burgessCharConst 2 2⁻¹ :=
  ⟨burgessCharConst_one_one, burgessCharConst_two_half, burgessCharConst_pos 2 (by positivity)⟩

/-- **Single-Step Burgess Amplification Inequality
(`norm_intervalCharSum_mul_le_amplification_step`)**:
Combines the bilinear three-factor Hölder dispersion step, the `shiftMultiplicity` `L²` bound, and
the `shiftedShortSum` `2r`-th moment bound for any admissible integer scales `(A, B)`. -/
theorem norm_intervalCharSum_mul_le_amplification_step {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) {A B r : ℕ}
    (hr : 1 ≤ r) (hA1 : 1 ≤ A) (hAN : A ≤ N) (hBp : B < p) (h2AN : 2 * A * N < p) :
    (A : ℝ) * (B : ℝ) * ‖intervalCharSum χ M N‖ ≤
      ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ (1 / (2 * (r : ℝ))) *
        ((((2 * r).factorial : ℝ) *
          ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)))) ^
          (1 / (2 * (r : ℝ))) +
      ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        (‖intervalCharSum χ M (a * b)‖ + ‖intervalCharSum χ (M + (N : ℤ)) (a * b)‖) := by
  have hAp : A < p := lt_prime_of_two_mul_lt hA1 hAN h2AN
  have hdisp := norm_intervalCharSum_mul_le_holder_dispersion χ M N (B := B) hAp hr
  have hexp_nn : (0 : ℝ) ≤ 1 / (2 * (r : ℝ)) := by positivity
  have hL2_nn : (0 : ℝ) ≤ ∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmom_nn : (0 : ℝ) ≤ ∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
  have hL2_rpow :
      (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
        (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ (1 / (2 * (r : ℝ))) :=
    Real.rpow_le_rpow hL2_nn (sum_sq_shiftMultiplicity_le M hA1 hAN h2AN) hexp_nn
  have hmom_rpow :
      (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) ≤
        ((((2 * r).factorial : ℝ) *
          ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)))) ^
          (1 / (2 * (r : ℝ))) :=
    Real.rpow_le_rpow hmom_nn (sum_norm_shiftedShortSum_pow_two_mul_le hχ hr hBp) hexp_nn
  have hAN_nn : (0 : ℝ) ≤ ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) := by positivity
  have hprod_le :
      ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) ≤
        ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          ((((2 * r).factorial : ℝ) *
            ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)))) ^
            (1 / (2 * (r : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hL2_rpow hAN_nn) hmom_rpow
      (by positivity) (by positivity)
  linarith

/-- Logarithmic Burgess character sum bound in `intervalCharSum` / `burgessExponent` notation. -/
theorem norm_intervalCharSum_le_burgess_log {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) (M : ℤ) (N : ℕ) :
    ‖intervalCharSum χ M N‖ ≤
      burgessCharLogConst r * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hK_mom : (1 : ℝ) ≤ ((2 * r).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * r)
  have h_zero : ∀ M' : ℤ, ‖intervalCharSum χ M' 0‖ = 0 := fun M' ↦ by simp
  have h_pv : ∀ (M' : ℤ) (N' : ℕ),
      ‖intervalCharSum χ M' N'‖ ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
    intro M' N'
    rw [intervalCharSum_def]
    exact norm_sum_Ioc_mulChar_le_polyaVinogradov hχ M' N'
  rw [burgessCharLogConst_def]
  refine burgess_strong_induction_closure hp2 hr (fun _ _ ↦ norm_nonneg _) h_zero
    (fun M' N' ↦ norm_intervalCharSum_le χ M' N') h_pv hK_mom ?_ M N
  intro M' N' _ _ _ _ hA1 _ hAN _ _ h2AN
  exact norm_intervalCharSum_mul_le_amplification_step hχ M' N' hr hA1 hAN
    (burgessScaleB_lt_prime hp2 hr) h2AN

/-- Logarithmic Burgess character sum bound on `Finset.Ioc M (M + (N : ℤ))` with
`burgessExponent r`. -/
theorem norm_sum_Ioc_mulChar_le_burgess_log_exponent {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharLogConst r * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  rw [← intervalCharSum_def]
  exact norm_intervalCharSum_le_burgess_log hχ hr M N

/-- **Unconditional Logarithmic Burgess Prime Character Sum Theorem
(`norm_sum_Ioc_mulChar_le_burgess_log`)**:
For every prime `p`, nonprincipal character `χ ≠ 1` on `ZMod p`, integer `r ≥ 1`, interval origin
`M : ℤ`, and interval length `N : ℕ`,
`‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖ ≤
  burgessCharLogConst r * N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 * r ^ 2)) * (1 + log p)`. -/
theorem norm_sum_Ioc_mulChar_le_burgess_log {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharLogConst r * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) * (1 + Real.log (p : ℝ)) := by
  rw [← burgessExponent_def]
  exact norm_sum_Ioc_mulChar_le_burgess_log_exponent hχ hr M N

/-- `DirichletCharacter ℂ p` form of `norm_sum_Ioc_mulChar_le_burgess_log`. -/
theorem norm_sum_Ioc_dirichletCharacter_le_burgess_log {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharLogConst r * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) * (1 + Real.log (p : ℝ)) :=
  norm_sum_Ioc_mulChar_le_burgess_log (χ := (χ : MulChar (ZMod p) ℂ)) hχ hr M N

/-- Natural-number interval form of `norm_sum_Ioc_dirichletCharacter_le_burgess_log` over
`n ∈ Finset.Ioc M (M + N)` (`M N : ℕ`). -/
theorem norm_sum_Ioc_nat_dirichletCharacter_le_burgess_log {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod p)‖ ≤
      burgessCharLogConst r * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) * (1 + Real.log (p : ℝ)) := by
  rw [sum_Ioc_nat_eq_sum_Ioc_int]
  exact norm_sum_Ioc_dirichletCharacter_le_burgess_log hχ hr (M : ℤ) N

/-! ### Section 3: Headline `p ^ ((r + 1) / (4 r ^ 2) + ε)` Bounds and `p ^ (1 / 4 + δ)` Saving -/

/-- Absorbed `p ^ (burgessExponent r + ε)` Burgess bound in `intervalCharSum` notation. -/
theorem norm_intervalCharSum_le_burgess {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (M : ℤ) (N : ℕ) :
    ‖intervalCharSum χ M N‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (burgessExponent r + ε) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog_bound := norm_intervalCharSum_le_burgess_log hχ hr M N
  have hC_pos := burgessCharLogConst_pos r
  have habs := one_add_log_le_const_mul_rpow hε hp1
  refine (hlog_bound.trans (mul_le_mul_of_nonneg_left habs (by positivity))).trans_eq ?_
  rw [burgessCharConst_eq_mul_logConst, Real.rpow_add hp_pos]
  ring

/-- `burgessExponent r + ε` form of the Burgess bound on `Finset.Ioc M (M + (N : ℤ))`. -/
theorem norm_sum_Ioc_mulChar_le_burgess_exponent {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (burgessExponent r + ε) := by
  rw [← intervalCharSum_def]
  exact norm_intervalCharSum_le_burgess hχ hr hε M N

/-- **Headline Burgess Prime Character Sum Theorem (`norm_sum_Ioc_mulChar_le_burgess`)**:
For every prime `p`, nonprincipal character `χ ≠ 1` on `ZMod p`, integer `r ≥ 1`, `ε > 0`, origin
`M : ℤ`, and length `N : ℕ`,
`‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖ ≤
  burgessCharConst r ε * N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 * r ^ 2) + ε)`. -/
theorem norm_sum_Ioc_mulChar_le_burgess {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  rw [← burgessExponent_def]
  exact norm_sum_Ioc_mulChar_le_burgess_exponent hχ hr hε M N

/-- **Uniform Existential Burgess Character Sum Bound (`exists_burgess_mulChar_bound`)**:
For every `r ≥ 1` and `ε > 0`, there exists `C > 0` (depending ONLY on `r` and `ε`, uniform across
all primes `p`, all nonprincipal `χ ≠ 1`, all `M : ℤ`, and all `N : ℕ`) such that
`‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖ ≤ C * N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 * r ^ 2) + ε)`. -/
theorem exists_burgess_mulChar_bound {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ), χ ≠ 1 →
      ∀ (M : ℤ) (N : ℕ),
        ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
  ⟨burgessCharConst r ε, burgessCharConst_pos r hε,
    fun _ _ _ hχ M N ↦ norm_sum_Ioc_mulChar_le_burgess hχ hr hε M N⟩

/-- **Headline Burgess Bound for Prime-Modulus Dirichlet Characters
(`norm_sum_Ioc_dirichletCharacter_le_burgess`)**:
For every prime `p`, nonprincipal `χ : DirichletCharacter ℂ p` (`χ ≠ 1`), `r ≥ 1`, `ε > 0`,
`M : ℤ`, and `N : ℕ`,
`‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖ ≤
  burgessCharConst r ε * N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 * r ^ 2) + ε)`. -/
theorem norm_sum_Ioc_dirichletCharacter_le_burgess {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
  norm_sum_Ioc_mulChar_le_burgess (χ := (χ : MulChar (ZMod p) ℂ)) hχ hr hε M N

/-- **Uniform Existential Burgess Bound for Dirichlet Characters
(`exists_burgess_dirichletCharacter_bound`)**:
For every `r ≥ 1` and `ε > 0`, there exists `C > 0` uniform in `p`, `χ ≠ 1`, `M : ℤ`, and `N : ℕ`
with `‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖ ≤ C * N ^ (1 - 1 / r) * p ^ ((r+1)/(4 r^2) + ε)`. -/
theorem exists_burgess_dirichletCharacter_bound {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p), χ ≠ 1 →
      ∀ (M : ℤ) (N : ℕ),
        ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
          C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
  ⟨burgessCharConst r ε, burgessCharConst_pos r hε,
    fun _ _ _ hχ M N ↦ norm_sum_Ioc_dirichletCharacter_le_burgess hχ hr hε M N⟩

/-- Natural-number interval Burgess bound for `MulChar (ZMod p) ℂ` over `Finset.Ioc M (M + N)`
(`M N : ℕ`). -/
theorem norm_sum_Ioc_nat_mulChar_le_burgess {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  rw [sum_Ioc_nat_eq_sum_Ioc_int]
  exact norm_sum_Ioc_mulChar_le_burgess hχ hr hε (M : ℤ) N

/-- **Natural-Number Interval Burgess Bound for Dirichlet Characters
(`norm_sum_Ioc_nat_dirichletCharacter_le_burgess`)**:
For every prime `p`, nonprincipal `χ : DirichletCharacter ℂ p` (`χ ≠ 1`), `r ≥ 1`, `ε > 0`, and
`M N : ℕ`,
`‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod p)‖ ≤
  burgessCharConst r ε * N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 * r ^ 2) + ε)`. -/
theorem norm_sum_Ioc_nat_dirichletCharacter_le_burgess {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
  norm_sum_Ioc_nat_mulChar_le_burgess (χ := (χ : MulChar (ZMod p) ℂ)) hχ hr hε M N

/-- Initial-interval `[1, N]` Burgess bound for prime-modulus Dirichlet characters (`M = 0`). -/
theorem norm_sum_Icc_one_dirichletCharacter_le_burgess {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  rw [sum_Icc_one_eq_sum_Ioc_zero_int]
  exact norm_sum_Ioc_dirichletCharacter_le_burgess hχ hr hε 0 N

/-- Explicit quantitative sub-quarter power-saving bound at rank `r := burgessSubquarterRank δ`,
`ε := δ / (8 * r)`, and saving exponent `η := δ / (4 * r)`. -/
theorem norm_sum_Ioc_mulChar_subquarter_saving_of_rank {δ : ℝ} (hδ : 0 < δ)
    {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (M : ℤ) {N : ℕ}
    (hN : (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ)) :
    let r := burgessSubquarterRank δ
    let ε := δ / (8 * (r : ℝ))
    let η := δ / (4 * (r : ℝ))
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      burgessCharConst r ε * (N : ℝ) * (p : ℝ) ^ (-η) := by
  dsimp only
  set r := burgessSubquarterRank δ
  set ε : ℝ := δ / (8 * (r : ℝ))
  set η : ℝ := δ / (4 * (r : ℝ))
  have hr2 : 2 ≤ r := two_le_burgessSubquarterRank hδ
  have hr1 : 1 ≤ r := le_trans (by norm_num : 1 ≤ 2) hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hr2
  have hε : 0 < ε := by positivity
  have hC_pos : 0 < burgessCharConst r ε := burgessCharConst_pos r hε
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hburg := norm_sum_Ioc_mulChar_le_burgess_exponent hχ hr1 hε M N
  have hsave := quarter_plus_delta_saving_of_rank hδ hp2 hN
  calc
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
        burgessCharConst r ε *
          ((N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε)) := by
      linarith
    _ ≤ burgessCharConst r ε * ((N : ℝ) * (p : ℝ) ^ (-η)) :=
      mul_le_mul_of_nonneg_left hsave hC_pos.le
    _ = burgessCharConst r ε * (N : ℝ) * (p : ℝ) ^ (-η) := by ring

/-- **Sub-Quarter `p ^ (1 / 4 + δ)` Power-Saving Subconvexity Theorem
(`exists_burgess_subquarter_power_saving`)**:
For every `δ > 0`, there exist `r ≥ 2`, `η > 0`, and `C > 0` such that for every prime `p`, every
nonprincipal `χ ≠ 1` on `ZMod p`, every `M : ℤ`, and every `N : ℕ` with `p ^ (1 / 4 + δ) ≤ N`,
`‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖ ≤ C * N * p ^ (-η)`. -/
theorem exists_burgess_subquarter_power_saving {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ≥ (2 : ℕ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ), χ ≠ 1 →
        ∀ (M : ℤ) (N : ℕ), (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ) →
          ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
            C * (N : ℝ) * (p : ℝ) ^ (-η) := by
  set r := burgessSubquarterRank δ
  have hr2 : 2 ≤ r := two_le_burgessSubquarterRank hδ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hr2
  set ε : ℝ := δ / (8 * (r : ℝ))
  set η : ℝ := δ / (4 * (r : ℝ))
  have hε : 0 < ε := by positivity
  have hη : 0 < η := by positivity
  exact ⟨r, hr2, η, hη, burgessCharConst r ε, burgessCharConst_pos r hε,
    fun _ _ _ hχ M _ hN ↦ norm_sum_Ioc_mulChar_subquarter_saving_of_rank hδ hχ M hN⟩

/-- `DirichletCharacter ℂ p` form of `exists_burgess_subquarter_power_saving`. -/
theorem exists_burgess_dirichletCharacter_subquarter_power_saving {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ≥ (2 : ℕ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p), χ ≠ 1 →
        ∀ (M : ℤ) (N : ℕ), (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ) →
          ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
            C * (N : ℝ) * (p : ℝ) ^ (-η) := by
  obtain ⟨r, hr2, η, hη, C, hC, hbound⟩ := exists_burgess_subquarter_power_saving hδ
  exact ⟨r, hr2, η, hη, C, hC,
    fun p _ χ hχ M N hN ↦ hbound p (χ : MulChar (ZMod p) ℂ) hχ M N hN⟩

/-- Natural-number interval `DirichletCharacter ℂ p` form of
`exists_burgess_subquarter_power_saving`. -/
theorem exists_burgess_nat_dirichletCharacter_subquarter_power_saving {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ≥ (2 : ℕ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p), χ ≠ 1 →
        ∀ (M N : ℕ), (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ) →
          ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod p)‖ ≤
            C * (N : ℝ) * (p : ℝ) ^ (-η) := by
  obtain ⟨r, hr2, η, hη, C, hC, hbound⟩ :=
    exists_burgess_dirichletCharacter_subquarter_power_saving hδ
  refine ⟨r, hr2, η, hη, C, hC, fun p _ χ hχ M N hN ↦ ?_⟩
  rw [sum_Ioc_nat_eq_sum_Ioc_int]
  exact hbound p χ hχ (M : ℤ) N hN

/-! ### Section 4: Concrete Non-Vacuity Witnesses and Sharpness Counterexamples -/

/-- Concrete modulo-`5` witness for `primeLegendreChar 5`, `shiftMultiplicity = shiftFiberCount`,
exact short-sum cancellation `∑_{n ∈ (0, 2]} χ_5(n) = 0`, and the rank-`2` Burgess bound at
`ε = 1 / 16` (`3 / 16 + 1 / 16 = 1 / 4`). -/
theorem witness_burgess_primeLegendreChar_five :
    primeLegendreChar 5 ≠ 1 ∧
      shiftMultiplicity 5 0 2 2 1 = shiftFiberCount 5 0 2 2 1 ∧
      ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (2 : ℤ)), primeLegendreChar 5 (n : ZMod 5) = 0 ∧
      ∀ (M : ℤ) (N : ℕ),
        ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), primeLegendreChar 5 (n : ZMod 5)‖ ≤
          burgessCharConst 2 (1 / 16) * (N : ℝ) ^ (1 / 2 : ℝ) * (5 : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨primeLegendreChar_five_ne_one,
    shiftMultiplicity_eq_shiftFiberCount 0 2 (by norm_num : 2 < 5) 1, ?_, ?_⟩
  · have hpair : Finset.Ioc (0 : ℤ) (0 + (2 : ℤ)) = {1, 2} := by decide
    have hne12 : (1 : ℤ) ≠ 2 := by decide
    obtain ⟨hv1, hv2, _⟩ := primeLegendreChar_five_values
    rw [hpair, Finset.sum_pair hne12]
    change primeLegendreChar 5 1 + primeLegendreChar 5 2 = 0
    rw [hv1, hv2]
    ring
  · intro M N
    have hb := norm_sum_Ioc_mulChar_le_burgess primeLegendreChar_five_ne_one
      (r := 2) (by norm_num) (ε := 1 / 16) (by positivity) M N
    have hexpN : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have hexpp : (((2 : ℕ) : ℝ) + 1) / (4 * ((2 : ℕ) : ℝ) ^ 2) + 1 / 16 = 1 / 4 := by norm_num
    rw [hexpN, hexpp] at hb
    simpa using hb

/-- Concrete modulo-`7` witness for `primeLegendreChar 7`, exact evaluation
`‖∑_{n ∈ (0, 3]} χ_7(n)‖ = 1 < 3`, short-sum fourth-moment bound, and the rank-`2` logarithmic
Burgess bound. -/
theorem witness_burgess_primeLegendreChar_seven :
    primeLegendreChar 7 ≠ 1 ∧
      ‖∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (3 : ℤ)), primeLegendreChar 7 (n : ZMod 7)‖ = 1 ∧
      (∑ x : ZMod 7, ‖shiftedShortSum (primeLegendreChar 7) 2 x‖ ^ 4) ≤
        ((Nat.factorial 4 : ℕ) : ℝ) * (7 * (2 : ℝ) ^ 2 + (2 : ℝ) ^ 4 * Real.sqrt 7) ∧
      ∀ (M : ℤ) (N : ℕ),
        ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), primeLegendreChar 7 (n : ZMod 7)‖ ≤
          burgessCharLogConst 2 * (N : ℝ) ^ (1 / 2 : ℝ) *
            (7 : ℝ) ^ (3 / 16 : ℝ) * (1 + Real.log 7) := by
  refine ⟨primeLegendreChar_seven_ne_one, ?_, ?_, ?_⟩
  · have htriple : Finset.Ioc (0 : ℤ) (0 + (3 : ℤ)) = insert 1 {2, 3} := by decide
    have h1_not : (1 : ℤ) ∉ ({2, 3} : Finset ℤ) := by decide
    have hne23 : (2 : ℤ) ≠ 3 := by decide
    obtain ⟨hv1, hv3, _⟩ := primeLegendreChar_seven_values
    have hv2 : primeLegendreChar 7 2 = 1 := by
      have h9 : (2 : ZMod 7) = (3 : ZMod 7) * 3 := by decide
      rw [h9, map_mul, hv3]
      ring
    rw [htriple, Finset.sum_insert h1_not, Finset.sum_pair hne23]
    change ‖primeLegendreChar 7 1 + (primeLegendreChar 7 2 + primeLegendreChar 7 3)‖ = 1
    rw [hv1, hv2, hv3]
    norm_num
  · simpa using sum_norm_shiftedShortSum_pow_two_mul_le primeLegendreChar_seven_ne_one
      (B := 2) (r := 2) (by norm_num) (by norm_num : 2 < 7)
  · intro M N
    have hb := norm_sum_Ioc_mulChar_le_burgess_log primeLegendreChar_seven_ne_one
      (r := 2) (by norm_num) M N
    have hexpN : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have hexpp : (((2 : ℕ) : ℝ) + 1) / (4 * ((2 : ℕ) : ℝ) ^ 2) = 3 / 16 := by norm_num
    rw [hexpN, hexpp] at hb
    simpa using hb

/-- Unconditional existence of an odd prime `p ≥ 16`, nonprincipal Legendre character
`primeLegendreChar p ≠ 1`, and middle-window length `N` simultaneously satisfying all Burgess scale
admissibility conditions and the logarithmic Burgess bound. -/
theorem exists_admissible_prime_middle_window_burgess_witness :
    ∃ (p N : ℕ) (hp : Fact p.Prime),
      4 ^ 2 ≤ p ∧
        1 ≤ burgessScaleA p 2 N ∧
        1 ≤ burgessScaleB p 2 ∧
        burgessScaleA p 2 N * burgessScaleB p 2 < N ∧
        2 * burgessScaleA p 2 N * N < p ∧
        ∀ M : ℤ,
          ‖@intervalCharSum p (@primeLegendreChar p hp) M N‖ ≤
            burgessCharLogConst 2 * (N : ℝ) ^ (1 - 1 / (2 : ℝ)) *
              (p : ℝ) ^ burgessExponent 2 * (1 + Real.log (p : ℝ)) := by
  obtain ⟨p, N, hp_prime, hp16, hA1, hB1, hAB_lt, h2AN_lt⟩ :=
    exists_prime_middle_window_admissible
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hp_ne_two : p ≠ 2 := by omega
  have hχ_ne : @primeLegendreChar p hp ≠ 1 := @primeLegendreChar_ne_one p hp hp_ne_two
  refine ⟨p, N, hp, hp16, hA1, hB1, hAB_lt, h2AN_lt, fun M ↦ ?_⟩
  simpa using @norm_intervalCharSum_le_burgess_log p hp (@primeLegendreChar p hp) hχ_ne
    2 (by norm_num) M N

/-- **Unconditional Sub-Trivial and Sub-Pólya–Vinogradov Witness
(`exists_prime_strict_subtrivial_and_sub_pv_burgess_witness`)**:
There exist a prime `p`, a nonprincipal character `χ ≠ 1` on `ZMod p`, and an interval length
`N ≥ 1` (near `p ^ (3 / 8)`) such that FOR EVERY origin `M : ℤ`, the character sum is strictly
smaller than BOTH the trivial bound `N` AND the Pólya–Vinogradov barrier `√p`. -/
theorem exists_prime_strict_subtrivial_and_sub_pv_burgess_witness :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : MulChar (ZMod p) ℂ) (N : ℕ),
      χ ≠ 1 ∧ 1 ≤ N ∧
        ∀ M : ℤ,
          ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ < (N : ℝ) ∧
            ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ < Real.sqrt (p : ℝ) := by
  obtain ⟨r, _, η, hη, C, hC, hsave⟩ :=
    exists_burgess_subquarter_power_saving (δ := 1 / 8) (by positivity)
  set K₁ : ℝ := (C + 1) ^ (1 / η)
  set K₂ : ℝ := (2 * C + 1) ^ (8 : ℕ)
  set P₀ : ℕ := max 3 (Nat.ceil (max K₁ K₂) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes P₀
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hp3 : 3 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_ne_two : p ≠ 2 := by omega
  let χ : MulChar (ZMod p) ℂ := @primeLegendreChar p hp
  have hχ_ne : χ ≠ 1 := @primeLegendreChar_ne_one p hp hp_ne_two
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hp_gt_max : max K₁ K₂ < (p : ℝ) := by
    have hceil_lt : (Nat.ceil (max K₁ K₂) : ℝ) < (p : ℝ) := by
      have hnat : Nat.ceil (max K₁ K₂) + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
      have hlt : Nat.ceil (max K₁ K₂) < p := by omega
      exact_mod_cast hlt
    exact lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
  have hp_gt_K1 : K₁ < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hp_gt_max
  have hp_gt_K2 : K₂ < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp_gt_max
  set N : ℕ := Nat.ceil ((p : ℝ) ^ (3 / 8 : ℝ))
  have h38_eq : (1 / 4 : ℝ) + 1 / 8 = 3 / 8 := by norm_num
  have hp38_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hp1 (by positivity)
  have hN_ge_p38 : (p : ℝ) ^ (3 / 8 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_le_two : (N : ℝ) ≤ 2 * (p : ℝ) ^ (3 / 8 : ℝ) := by
    have hlt_add : (N : ℝ) < (p : ℝ) ^ (3 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hC_lt_pη : C < (p : ℝ) ^ η := by
    have hC1_pos : (0 : ℝ) < C + 1 := by linarith
    have h_rpow := Real.rpow_lt_rpow (by positivity) hp_gt_K1 hη
    have hK1_pow : K₁ ^ η = C + 1 := by
      dsimp [K₁]
      rw [← Real.rpow_mul hC1_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one]
    rw [hK1_pow] at h_rpow
    linarith
  have hCp_neg_lt_one : C * (p : ℝ) ^ (-η) < 1 := by
    have hp_neg : (p : ℝ) ^ (-η) = ((p : ℝ) ^ η)⁻¹ := Real.rpow_neg hp_pos.le η
    rw [hp_neg]
    exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hp_pos η)).mpr (by linarith)
  have h2C_lt_p18 : 2 * C < (p : ℝ) ^ (1 / 8 : ℝ) := by
    have h2C1_pos : (0 : ℝ) < 2 * C + 1 := by positivity
    have h_rpow := Real.rpow_lt_rpow (by positivity) hp_gt_K2 (by positivity : (0 : ℝ) < 1 / 8)
    have hK2_pow : K₂ ^ (1 / 8 : ℝ) = 2 * C + 1 := by
      dsimp [K₂]
      rw [← Real.rpow_natCast (2 * C + 1) 8, ← Real.rpow_mul h2C1_pos.le]
      norm_num
    rw [hK2_pow] at h_rpow
    linarith
  refine ⟨p, hp, χ, N, hχ_ne, hN1, fun M ↦ ?_⟩
  have hN_thresh : (p : ℝ) ^ ((1 / 4 : ℝ) + 1 / 8) ≤ (N : ℝ) := by
    rw [h38_eq]
    exact hN_ge_p38
  have hbound_M := @hsave p hp χ hχ_ne M N hN_thresh
  refine ⟨?_, ?_⟩
  · calc
      ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
          C * (N : ℝ) * (p : ℝ) ^ (-η) := hbound_M
      _ = (N : ℝ) * (C * (p : ℝ) ^ (-η)) := by ring
      _ < (N : ℝ) * 1 := mul_lt_mul_of_pos_left hCp_neg_lt_one hN_pos
      _ = (N : ℝ) := mul_one _
  · have hp_neg_le_one : (p : ℝ) ^ (-η) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    have hsqrt_split : Real.sqrt (p : ℝ) = (p : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
      norm_num
    calc
      ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
          C * (N : ℝ) * (p : ℝ) ^ (-η) := hbound_M
      _ ≤ C * (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hp_neg_le_one (by positivity)
      _ = C * (N : ℝ) := mul_one _
      _ ≤ C * (2 * (p : ℝ) ^ (3 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hN_le_two hC.le
      _ = (p : ℝ) ^ (3 / 8 : ℝ) * (2 * C) := by ring
      _ < (p : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) :=
        mul_lt_mul_of_pos_left h2C_lt_p18 (Real.rpow_pos_of_pos hp_pos _)
      _ = Real.sqrt (p : ℝ) := hsqrt_split.symm

/-- Exact evaluation of the principal character sum on any sub-period interval `(0, N]` with
`N < p`: every `n ∈ (0, N]` is coprime to `p`, so `‖∑ n ∈ Ioc 0 N, 1 (n : ZMod p)‖ = N`. -/
theorem norm_sum_Ioc_principal_mulChar_subperiod {p : ℕ} [Fact p.Prime] {N : ℕ} (hNp : N < p) :
    ‖∑ n ∈ Finset.Ioc (0 : ℤ) (N : ℤ), (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ = (N : ℝ) := by
  have h0 : (N : ℤ) = (0 : ℤ) + (N : ℤ) := (zero_add _).symm
  rw [h0, ← sum_Icc_one_eq_sum_Ioc_zero_int]
  have hones : ∀ n ∈ Finset.Icc 1 N, (1 : MulChar (ZMod p) ℂ) (n : ZMod p) = 1 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hne : (n : ZMod p) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt hn1 (lt_of_le_of_lt hnN hNp)
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hne)
  rw [Finset.sum_congr rfl hones, Finset.sum_const, Nat.card_Icc, nsmul_one]
  have hcard : N + 1 - 1 = N := by omega
  rw [hcard, Complex.norm_natCast]

/-- **Sub-Period Principal-Character Sharpness Theorem
(`exists_prime_principal_mulChar_gt_burgess`)**:
The hypothesis `χ ≠ 1` in Burgess's theorem cannot be dropped even on strictly sub-period intervals
`1 ≤ N < p`: for every `r ≥ 2`, `ε < 1 / (4 * r)`, and `C > 0`, there exist a prime `p` and
`1 ≤ N < p` such that
`‖∑ n ∈ Ioc 0 N, (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ >
  C * N ^ (1 - 1 / r) * p ^ (burgessExponent r + ε)`. -/
theorem exists_prime_principal_mulChar_gt_burgess {r : ℕ} (hr : 2 ≤ r) {ε : ℝ}
    (hε_lt : ε < 1 / (4 * (r : ℝ))) {C : ℝ} (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℕ),
      1 ≤ N ∧ N < p ∧
        C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) <
          ‖∑ n ∈ Finset.Ioc (0 : ℤ) (N : ℤ), (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ := by
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set γ : ℝ := (3 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2) - ε
  have hγ_pos : 0 < γ := by
    have h14_lt : 1 / (4 * (r : ℝ)) < (3 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  set P₀ : ℕ := max 3 (Nat.ceil ((2 * C + 1) ^ (1 / γ)) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes P₀
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hp3 : 3 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_real3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set N : ℕ := p - 1
  have hN1 : 1 ≤ N := by omega
  have hNp : N < p := by omega
  have hN_le_p : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hNp.le
  have hp_div_two_le_N : (p : ℝ) / 2 ≤ (N : ℝ) := by
    have hsub : (N : ℝ) = (p : ℝ) - 1 := by
      dsimp [N]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    linarith
  have hp_gt_base : (2 * C + 1) ^ (1 / γ) < (p : ℝ) := by
    have hnat : Nat.ceil ((2 * C + 1) ^ (1 / γ)) + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
    have hlt : Nat.ceil ((2 * C + 1) ^ (1 / γ)) < p := by omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
  have h2C_lt_pγ : 2 * C < (p : ℝ) ^ γ := by
    have hbase_pos : (0 : ℝ) < 2 * C + 1 := by positivity
    have hrpow := Real.rpow_lt_rpow (by positivity) hp_gt_base hγ_pos
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hrpow
    linarith
  refine ⟨p, hp, N, hN1, hNp, ?_⟩
  rw [@norm_sum_Ioc_principal_mulChar_subperiod p hp N hNp]
  have hexp_nn : (0 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    rw [sub_nonneg, div_le_one hr_pos]
    linarith
  have hN_rpow_le : (N : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (p : ℝ) ^ (1 - 1 / (r : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_p hexp_nn
  have hexp_id : (1 - 1 / (r : ℝ)) + (burgessExponent r + ε) = 1 - γ := by
    dsimp [γ]
    rw [burgessExponent_def]
    field_simp
    ring
  have hp_one_sub : (p : ℝ) ^ (1 - γ) = (p : ℝ) * ((p : ℝ) ^ γ)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_neg hp_pos.le]
  have hCp_lt : C * (p : ℝ) ^ (1 - γ) < (p : ℝ) / 2 := by
    rw [hp_one_sub]
    have hinv_lt : C * ((p : ℝ) ^ γ)⁻¹ < 1 / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hmul : C * ((p : ℝ) ^ γ)⁻¹ * 2 = (2 * C) * ((p : ℝ) ^ γ)⁻¹ := by ring
      rw [hmul]
      exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hp_pos γ)).mpr (by linarith)
    calc
      C * ((p : ℝ) * ((p : ℝ) ^ γ)⁻¹) = (p : ℝ) * (C * ((p : ℝ) ^ γ)⁻¹) := by ring
      _ < (p : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left hinv_lt hp_pos
      _ = (p : ℝ) / 2 := by ring
  calc
    C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) ≤
        C * (p : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN_rpow_le hC.le) (by positivity)
    _ = C * ((p : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε)) := by ring
    _ = C * (p : ℝ) ^ (1 - γ) := by rw [← Real.rpow_add hp_pos, hexp_id]
    _ < (p : ℝ) / 2 := hCp_lt
    _ ≤ (N : ℝ) := hp_div_two_le_N

/-- Fixed-prime unbounded-length failure for `χ = 1`: at every fixed prime `p`, `r ≥ 2`, `ε : ℝ`,
and `C : ℝ`, the Burgess bound fails for `χ = 1` over sufficiently long intervals `(0, p * k]`. -/
theorem not_forall_principal_mulChar_le_burgess_at_prime (p : ℕ) [Fact p.Prime]
    {r : ℕ} (hr : 2 ≤ r) (ε C : ℝ) :
    ¬ ∀ (M : ℤ) (N : ℕ),
      ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), (1 : MulChar (ZMod p) ℂ) (n : ZMod p)‖ ≤
        C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) := by
  intro hall
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_sub_pos : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ p - 1)
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set B_const : ℝ := max C 1 * (p : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε)
  have hB_pos : 0 < B_const := by positivity
  set k : ℕ := Nat.ceil ((B_const + 1) ^ (r : ℝ)) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt : (B_const + 1) ^ (r : ℝ) < (k : ℝ) := by
    have hlt : Nat.ceil ((B_const + 1) ^ (r : ℝ)) < k := by omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
  have hB1_lt_k_inv : B_const + 1 < (k : ℝ) ^ (1 / (r : ℝ)) := by
    have hrpow := Real.rpow_lt_rpow (by positivity) hk_gt (by positivity : (0 : ℝ) < 1 / (r : ℝ))
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ B_const + 1),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hinst := hall 0 (p * k)
  rw [zero_add, Nat.cast_mul, norm_sum_Ioc_principal_mulChar_mul_period k] at hinst
  have hpk_rpow :
      (((p * k : ℕ) : ℝ)) ^ (1 - 1 / (r : ℝ)) =
        (p : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 - 1 / (r : ℝ)) := by
    rw [Nat.cast_mul]
    exact Real.mul_rpow hp_pos.le hk_pos.le
  have hrhs_le :
      C * (((p * k : ℕ) : ℝ)) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) ≤
        B_const * (k : ℝ) ^ (1 - 1 / (r : ℝ)) := by
    rw [hpk_rpow]
    have hC_le : C ≤ max C 1 := le_max_left _ _
    have hfac_nn : (0 : ℝ) ≤ (p : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (burgessExponent r + ε) := by positivity
    calc
      C * ((p : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 - 1 / (r : ℝ))) *
          (p : ℝ) ^ (burgessExponent r + ε) =
          C * ((p : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (p : ℝ) ^ (burgessExponent r + ε)) := by ring
      _ ≤ max C 1 * ((p : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (p : ℝ) ^ (burgessExponent r + ε)) := mul_le_mul_of_nonneg_right hC_le hfac_nn
      _ = B_const * (k : ℝ) ^ (1 - 1 / (r : ℝ)) := by
        dsimp [B_const]
        ring
  have hk_split : (k : ℝ) = (k : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 / (r : ℝ)) := by
    rw [← Real.rpow_add hk_pos, sub_add_cancel, Real.rpow_one]
  have hB_lt_k : B_const * (k : ℝ) ^ (1 - 1 / (r : ℝ)) < (k : ℝ) := by
    have hpos_pow : (0 : ℝ) < (k : ℝ) ^ (1 - 1 / (r : ℝ)) := Real.rpow_pos_of_pos hk_pos _
    calc
      B_const * (k : ℝ) ^ (1 - 1 / (r : ℝ)) <
          (B_const + 1) * (k : ℝ) ^ (1 - 1 / (r : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) hpos_pow
      _ < (k : ℝ) ^ (1 / (r : ℝ)) * (k : ℝ) ^ (1 - 1 / (r : ℝ)) :=
        mul_lt_mul_of_pos_right hB1_lt_k_inv hpos_pow
      _ = (k : ℝ) ^ (1 - 1 / (r : ℝ)) * (k : ℝ) ^ (1 / (r : ℝ)) := mul_comm _ _
      _ = (k : ℝ) := hk_split.symm
  have hk_le_lhs : (k : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (k : ℝ) := by nlinarith
  linarith

/-- **Lower-Threshold Barrier (`burgess_rhs_gt_norm_sum_below_threshold`)**:
Below the Burgess threshold `1 ≤ N < p ^ ((r + 1) / (4 * r))`, the scale factor
`N ^ (1 - 1 / r) * p ^ ((r + 1) / (4 * r ^ 2))` strictly exceeds the trivial bound `N` (and hence
strictly exceeds `‖∑ n ∈ Ioc M (M + N), χ (n : ZMod p)‖` without yielding non-trivial saving). -/
theorem burgess_rhs_gt_norm_sum_below_threshold {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {r N : ℕ} (hr : 1 ≤ r) (hN1 : 1 ≤ N)
    (hN_lt : (N : ℝ) < (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ)))) (M : ℤ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤ (N : ℝ) ∧
      (N : ℝ) < (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rw [← intervalCharSum_def]
    exact norm_intervalCharSum_le χ M N
  · rw [← burgessExponent_def]
    exact burgess_bound_gt_trivial_strictly_below_threshold p hr hN1 hN_lt

end BurgessPrimeBound
