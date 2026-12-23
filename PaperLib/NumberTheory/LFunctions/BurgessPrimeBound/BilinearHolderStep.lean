module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Continuum-Shift Interval Decomposition, Bilinear Amplification, and Three-Factor Hölder Step

This module formalizes the combinatorial, algebraic, and analytic dispersion steps that open
Burgess's amplification method for short character sums modulo a prime $p$ (D. A. Burgess,
*Proc. London Math. Soc.* (3) **12** (1962), 193–206, §2, and H. Iwaniec and E. Kowalski,
*Analytic Number Theory*, AMS Colloquium Publications **53**, 2004, §12.4, equations
(12.47)–(12.53)), under standard Lean axioms:

1. **Exact continuum-shift interval identity (`sum_Ioc_sub_sum_Ioc_add`)**: for every abelian
   group $E$, function $f : \mathbb{Z} \to E$, basepoint $M \in \mathbb{Z}$, length
   $N \in \mathbb{N}$, and shift $s \in \mathbb{N}$ (including shifts $s > N$), subtracting the
   $s$-shifted sum on $(M, M + N]$ from the unshifted sum yields the exact boundary difference
   between $(M, M + s]$ and $(M + N, M + N + s]$.
2. **Incomplete interval character sums and shifted short sums (`intervalCharSum`,
   `shiftedShortSum`)**: algebraic API, periodicity, orthogonality of shifted short sums over a
   complete residue system, unit-modulus evaluation $\|\chi(x)\| = 1$ on invertible residues, and
   explicit unconditional character witnesses modulo $3$ and $5$.
3. **Multiplicative factor-out of $\chi(a)$ on $[1, A]$ and bilinear amplification
   (`norm_sum_Ioc_mul_le_bilinear_shift`)**: averaging over $(a, b) \in [1, A] \times [1, B]$ with
   $A < p$, interchanging the $b$-sum inside the $n$-sum, and factoring $\chi(n + a b) =
   \chi(a)\,\chi(n a^{-1} + b)$ modulo the prime $p$ together with a proved sharpness
   counterexample at $a = p$ showing that $A < p$ cannot be relaxed to $A \le p$.
4. **Three-factor $(1 - 1/r, 1/(2r), 1/(2r))$ finite Hölder inequality
   (`sum_mul_le_three_holder`)**: valid for every integer $r \ge 1$ and arbitrary nonnegative
   functions $\nu, G$ on any finite set, accompanied by general three-factor weighted Hölder,
   polynomial $(2r)$-th power elimination, exact equality on indicator and constant profiles, and
   an unconditional `Fin 2` sharpness theorem proving that the $L^1$ exponent $\theta = 1 - 1/r$
   is uniquely forced.
5. **Congruence-fiber multiplicity (`shiftMultiplicity`) and integrated Burgess dispersion**:
   collecting pairs $(a, n) \in [1, A] \times (M, M + N]$ by the modular ratio
   $x \equiv n a^{-1} \pmod{p}$ and applying `sum_mul_le_three_holder` yields equation (12.53) of
   Iwaniec and Kowalski.

## Main declarations

* `BurgessPrimeBound.sum_Ioc_add_sum_Ioc_shift`, `BurgessPrimeBound.sum_Ioc_sub_sum_Ioc_add`,
  `BurgessPrimeBound.norm_sum_Ioc_sub_sum_Ioc_add_le`,
  `BurgessPrimeBound.norm_sum_Ioc_le_norm_shift_add_boundary`: exact continuum-shift decomposition
  and seminormed triangle bounds on half-open integer intervals.
* `BurgessPrimeBound.intervalCharSum`, `BurgessPrimeBound.shiftedShortSum`: incomplete character
  sums over $(M, M + N]$ and residue-shifted short sums $\sum_{b=1}^B \chi(x + b)$, with
  definitional, `@[simp]`, periodicity, zero-mean, unit-norm, and concrete witness theorems.
* `BurgessPrimeBound.norm_mulChar_natCast_eq_one`,
  `BurgessPrimeBound.norm_sum_Icc_mulChar_dilated_eq`,
  `BurgessPrimeBound.norm_sum_Ioc_mul_le_bilinear_shift`,
  `BurgessPrimeBound.exists_factor_out_failure_at_prime`: multiplicative factor-out of $\chi(a)$,
  bilinear $[1, A] \times [1, B]$ shift amplification modulo $p$, and failure at $a = p$.
* `BurgessPrimeBound.sum_mul_le_three_holder`, `BurgessPrimeBound.sum_mul_mul_le_three_holder`,
  `BurgessPrimeBound.pow_two_mul_sum_mul_le_three_holder`,
  `BurgessPrimeBound.sum_mul_eq_three_holder_of_const`,
  `BurgessPrimeBound.three_holder_first_exponent_eq_iff`: three-factor finite Hölder dispersion
  inequality, equality profiles, and sharpness counterexamples.
* `BurgessPrimeBound.shiftMultiplicity`,
  `BurgessPrimeBound.norm_intervalCharSum_mul_le_holder_dispersion`,
  `BurgessPrimeBound.norm_intervalCharSum_mul_le_holder_dispersion_add_sq`: congruence-fiber
  multiplicity $\nu(x)$ and the integrated Burgess bilinear-Hölder dispersion bound.

*
  (`\label{subsec:burgess-bilinear-holder-step}`, D. A. Burgess, *Proc. London Math. Soc.* (3)
  **12**, 1962, 193–206, §2, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq.
  Publ. **53**, 2004, §12.4, eqs. (12.47)–(12.53)):
  - `\label{lem:burgess-interval-shift}`: `sum_Ioc_add_sum_Ioc_shift`, `sum_Ioc_sub_sum_Ioc_add`,
    `norm_sum_Ioc_sub_sum_Ioc_add_le`, `norm_sum_Ioc_le_norm_shift_add_boundary`.
  - `\label{def:burgess-char-sums}`: `intervalCharSum`, `intervalCharSum_def`, `shiftedShortSum`,
    `shiftedShortSum_def`.
  - `\label{prop:burgess-char-sums-basic}`: `intervalCharSum_zero`, `intervalCharSum_succ`,
    `intervalCharSum_one`, `intervalCharSum_add`, `intervalCharSum_add_period`,
    `intervalCharSum_sub_shift_eq`, `shiftedShortSum_zero`, `shiftedShortSum_succ`,
    `shiftedShortSum_one`, `shiftedShortSum_intCast_eq_intervalCharSum`,
    `shiftedShortSum_zero_shift_eq_intervalCharSum`, `sum_shiftedShortSum_eq_zero_of_ne_one`,
    `norm_mulChar_apply_eq_one_of_isUnit`, `norm_mulChar_apply_le_one`,
    `norm_intervalCharSum_le`, `norm_shiftedShortSum_le`.
  - `\label{prop:burgess-char-sum-witnesses}`: `intervalCharSum_one_mod_three_witness`,
    `intervalCharSum_one_mod_five_witness`, `exists_nontrivial_mulChar_mod_three_witness`.
  - `\label{thm:burgess-bilinear-shift}`: `natCast_zmod_ne_zero_of_pos_of_lt`,
    `norm_mulChar_natCast_eq_one`, `sum_Icc_mulChar_dilated_eq`,
    `norm_sum_Icc_mulChar_dilated_eq`, `norm_sum_Ioc_mul_le_bilinear_shift`,
    `norm_intervalCharSum_mul_le_bilinear_shift`,
    `norm_intervalCharSum_mul_le_shiftedShortSum_add_sq`.
  - `\label{prop:burgess-factor-out-sharpness}`: `exists_factor_out_failure_at_prime`.
  - `\label{thm:burgess-three-holder}`: `sum_mul_mul_le_three_holder`, `sum_mul_le_three_holder`,
    `pow_two_mul_sum_mul_le_three_holder`.
  - `\label{thm:burgess-three-holder-sharpness}`: `sum_mul_eq_three_holder_of_const`,
    `sum_mul_eq_three_holder_of_indicator`, `three_holder_concrete_witness_r_one`,
    `three_holder_concrete_witness_r_two`, `exists_fin_two_counterexample_of_gt_exponent`,
    `exists_fin_two_counterexample_of_lt_exponent`, `three_holder_first_exponent_eq_iff`.
  - `\label{def:burgess-shift-multiplicity}`: `shiftMultiplicity`, `shiftMultiplicity_def`,
    `shiftMultiplicity_zero_length`, `shiftMultiplicity_zero_amp`.
  - `\label{thm:burgess-dispersion-step}`: `sum_shiftMultiplicity_eq`,
    `sum_norm_shiftedShortSum_eq_sum_shiftMultiplicity`, `shiftMultiplicity_mod_three_witness`,
    `shiftMultiplicity_mod_five_witness`, `norm_intervalCharSum_mul_le_holder_dispersion`,
    `norm_intervalCharSum_mul_le_holder_dispersion_add_sq`.
-/

@[expose] public section

open scoped BigOperators

namespace BurgessPrimeBound

/-! ### 1. Exact continuum-shift decomposition on half-open integer intervals -/

private lemma Ioc_union_Ioc_int {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Ioc]
  omega

private lemma disjoint_Ioc_Ioc_int (a b c : ℤ) :
    Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx₁ hx₂
  rw [Finset.mem_Ioc] at hx₁ hx₂
  omega

private lemma sum_Ioc_consecutive_int {E : Type*} [AddCommMonoid E] (f : ℤ → E)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Finset.Ioc a b, f n) + (∑ n ∈ Finset.Ioc b c, f n) =
      ∑ n ∈ Finset.Ioc a c, f n := by
  rw [← Finset.sum_union (disjoint_Ioc_Ioc_int a b c)]
  rw [Ioc_union_Ioc_int hab hbc]

private lemma sum_Ioc_add_right_int {E : Type*} [AddCommMonoid E] (f : ℤ → E) (a b c : ℤ) :
    (∑ n ∈ Finset.Ioc a b, f (n + c)) = ∑ m ∈ Finset.Ioc (a + c) (b + c), f m := by
  refine Finset.sum_bij (fun n _ ↦ n + c) (fun n hn ↦ ?_) (fun _ _ _ _ hEq ↦ by omega)
    (fun m hm ↦ ⟨m - c, ?_, by omega⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Ioc] at hn ⊢
    omega
  · rw [Finset.mem_Ioc] at hm ⊢
    omega

private lemma Ioc_add_natCast_succ_eq_insert (a : ℤ) (k : ℕ) :
    Finset.Ioc a (a + ((k + 1 : ℕ) : ℤ)) =
      insert (a + (k : ℤ) + 1) (Finset.Ioc a (a + (k : ℤ))) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
  omega

private lemma sum_Ioc_add_natCast_succ {E : Type*} [AddCommMonoid E] (f : ℤ → E)
    (a : ℤ) (k : ℕ) :
    (∑ n ∈ Finset.Ioc a (a + ((k + 1 : ℕ) : ℤ)), f n) =
      (∑ n ∈ Finset.Ioc a (a + (k : ℤ)), f n) + f (a + (k : ℤ) + 1) := by
  rw [Ioc_add_natCast_succ_eq_insert]
  have hnotMem : a + (k : ℤ) + 1 ∉ Finset.Ioc a (a + (k : ℤ)) := by
    simp only [Finset.mem_Ioc]
    omega
  rw [Finset.sum_insert hnotMem, add_comm]

/-- Subtraction-free continuum-shift partition identity on half-open integer intervals:
decomposing `(M, M + N + s]` both at `M + N` and at `M + s` equates the unshifted sum plus the
upper boundary block `(M + N, M + N + s]` with the lower boundary block `(M, M + s]` plus the
`s`-shifted sum, unconditionally for all `N, s : ℕ`. -/
theorem sum_Ioc_add_sum_Ioc_shift {E : Type*} [AddCommMonoid E] (f : ℤ → E)
    (M : ℤ) (N s : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f n) +
        (∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + (s : ℤ)), f n) =
      (∑ n ∈ Finset.Ioc M (M + (s : ℤ)), f n) +
        (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + (s : ℤ))) := by
  have hMN : M ≤ M + (N : ℤ) := by omega
  have hMNs : M + (N : ℤ) ≤ M + (N : ℤ) + (s : ℤ) := by omega
  have hMs : M ≤ M + (s : ℤ) := by omega
  have hMsN : M + (s : ℤ) ≤ M + (s : ℤ) + (N : ℤ) := by omega
  have hleft := sum_Ioc_consecutive_int f hMN hMNs
  have hright := sum_Ioc_consecutive_int f hMs hMsN
  rw [hleft, sum_Ioc_add_right_int f M (M + (N : ℤ)) (s : ℤ)]
  have htop : M + (N : ℤ) + (s : ℤ) = M + (s : ℤ) + (N : ℤ) := by ring
  rw [htop]
  exact hright.symm

/-- **Exact Continuum-Shift Interval Difference Identity** (Burgess 1962, §2, and Iwaniec–Kowalski
§12.4): for every additive commutative group `E`, function `f : ℤ → E`, basepoint `M : ℤ`,
interval length `N : ℕ`, and nonnegative shift `s : ℕ` (including when `s > N`), subtracting the
`s`-translated sum over `(M, M + N]` from the original sum equals the boundary difference between
`(M, M + s]` and `(M + N, M + N + s]`. -/
theorem sum_Ioc_sub_sum_Ioc_add {E : Type*} [AddCommGroup E] (f : ℤ → E)
    (M : ℤ) (N s : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f n) -
        (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + (s : ℤ))) =
      (∑ n ∈ Finset.Ioc M (M + (s : ℤ)), f n) -
        (∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + (s : ℤ)), f n) := by
  rw [sub_eq_sub_iff_add_eq_add]
  exact sum_Ioc_add_sum_Ioc_shift f M N s

/-- Norm bound on the continuum-shift difference in any seminormed additive commutative group. -/
theorem norm_sum_Ioc_sub_sum_Ioc_add_le {E : Type*} [SeminormedAddCommGroup E] (f : ℤ → E)
    (M : ℤ) (N s : ℕ) :
    ‖(∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f n) -
        (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + (s : ℤ)))‖ ≤
      ‖∑ n ∈ Finset.Ioc M (M + (s : ℤ)), f n‖ +
        ‖∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + (s : ℤ)), f n‖ := by
  rw [sum_Ioc_sub_sum_Ioc_add f M N s]
  exact norm_sub_le _ _

/-- Pointwise single-shift triangle inequality: the norm of an interval sum over `(M, M + N]` is
at most the norm of its `s`-translate plus the norms of the two length-`s` endpoint sums. -/
theorem norm_sum_Ioc_le_norm_shift_add_boundary {E : Type*} [SeminormedAddCommGroup E]
    (f : ℤ → E) (M : ℤ) (N s : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f n‖ ≤
      ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + (s : ℤ))‖ +
        (‖∑ n ∈ Finset.Ioc M (M + (s : ℤ)), f n‖ +
          ‖∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + (s : ℤ)), f n‖) := by
  set S₀ : E := ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f n
  set S₁ : E := ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + (s : ℤ))
  have hsplit : S₀ = S₁ + (S₀ - S₁) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_Ioc_sub_sum_Ioc_add_le f M N s))

/-! ### 2. Incomplete interval character sums and shifted short sums -/

/-- The incomplete multiplicative character sum `∑_{n ∈ (M, M + N]} χ(n mod q)` of a complex
multiplicative character `χ : MulChar (ZMod q) ℂ` over the half-open integer interval
`(M, M + N]`. -/
noncomputable def intervalCharSum {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod q)

/-- Definitional unfolding of `intervalCharSum`. -/
theorem intervalCharSum_def {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N : ℕ) :
    intervalCharSum χ M N = ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod q) :=
  rfl

@[simp]
theorem intervalCharSum_zero {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) :
    intervalCharSum χ M 0 = 0 := by
  simp [intervalCharSum]

/-- Extending an incomplete character sum by one step adds `χ(M + N + 1)`. -/
theorem intervalCharSum_succ {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N : ℕ) :
    intervalCharSum χ M (N + 1) =
      intervalCharSum χ M N + χ (((M + (N : ℤ) + 1 : ℤ) : ZMod q)) :=
  sum_Ioc_add_natCast_succ (fun n : ℤ ↦ χ (n : ZMod q)) M N

@[simp]
theorem intervalCharSum_one {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) :
    intervalCharSum χ M 1 = χ (((M + 1 : ℤ) : ZMod q)) := by
  simpa using intervalCharSum_succ χ M 0

/-- Interval additivity of `intervalCharSum` under concatenating `(M, M + N₁]` and
`(M + N₁, M + N₁ + N₂]`. -/
theorem intervalCharSum_add {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N₁ N₂ : ℕ) :
    intervalCharSum χ M (N₁ + N₂) =
      intervalCharSum χ M N₁ + intervalCharSum χ (M + (N₁ : ℤ)) N₂ := by
  rw [intervalCharSum_def, intervalCharSum_def, intervalCharSum_def]
  have h1 : M ≤ M + (N₁ : ℤ) := by omega
  have h2 : M + (N₁ : ℤ) ≤ M + (N₁ : ℤ) + (N₂ : ℤ) := by omega
  rw [sum_Ioc_consecutive_int (fun n : ℤ ↦ χ (n : ZMod q)) h1 h2]
  have hcast : M + ((N₁ + N₂ : ℕ) : ℤ) = M + (N₁ : ℤ) + (N₂ : ℤ) := by omega
  rw [hcast]

/-- Periodicity of `intervalCharSum` under translating the basepoint `M` by the modulus `q`. -/
theorem intervalCharSum_add_period {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N : ℕ) :
    intervalCharSum χ (M + (q : ℤ)) N = intervalCharSum χ M N := by
  rw [intervalCharSum_def, intervalCharSum_def]
  have htop : M + (q : ℤ) + (N : ℤ) = (M + (N : ℤ)) + (q : ℤ) := by ring
  rw [htop, ← sum_Ioc_add_right_int (fun n : ℤ ↦ χ (n : ZMod q)) M (M + (N : ℤ)) (q : ℤ)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  simp

/-- Specialization of `sum_Ioc_sub_sum_Ioc_add` to `intervalCharSum`. -/
theorem intervalCharSum_sub_shift_eq {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N s : ℕ) :
    intervalCharSum χ M N -
        (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (((n + (s : ℤ) : ℤ) : ZMod q))) =
      intervalCharSum χ M s - intervalCharSum χ (M + (N : ℤ)) s :=
  sum_Ioc_sub_sum_Ioc_add (fun n : ℤ ↦ χ (n : ZMod q)) M N s

/-- The residue-shifted short character sum `∑_{b ∈ [1, B]} χ(x + b)` attached to a complex
multiplicative character `χ : MulChar (ZMod q) ℂ`, short length `B : ℕ`, and residue shift
`x : ZMod q` (Iwaniec–Kowalski §12.4, eq. (12.49)). -/
noncomputable def shiftedShortSum {q : ℕ} (χ : MulChar (ZMod q) ℂ) (B : ℕ) (x : ZMod q) : ℂ :=
  ∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))

/-- Definitional unfolding of `shiftedShortSum`. -/
theorem shiftedShortSum_def {q : ℕ} (χ : MulChar (ZMod q) ℂ) (B : ℕ) (x : ZMod q) :
    shiftedShortSum χ B x = ∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q)) :=
  rfl

@[simp]
theorem shiftedShortSum_zero {q : ℕ} (χ : MulChar (ZMod q) ℂ) (x : ZMod q) :
    shiftedShortSum χ 0 x = 0 := by
  simp [shiftedShortSum]

/-- Extending `shiftedShortSum` from length `B` to `B + 1` peels off `χ(x + (B + 1))`. -/
theorem shiftedShortSum_succ {q : ℕ} (χ : MulChar (ZMod q) ℂ) (B : ℕ) (x : ZMod q) :
    shiftedShortSum χ (B + 1) x = shiftedShortSum χ B x + χ (x + ((B + 1 : ℕ) : ZMod q)) := by
  rw [shiftedShortSum_def, shiftedShortSum_def]
  have hIcc : Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) := by
    ext b
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : B + 1 ∉ Finset.Icc 1 B := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotMem, add_comm]

@[simp]
theorem shiftedShortSum_one {q : ℕ} (χ : MulChar (ZMod q) ℂ) (x : ZMod q) :
    shiftedShortSum χ 1 x = χ (x + 1) := by
  simpa using shiftedShortSum_succ χ 0 x

/-- Evaluating `shiftedShortSum` at an integer residue `x = (M : ZMod q)` recovers the incomplete
character sum `intervalCharSum χ M B` over `(M, M + B]`. -/
theorem shiftedShortSum_intCast_eq_intervalCharSum {q : ℕ} (χ : MulChar (ZMod q) ℂ)
    (M : ℤ) (B : ℕ) :
    shiftedShortSum χ B (M : ZMod q) = intervalCharSum χ M B := by
  rw [shiftedShortSum_def, intervalCharSum_def]
  refine Finset.sum_bij (fun (b : ℕ) _ ↦ M + (b : ℤ)) ?_ (fun _ _ _ _ hEq ↦ by omega) ?_ ?_
  · intro b hb
    rw [Finset.mem_Icc] at hb
    rw [Finset.mem_Ioc]
    omega
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    refine ⟨(n - M).toNat, ?_, by omega⟩
    rw [Finset.mem_Icc]
    omega
  · intro b _
    congr 1
    push_cast
    ring

/-- At shift `x = 0`, `shiftedShortSum χ B 0` coincides with `intervalCharSum χ 0 B`. -/
theorem shiftedShortSum_zero_shift_eq_intervalCharSum {q : ℕ} (χ : MulChar (ZMod q) ℂ)
    (B : ℕ) :
    shiftedShortSum χ B 0 = intervalCharSum χ 0 B := by
  simpa using shiftedShortSum_intCast_eq_intervalCharSum χ 0 B

/-- Complete-residue cancellation of `shiftedShortSum`: for every positive modulus `q` and every
nontrivial multiplicative character `χ ≠ 1` on `ZMod q`, summing `shiftedShortSum χ B x` over all
shifts `x : ZMod q` vanishes identically. -/
theorem sum_shiftedShortSum_eq_zero_of_ne_one {q : ℕ} [NeZero q]
    {χ : MulChar (ZMod q) ℂ} (hχ : χ ≠ 1) (B : ℕ) :
    ∑ x : ZMod q, shiftedShortSum χ B x = 0 := by
  simp only [shiftedShortSum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hbij : (∑ x : ZMod q, χ (x + (b : ZMod q))) = ∑ y : ZMod q, χ y :=
    Fintype.sum_equiv (Equiv.addRight (b : ZMod q)) _ _ fun _ ↦ rfl
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- Every complex multiplicative character on a commutative ring with finitely many units takes
values of exact complex modulus `1` on every unit `x`. -/
theorem norm_mulChar_apply_eq_one_of_isUnit {R : Type*} [CommRing R] [Finite Rˣ]
    (χ : MulChar R ℂ) {x : R} (hx : IsUnit x) :
    ‖χ x‖ = 1 := by
  cases nonempty_fintype Rˣ
  have hmem := χ.apply_mem_rootsOfUnity hx.unit
  have hnorm := Complex.norm_eq_one_of_mem_rootsOfUnity hmem
  rwa [MulChar.coe_equivToUnitHom, IsUnit.unit_spec] at hnorm

/-- Every complex multiplicative character on a commutative ring with finitely many units is
pointwise bounded in norm by `1` on the entire ring (taking norm `1` on units and `0` on
non-units). -/
theorem norm_mulChar_apply_le_one {R : Type*} [CommRing R] [Finite Rˣ]
    (χ : MulChar R ℂ) (x : R) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · exact (norm_mulChar_apply_eq_one_of_isUnit χ hx).le
  · rw [χ.map_nonunit hx, norm_zero]
    exact zero_le_one

private lemma finite_units_zmod (q : ℕ) : Finite (ZMod q)ˣ := by
  rcases eq_or_ne q 0 with rfl | hq
  · change Finite ℤˣ
    infer_instance
  · have _ : NeZero q := ⟨hq⟩
    infer_instance

/-- Trivial triangle-inequality upper bound `‖intervalCharSum χ M N‖ ≤ N` for any complex
multiplicative character modulo `q`. -/
theorem norm_intervalCharSum_le {q : ℕ} (χ : MulChar (ZMod q) ℂ) (M : ℤ) (N : ℕ) :
    ‖intervalCharSum χ M N‖ ≤ (N : ℝ) := by
  have _ : Finite (ZMod q)ˣ := finite_units_zmod q
  rw [intervalCharSum_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun (n : ℤ) _ ↦
    norm_mulChar_apply_le_one χ (n : ZMod q)).trans (le_of_eq ?_))
  rw [Finset.sum_const, Int.card_Ioc]
  have hsub : M + (N : ℤ) - M = (N : ℤ) := by ring
  rw [hsub, Int.toNat_natCast, nsmul_one]

/-- Trivial triangle-inequality upper bound `‖shiftedShortSum χ B x‖ ≤ B` for any complex
multiplicative character modulo `q` and residue shift `x : ZMod q`. -/
theorem norm_shiftedShortSum_le {q : ℕ} (χ : MulChar (ZMod q) ℂ) (B : ℕ) (x : ZMod q) :
    ‖shiftedShortSum χ B x‖ ≤ (B : ℝ) := by
  have _ : Finite (ZMod q)ˣ := finite_units_zmod q
  rw [shiftedShortSum_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun (b : ℕ) _ ↦
    norm_mulChar_apply_le_one χ (x + (b : ZMod q))).trans (le_of_eq ?_))
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]

/-! #### Concrete character-sum witnesses modulo `3` and `5` -/

private lemma isUnit_one_zmod_three : IsUnit (1 : ZMod 3) := isUnit_one

private lemma isUnit_two_zmod_three : IsUnit (2 : ZMod 3) :=
  IsUnit.of_mul_eq_one (2 : ZMod 3) (by decide : (2 : ZMod 3) * (2 : ZMod 3) = 1)

private lemma sum_zmod_three {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ x : ZMod 3, g x = g 0 + g 1 + g 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, h01, h02, h12, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  exact (add_assoc (g 0) (g 1) (g 2)).symm

/-- Explicit unconditional witness for `intervalCharSum` and `shiftedShortSum` at the principal
character `1 : MulChar (ZMod 3) ℂ`: over `(0, 3]` the two coprime residues contribute `2`, while
shifting by `x = 1` on `[1, 2]` hits `0 mod 3` once and evaluates to `1`. -/
theorem intervalCharSum_one_mod_three_witness :
    intervalCharSum (1 : MulChar (ZMod 3) ℂ) 0 3 = 2 ∧
      shiftedShortSum (1 : MulChar (ZMod 3) ℂ) 2 0 = 2 ∧
      shiftedShortSum (1 : MulChar (ZMod 3) ℂ) 2 1 = 1 := by
  have h0 : (1 : MulChar (ZMod 3) ℂ) 0 = 0 := MulChar.map_zero _
  have h1 : (1 : MulChar (ZMod 3) ℂ) 1 = 1 := MulChar.one_apply isUnit_one_zmod_three
  have h2 : (1 : MulChar (ZMod 3) ℂ) 2 = 1 := MulChar.one_apply isUnit_two_zmod_three
  have hc1 : (((0 + 1 : ℤ) : ZMod 3)) = 1 := by decide
  have hc2 : (((0 + (1 : ℕ) + 1 : ℤ) : ZMod 3)) = 2 := by decide
  have hc3 : (((0 + (2 : ℕ) + 1 : ℤ) : ZMod 3)) = 0 := by decide
  have hs01 : (0 : ZMod 3) + 1 = 1 := by decide
  have hs02 : (0 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 2 := by decide
  have hs11 : (1 : ZMod 3) + 1 = 2 := by decide
  have hs12 : (1 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalCharSum_succ, intervalCharSum_succ, intervalCharSum_one, hc1, hc2, hc3, h1, h2, h0]
    norm_num
  · rw [shiftedShortSum_succ, shiftedShortSum_one, hs01, hs02, h1, h2]
    norm_num
  · rw [shiftedShortSum_succ, shiftedShortSum_one, hs11, hs12, h2, h0]
    norm_num

/-- Explicit unconditional witness for `intervalCharSum` and `shiftedShortSum` modulo `5`: the
principal character on `ZMod 5` has period sum `4 = φ(5)` and short sum `4` over `[1, 4]`. -/
theorem intervalCharSum_one_mod_five_witness :
    intervalCharSum (1 : MulChar (ZMod 5) ℂ) 0 5 = 4 ∧
      shiftedShortSum (1 : MulChar (ZMod 5) ℂ) 4 0 = 4 := by
  have hu1 : IsUnit ((0 : ZMod 5) + 1) :=
    IsUnit.of_mul_eq_one 1 (by decide : ((0 : ZMod 5) + 1) * 1 = 1)
  have hu2 : IsUnit ((0 : ZMod 5) + ((2 : ℕ) : ZMod 5)) :=
    IsUnit.of_mul_eq_one 3 (by decide : ((0 : ZMod 5) + ((2 : ℕ) : ZMod 5)) * 3 = 1)
  have hu3 : IsUnit ((0 : ZMod 5) + ((3 : ℕ) : ZMod 5)) :=
    IsUnit.of_mul_eq_one 2 (by decide : ((0 : ZMod 5) + ((3 : ℕ) : ZMod 5)) * 2 = 1)
  have hu4 : IsUnit ((0 : ZMod 5) + ((4 : ℕ) : ZMod 5)) :=
    IsUnit.of_mul_eq_one 4 (by decide : ((0 : ZMod 5) + ((4 : ℕ) : ZMod 5)) * 4 = 1)
  have hz : (0 : ZMod 5) + ((5 : ℕ) : ZMod 5) = 0 := by decide
  have _ : Fact (1 < 5) := ⟨by decide⟩
  have h0 : (1 : MulChar (ZMod 5) ℂ) 0 = 0 := MulChar.map_zero _
  have hshort : shiftedShortSum (1 : MulChar (ZMod 5) ℂ) 4 0 = 4 := by
    rw [shiftedShortSum_succ, shiftedShortSum_succ, shiftedShortSum_succ, shiftedShortSum_one]
    rw [MulChar.one_apply hu1, MulChar.one_apply hu2, MulChar.one_apply hu3, MulChar.one_apply hu4]
    norm_num
  refine ⟨?_, hshort⟩
  rw [← shiftedShortSum_zero_shift_eq_intervalCharSum, shiftedShortSum_succ, hshort, hz, h0]
  ring

/-- Concrete nontrivial quadratic character witness modulo `3`: there exists a nontrivial
quadratic character `χ : MulChar (ZMod 3) ℂ` (`χ ≠ 1`, `χ ^ 2 = 1`) satisfying
`intervalCharSum χ 0 1 = 1`, `intervalCharSum χ 0 2 = 0`, and second moment
`∑ x : ZMod 3, ‖shiftedShortSum χ 2 x‖ ^ 2 = 2`. -/
theorem exists_nontrivial_mulChar_mod_three_witness :
    ∃ χ : MulChar (ZMod 3) ℂ,
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ intervalCharSum χ 0 1 = 1 ∧ intervalCharSum χ 0 2 = 0 ∧
        ∑ x : ZMod 3, ‖shiftedShortSum χ 2 x‖ ^ 2 = 2 := by
  have hc1 : (((0 + 1 : ℤ) : ZMod 3)) = 1 := by decide
  have hc2 : (((0 + (1 : ℕ) + 1 : ℤ) : ZMod 3)) = 2 := by decide
  have hs01 : (0 : ZMod 3) + 1 = 1 := by decide
  have hs02 : (0 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 2 := by decide
  have hs11 : (1 : ZMod 3) + 1 = 2 := by decide
  have hs12 : (1 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 0 := by decide
  have hs21 : (2 : ZMod 3) + 1 = 0 := by decide
  have hs22 : (2 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 1 := by decide
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (-1 : ℂ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.eq_zero_or_pos l with rfl | _
    · exact dvd_zero 2
    · by_contra hndvd
      rw [(Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hndvd)).neg_one_pow] at hl
      norm_num at hl
  obtain ⟨χ, hord⟩ := MulChar.exists_mulChar_orderOf (ZMod 3) (by rw [ZMod.card 3]) hprim
  have hne : χ ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    omega
  have hχ0 : χ 0 = 0 := MulChar.map_zero χ
  have hχ1 : χ 1 = 1 := χ.map_one
  have hsum : ∑ x : ZMod 3, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hne
  rw [sum_zmod_three χ, hχ0, hχ1] at hsum
  have hχ2 : χ 2 = -1 := by linear_combination hsum
  refine ⟨χ, hne, hord ▸ pow_orderOf_eq_one χ, ?_, ?_, ?_⟩
  · rw [intervalCharSum_one, hc1, hχ1]
  · rw [intervalCharSum_succ, intervalCharSum_one, hc1, hc2, hχ1, hχ2]
    ring
  · rw [sum_zmod_three]
    have hs0 : shiftedShortSum χ 2 0 = 0 := by
      rw [shiftedShortSum_succ, shiftedShortSum_one, hs01, hs02, hχ1, hχ2]
      ring
    have hs1 : shiftedShortSum χ 2 1 = -1 := by
      rw [shiftedShortSum_succ, shiftedShortSum_one, hs11, hs12, hχ2, hχ0]
      ring
    have hs2 : shiftedShortSum χ 2 2 = 1 := by
      rw [shiftedShortSum_succ, shiftedShortSum_one, hs21, hs22, hχ0, hχ1]
      ring
    rw [hs0, hs1, hs2]
    norm_num

/-! ### 3. Multiplicative factor-out of `χ(a)` on `[1, A]` and bilinear shift amplification -/

/-- Every integer `a` satisfying `1 ≤ a < p` casts to a nonzero element of the prime field
`ZMod p`. -/
theorem natCast_zmod_ne_zero_of_pos_of_lt {p : ℕ} [Fact p.Prime] {a : ℕ}
    (ha1 : 1 ≤ a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha1 hap

/-- For every prime `p`, every complex multiplicative character `χ : MulChar (ZMod p) ℂ`
(including the trivial character `1`), and every `a` with `1 ≤ a < p`, `‖χ(a)‖ = 1` holds
unconditionally. -/
theorem norm_mulChar_natCast_eq_one {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    ‖χ (a : ZMod p)‖ = 1 := by
  have ha0 : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt ha1 hap
  exact norm_mulChar_apply_eq_one_of_isUnit χ (IsUnit.mk0 (a : ZMod p) ha0)

/-- **Multiplicative Factor-Out of `χ(a)`**: for `1 ≤ a < p` with `p` prime, `a` is invertible in
`ZMod p` and `χ(n + a b) = χ(a) χ(n a⁻¹ + b)`, so the dilated short sum factors into `χ(a)` times
`shiftedShortSum χ B (n * a⁻¹)`. -/
theorem sum_Icc_mulChar_dilated_eq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (n : ℤ) {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) (B : ℕ) :
    (∑ b ∈ Finset.Icc 1 B, χ (((n + ((a * b : ℕ) : ℤ) : ℤ) : ZMod p))) =
      χ (a : ZMod p) *
        ∑ b ∈ Finset.Icc 1 B, χ ((n : ZMod p) * ((a : ZMod p))⁻¹ + (b : ZMod p)) := by
  have ha0 : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt ha1 hap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← map_mul]
  congr 1
  push_cast
  rw [mul_add, mul_comm (a : ZMod p) ((n : ZMod p) * (a : ZMod p)⁻¹)]
  rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]

/-- Because `‖χ(a)‖ = 1` for `1 ≤ a < p`, the complex norm of the dilated short sum over
`b ∈ [1, B]` equals `‖shiftedShortSum χ B (n * a⁻¹)‖` with exact equality. -/
theorem norm_sum_Icc_mulChar_dilated_eq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (n : ℤ) {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) (B : ℕ) :
    ‖∑ b ∈ Finset.Icc 1 B, χ (((n + ((a * b : ℕ) : ℤ) : ℤ) : ZMod p))‖ =
      ‖shiftedShortSum χ B ((n : ZMod p) * ((a : ZMod p))⁻¹)‖ := by
  rw [sum_Icc_mulChar_dilated_eq χ n ha1 hap B, norm_mul]
  rw [norm_mulChar_natCast_eq_one χ ha1 hap, one_mul, shiftedShortSum_def]

/-- **Bilinear `[1, A] × [1, B]` Shift Amplification Inequality Modulo Prime `p`** (Burgess 1962,
§2, and Iwaniec–Kowalski §12.4, eqs. (12.47)–(12.48)): summing the continuum-shift identity at
`s = a * b` over `(a, b) ∈ [1, A] × [1, B]` with `A < p`, swapping the `b`-sum inside the `n`-sum,
and factoring out `χ(a)` of unit modulus bounds `A * B * ‖∑_{n ∈ (M, M + N]} χ(n)‖` by the
bilinear sum of shifted short character sums plus the endpoint shift norms. -/
theorem norm_sum_Ioc_mul_le_bilinear_shift {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (M : ℤ) (N : ℕ) {A B : ℕ} (hAp : A < p) :
    (A : ℝ) * (B : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), χ (n : ZMod p)‖ ≤
      (∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ‖∑ b ∈ Finset.Icc 1 B, χ ((n : ZMod p) * ((a : ZMod p))⁻¹ + (b : ZMod p))‖) +
      ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        (‖∑ n ∈ Finset.Ioc M (M + ((a * b : ℕ) : ℤ)), χ (n : ZMod p)‖ +
          ‖∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + ((a * b : ℕ) : ℤ)), χ (n : ZMod p)‖) := by
  set f : ℤ → ℂ := fun n ↦ χ (n : ZMod p)
  set S : ℂ := ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f n
  have hconst : (∑ _a ∈ Finset.Icc 1 A, ∑ _b ∈ Finset.Icc 1 B, S) = (A : ℂ) * (B : ℂ) * S := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  have hnorm_lhs : ‖(A : ℂ) * (B : ℂ) * S‖ = (A : ℝ) * (B : ℝ) * ‖S‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hdecomp :
      (A : ℂ) * (B : ℂ) * S =
        (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + ((a * b : ℕ) : ℤ))) +
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          ((∑ n ∈ Finset.Ioc M (M + ((a * b : ℕ) : ℤ)), f n) -
            (∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + ((a * b : ℕ) : ℤ)), f n)) := by
    rw [← hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hshift := sum_Ioc_sub_sum_Ioc_add f M N (a * b)
    have heq : S = (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + ((a * b : ℕ) : ℤ))) +
        (S - ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + ((a * b : ℕ) : ℤ))) := by abel
    rw [hshift] at heq
    exact heq
  have hmain :
      ‖∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + ((a * b : ℕ) : ℤ))‖ ≤
        ∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ‖∑ b ∈ Finset.Icc 1 B, χ ((n : ZMod p) * ((a : ZMod p))⁻¹ + (b : ZMod p))‖ := by
    calc
      ‖∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), f (n + ((a * b : ℕ) : ℤ))‖ ≤
          ∑ a ∈ Finset.Icc 1 A, ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ∑ b ∈ Finset.Icc 1 B, f (n + ((a * b : ℕ) : ℤ))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
        rw [Finset.sum_comm]
      _ ≤ ∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ‖∑ b ∈ Finset.Icc 1 B, f (n + ((a * b : ℕ) : ℤ))‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ‖∑ b ∈ Finset.Icc 1 B, χ ((n : ZMod p) * ((a : ZMod p))⁻¹ + (b : ZMod p))‖ := by
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mem_Icc] at ha
        have hdil := norm_sum_Icc_mulChar_dilated_eq χ n ha.1 (lt_of_le_of_lt ha.2 hAp) B
        rwa [shiftedShortSum_def] at hdil
  have herr :
      ‖∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          ((∑ n ∈ Finset.Ioc M (M + ((a * b : ℕ) : ℤ)), f n) -
            (∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + ((a * b : ℕ) : ℤ)), f n))‖ ≤
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          (‖∑ n ∈ Finset.Ioc M (M + ((a * b : ℕ) : ℤ)), f n‖ +
            ‖∑ n ∈ Finset.Ioc (M + (N : ℤ)) (M + (N : ℤ) + ((a * b : ℕ) : ℤ)), f n‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans ?_)
    exact Finset.sum_le_sum fun _ _ ↦ norm_sub_le _ _
  rw [← hnorm_lhs, hdecomp]
  exact (norm_add_le _ _).trans (add_le_add hmain herr)

/-- Companion formulation of `norm_sum_Ioc_mul_le_bilinear_shift` expressed directly via
`intervalCharSum` and `shiftedShortSum`. -/
theorem norm_intervalCharSum_mul_le_bilinear_shift {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (M : ℤ) (N : ℕ) {A B : ℕ} (hAp : A < p) :
    (A : ℝ) * (B : ℝ) * ‖intervalCharSum χ M N‖ ≤
      (∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ‖shiftedShortSum χ B ((n : ZMod p) * ((a : ZMod p))⁻¹)‖) +
      ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        (‖intervalCharSum χ M (a * b)‖ + ‖intervalCharSum χ (M + (N : ℤ)) (a * b)‖) := by
  simpa only [intervalCharSum_def, shiftedShortSum_def] using
    norm_sum_Ioc_mul_le_bilinear_shift χ M N hAp

private lemma bilinear_boundary_sum_le_two_mul_sq {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (M : ℤ) (N A B : ℕ) :
    (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        (‖intervalCharSum χ M (a * b)‖ + ‖intervalCharSum χ (M + (N : ℤ)) (a * b)‖)) ≤
      2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 := by
  calc
    (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        (‖intervalCharSum χ M (a * b)‖ + ‖intervalCharSum χ (M + (N : ℤ)) (a * b)‖)) ≤
        ∑ _a ∈ Finset.Icc 1 A, ∑ _b ∈ Finset.Icc 1 B, (2 * ((A : ℝ) * (B : ℝ))) := by
      refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
      rw [Finset.mem_Icc] at ha hb
      have habR : ((a * b : ℕ) : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
        exact_mod_cast Nat.mul_le_mul ha.2 hb.2
      have h1 := (norm_intervalCharSum_le χ M (a * b)).trans habR
      have h2 := (norm_intervalCharSum_le χ (M + (N : ℤ)) (a * b)).trans habR
      linarith
    _ = 2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring

/-- Quantitative boundary form of the bilinear shift inequality (Iwaniec–Kowalski §12.4,
eq. (12.48)): bounding each endpoint character sum trivially by `a * b ≤ A * B` yields total
boundary error at most `2 * A^2 * B^2`. -/
theorem norm_intervalCharSum_mul_le_shiftedShortSum_add_sq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (M : ℤ) (N : ℕ) {A B : ℕ} (hAp : A < p) :
    (A : ℝ) * (B : ℝ) * ‖intervalCharSum χ M N‖ ≤
      (∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ‖shiftedShortSum χ B ((n : ZMod p) * ((a : ZMod p))⁻¹)‖) +
      2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 :=
  (norm_intervalCharSum_mul_le_bilinear_shift χ M N hAp).trans
    (add_le_add le_rfl (bilinear_boundary_sum_le_two_mul_sq χ M N A B))

/-- **Sharpness Counterexample for `A < p` in Multiplicative Factor-Out**: at the prime `p = 3` and
dilation `a = p = 3`, `(a : ZMod 3) = 0` is non-invertible, and for `χ = 1`, `n = 1`, `B = 3` the
dilated sum `∑_{b=1}^3 χ(1 + 3 b)` has norm `3`, strictly exceeding
`‖shiftedShortSum χ 3 (1 * 3⁻¹)‖ = 2`. Thus `a < p` (`hAp : A < p`) cannot be relaxed to `a ≤ p`
in `norm_sum_Icc_mulChar_dilated_eq`. -/
theorem exists_factor_out_failure_at_prime :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : MulChar (ZMod p) ℂ) (n : ℤ) (B : ℕ),
      ‖shiftedShortSum χ B ((n : ZMod p) * ((p : ZMod p))⁻¹)‖ <
        ‖∑ b ∈ Finset.Icc 1 B, χ (((n + ((p * b : ℕ) : ℤ) : ℤ) : ZMod p))‖ := by
  have h3z : ((3 : ℕ) : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
  have h3lit : (3 : ZMod 3) = 0 := by decide
  have h1 : (1 : MulChar (ZMod 3) ℂ) 1 = 1 := MulChar.one_apply isUnit_one_zmod_three
  have hIcc3 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have hne12 : (1 : ℕ) ≠ 2 := by decide
  have hne13 : (1 : ℕ) ≠ 3 := by decide
  have hne23 : (2 : ℕ) ≠ 3 := by decide
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨3, hp, 1, 1, 3, ?_⟩
  have hshift_zero : ((1 : ℤ) : ZMod 3) * (((3 : ℕ) : ZMod 3))⁻¹ = 0 := by
    rw [h3z, inv_zero, mul_zero]
  rw [hshift_zero]
  have hshort : shiftedShortSum (1 : MulChar (ZMod 3) ℂ) 3 0 = 2 := by
    rw [shiftedShortSum_zero_shift_eq_intervalCharSum]
    exact intervalCharSum_one_mod_three_witness.1
  have hdil :
      (∑ b ∈ Finset.Icc 1 3,
          (1 : MulChar (ZMod 3) ℂ) (((1 + ((3 * b : ℕ) : ℤ) : ℤ) : ZMod 3))) = 3 := by
    have hterm : ∀ b : ℕ,
        (1 : MulChar (ZMod 3) ℂ) (((1 + ((3 * b : ℕ) : ℤ) : ℤ) : ZMod 3)) = 1 := fun b ↦ by
      have hcast : (((1 + ((3 * b : ℕ) : ℤ) : ℤ) : ZMod 3)) = 1 := by
        push_cast
        rw [h3lit, zero_mul, add_zero]
      rw [hcast, h1]
    rw [hIcc3]
    simp only [Finset.mem_insert, Finset.mem_singleton, hne12, hne13, hne23, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hterm]
    norm_num
  rw [hshort, hdil]
  norm_num

/-! ### 4. Three-factor `(1 - 1/r, 1/(2r), 1/(2r))` finite Hölder inequality and sharpness -/

/-- **General Three-Factor Weighted Finite Hölder Inequality**: for positive weights
`θ₁, θ₂, θ₃ > 0` satisfying `θ₁ + θ₂ + θ₃ = 1` and nonnegative functions `f, g, h` on a finite
set `s`, `∑ f g h ≤ (∑ f^{1/θ₁})^{θ₁} (∑ g^{1/θ₂})^{θ₂} (∑ h^{1/θ₃})^{θ₃}`. -/
theorem sum_mul_mul_le_three_holder {α : Type*} (s : Finset α)
    {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃)
    (hsum : θ₁ + θ₂ + θ₃ = 1) {f g h : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) (hh : ∀ x ∈ s, 0 ≤ h x) :
    ∑ x ∈ s, f x * g x * h x ≤
      (∑ x ∈ s, f x ^ (1 / θ₁)) ^ θ₁ *
        (∑ x ∈ s, g x ^ (1 / θ₂)) ^ θ₂ *
        (∑ x ∈ s, h x ^ (1 / θ₃)) ^ θ₃ := by
  set θ₂₃ : ℝ := θ₂ + θ₃
  have hθ₂₃ : 0 < θ₂₃ := add_pos hθ₂ hθ₃
  have hconj₁ : (1 / θ₁).HolderConjugate (1 / θ₂₃) :=
    Real.holderConjugate_one_div hθ₁ hθ₂₃ (by rw [← add_assoc, hsum])
  have hstep₁ : ∑ x ∈ s, f x * (g x * h x) ≤
      (∑ x ∈ s, f x ^ (1 / θ₁)) ^ θ₁ * (∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃)) ^ θ₂₃ := by
    have hraw := Real.inner_le_Lp_mul_Lq_of_nonneg s hconj₁ hf
      fun x hx ↦ mul_nonneg (hg x hx) (hh x hx)
    rwa [one_div_one_div, one_div_one_div] at hraw
  have hconj₂ : (θ₂₃ / θ₂).HolderConjugate (θ₂₃ / θ₃) := by
    have hadd : θ₂ / θ₂₃ + θ₃ / θ₂₃ = 1 := (add_div θ₂ θ₃ θ₂₃).symm.trans (div_self hθ₂₃.ne')
    simpa [one_div_div] using
      Real.holderConjugate_one_div (div_pos hθ₂ hθ₂₃) (div_pos hθ₃ hθ₂₃) hadd
  have hstep₂ : ∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃) ≤
      (∑ x ∈ s, g x ^ (1 / θ₂)) ^ (θ₂ / θ₂₃) * (∑ x ∈ s, h x ^ (1 / θ₃)) ^ (θ₃ / θ₂₃) := by
    calc
      ∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃) = ∑ x ∈ s, g x ^ (1 / θ₂₃) * h x ^ (1 / θ₂₃) :=
        Finset.sum_congr rfl fun x hx ↦ Real.mul_rpow (hg x hx) (hh x hx)
      _ ≤ (∑ x ∈ s, (g x ^ (1 / θ₂₃)) ^ (θ₂₃ / θ₂)) ^ (1 / (θ₂₃ / θ₂)) *
            (∑ x ∈ s, (h x ^ (1 / θ₂₃)) ^ (θ₂₃ / θ₃)) ^ (1 / (θ₂₃ / θ₃)) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg s hconj₂
          (fun x hx ↦ Real.rpow_nonneg (hg x hx) _) (fun x hx ↦ Real.rpow_nonneg (hh x hx) _)
      _ = (∑ x ∈ s, g x ^ (1 / θ₂)) ^ (θ₂ / θ₂₃) * (∑ x ∈ s, h x ^ (1 / θ₃)) ^ (θ₃ / θ₂₃) := by
        rw [one_div_div, one_div_div]
        have hgs : (∑ x ∈ s, (g x ^ (1 / θ₂₃)) ^ (θ₂₃ / θ₂)) = ∑ x ∈ s, g x ^ (1 / θ₂) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Real.rpow_mul (hg x hx)]
          congr 1
          field_simp [hθ₂₃.ne', hθ₂.ne']
        have hhs : (∑ x ∈ s, (h x ^ (1 / θ₂₃)) ^ (θ₂₃ / θ₃)) = ∑ x ∈ s, h x ^ (1 / θ₃) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Real.rpow_mul (hh x hx)]
          congr 1
          field_simp [hθ₂₃.ne', hθ₃.ne']
        rw [hgs, hhs]
  have hsum_gh_nn : 0 ≤ ∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃) :=
    Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (mul_nonneg (hg x hx) (hh x hx)) _
  have hsum_g_nn : 0 ≤ ∑ x ∈ s, g x ^ (1 / θ₂) :=
    Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hg x hx) _
  have hsum_h_nn : 0 ≤ ∑ x ∈ s, h x ^ (1 / θ₃) :=
    Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hh x hx) _
  have hstep₂_pow : (∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃)) ^ θ₂₃ ≤
      (∑ x ∈ s, g x ^ (1 / θ₂)) ^ θ₂ * (∑ x ∈ s, h x ^ (1 / θ₃)) ^ θ₃ := by
    calc
      (∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃)) ^ θ₂₃ ≤
          ((∑ x ∈ s, g x ^ (1 / θ₂)) ^ (θ₂ / θ₂₃) *
            (∑ x ∈ s, h x ^ (1 / θ₃)) ^ (θ₃ / θ₂₃)) ^ θ₂₃ :=
        Real.rpow_le_rpow hsum_gh_nn hstep₂ hθ₂₃.le
      _ = ((∑ x ∈ s, g x ^ (1 / θ₂)) ^ (θ₂ / θ₂₃)) ^ θ₂₃ *
            ((∑ x ∈ s, h x ^ (1 / θ₃)) ^ (θ₃ / θ₂₃)) ^ θ₂₃ :=
        Real.mul_rpow (Real.rpow_nonneg hsum_g_nn _) (Real.rpow_nonneg hsum_h_nn _)
      _ = (∑ x ∈ s, g x ^ (1 / θ₂)) ^ θ₂ * (∑ x ∈ s, h x ^ (1 / θ₃)) ^ θ₃ := by
        rw [← Real.rpow_mul hsum_g_nn, ← Real.rpow_mul hsum_h_nn]
        rw [div_mul_cancel₀ _ hθ₂₃.ne', div_mul_cancel₀ _ hθ₂₃.ne']
  have hsum_f_nn : 0 ≤ (∑ x ∈ s, f x ^ (1 / θ₁)) ^ θ₁ :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf x hx) _) _
  calc
    ∑ x ∈ s, f x * g x * h x = ∑ x ∈ s, f x * (g x * h x) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ ≤ (∑ x ∈ s, f x ^ (1 / θ₁)) ^ θ₁ * (∑ x ∈ s, (g x * h x) ^ (1 / θ₂₃)) ^ θ₂₃ := hstep₁
    _ ≤ (∑ x ∈ s, f x ^ (1 / θ₁)) ^ θ₁ *
          ((∑ x ∈ s, g x ^ (1 / θ₂)) ^ θ₂ * (∑ x ∈ s, h x ^ (1 / θ₃)) ^ θ₃) :=
      mul_le_mul_of_nonneg_left hstep₂_pow hsum_f_nn
    _ = (∑ x ∈ s, f x ^ (1 / θ₁)) ^ θ₁ * (∑ x ∈ s, g x ^ (1 / θ₂)) ^ θ₂ *
          (∑ x ∈ s, h x ^ (1 / θ₃)) ^ θ₃ := by ring

/-- **Three-Factor `(1 - 1/r, 1/(2r), 1/(2r))` Finite Hölder Inequality** (Burgess 1962, §2, and
Iwaniec–Kowalski §12.4, eq. (12.52)): for every integer `r ≥ 1` and nonnegative functions `ν, G`
on a finite set `s`, `∑ ν G` is bounded by `(∑ ν)^(1 - 1/r) (∑ ν^2)^(1/(2r)) (∑ G^(2r))^(1/(2r))`.
At `r = 1` the exponent `1 - 1/r` vanishes (`(∑ ν)^0 = 1`) and the inequality reduces to
Cauchy–Schwarz, while for `r ≥ 2` it splits `ν G = ν^(1 - 1/r) · ν^(1/r) · G` via
`sum_mul_mul_le_three_holder`. -/
theorem sum_mul_le_three_holder {α : Type*} (s : Finset α) {r : ℕ} (hr : 1 ≤ r)
    {ν G : α → ℝ} (hν : ∀ x ∈ s, 0 ≤ ν x) (hG : ∀ x ∈ s, 0 ≤ G x) :
    ∑ x ∈ s, ν x * G x ≤
      (∑ x ∈ s, ν x) ^ (1 - 1 / (r : ℝ)) *
        (∑ x ∈ s, ν x ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (∑ x ∈ s, G x ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, one_mul, mul_one]
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg s Real.HolderConjugate.two_two hν hG
    have hν2 : (∑ x ∈ s, ν x ^ (2 : ℝ)) = ∑ x ∈ s, ν x ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast (ν x) 2
    have hG2 : (∑ x ∈ s, G x ^ (2 : ℝ)) = ∑ x ∈ s, G x ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast (G x) 2
    rwa [hν2, hG2] at hcs
  · set R : ℝ := (r : ℝ)
    have hR2 : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr (by omega : 2 ≤ r)
    have hR_pos : 0 < R := by linarith
    have h2R_pos : 0 < 2 * R := by linarith
    set θ₁ : ℝ := 1 - 1 / R
    set θ₂ : ℝ := 1 / (2 * R)
    have hθ₁ : 0 < θ₁ := by
      dsimp [θ₁]
      have hdiv : 1 / R < 1 := (div_lt_one hR_pos).mpr (by linarith)
      linarith
    have hθ₂ : 0 < θ₂ := one_div_pos.mpr h2R_pos
    have hsum : θ₁ + θ₂ + θ₂ = 1 := by
      dsimp [θ₁, θ₂]
      field_simp [hR_pos.ne']
      ring
    have hsplit : ∀ x ∈ s, ν x * G x = (ν x ^ θ₁) * (ν x ^ (1 / R)) * G x := fun x hx ↦ by
      have hadd : θ₁ + 1 / R = 1 := by
        dsimp [θ₁]
        ring
      have hν_eq : ν x = ν x ^ θ₁ * ν x ^ (1 / R) := by
        have hrw := Real.rpow_add' (hν x hx) (by linarith : θ₁ + 1 / R ≠ 0)
        rwa [hadd, Real.rpow_one] at hrw
      conv_lhs => rw [hν_eq]
    have hmain := sum_mul_mul_le_three_holder s hθ₁ hθ₂ hθ₂ hsum
      (f := fun x ↦ ν x ^ θ₁) (g := fun x ↦ ν x ^ (1 / R)) (h := G)
      (fun x hx ↦ Real.rpow_nonneg (hν x hx) _) (fun x hx ↦ Real.rpow_nonneg (hν x hx) _) hG
    have hf_eq : (∑ x ∈ s, (ν x ^ θ₁) ^ (1 / θ₁)) = ∑ x ∈ s, ν x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Real.rpow_mul (hν x hx), mul_one_div_cancel hθ₁.ne', Real.rpow_one]
    have hg_eq : (∑ x ∈ s, (ν x ^ (1 / R)) ^ (1 / θ₂)) = ∑ x ∈ s, ν x ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Real.rpow_mul (hν x hx)]
      have hexp : (1 / R) * (1 / θ₂) = ((2 : ℕ) : ℝ) := by
        dsimp [θ₂]
        field_simp [hR_pos.ne']
      rw [hexp, Real.rpow_natCast]
    have hh_eq : (∑ x ∈ s, G x ^ (1 / θ₂)) = ∑ x ∈ s, G x ^ (2 * r) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hexp : 1 / θ₂ = ((2 * r : ℕ) : ℝ) := by
        dsimp [θ₂, R]
        rw [one_div_one_div, Nat.cast_mul, Nat.cast_ofNat]
      rw [hexp, Real.rpow_natCast]
    rw [Finset.sum_congr rfl hsplit]
    rwa [hf_eq, hg_eq, hh_eq] at hmain

/-- Radical-free `(2 * r)`-th power version of `sum_mul_le_three_holder`: raising both sides to the
natural power `2 * r` clears all fractional exponents, giving
`(∑ ν G)^(2 r) ≤ (∑ ν)^(2 r - 2) (∑ ν^2) (∑ G^(2 r))`. -/
theorem pow_two_mul_sum_mul_le_three_holder {α : Type*} (s : Finset α) {r : ℕ} (hr : 1 ≤ r)
    {ν G : α → ℝ} (hν : ∀ x ∈ s, 0 ≤ ν x) (hG : ∀ x ∈ s, 0 ≤ G x) :
    (∑ x ∈ s, ν x * G x) ^ (2 * r) ≤
      (∑ x ∈ s, ν x) ^ (2 * r - 2) * (∑ x ∈ s, ν x ^ 2) * (∑ x ∈ s, G x ^ (2 * r)) := by
  have hlhs_nn : 0 ≤ ∑ x ∈ s, ν x * G x :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hν x hx) (hG x hx)
  have hS₁ : 0 ≤ ∑ x ∈ s, ν x := Finset.sum_nonneg hν
  have hS₂ : 0 ≤ ∑ x ∈ s, ν x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (ν x)
  have hS₃ : 0 ≤ ∑ x ∈ s, G x ^ (2 * r) := Finset.sum_nonneg fun x hx ↦ pow_nonneg (hG x hx) _
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  have h2r_pos : 0 < 2 * (r : ℝ) := by positivity
  refine (pow_le_pow_left₀ hlhs_nn (sum_mul_le_three_holder s hr hν hG) (2 * r)).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((∑ x ∈ s, ν x) ^ (1 - 1 / (r : ℝ))) (2 * r)]
  rw [← Real.rpow_natCast ((∑ x ∈ s, ν x ^ 2) ^ (1 / (2 * (r : ℝ)))) (2 * r)]
  rw [← Real.rpow_natCast ((∑ x ∈ s, G x ^ (2 * r)) ^ (1 / (2 * (r : ℝ)))) (2 * r)]
  rw [← Real.rpow_mul hS₁, ← Real.rpow_mul hS₂, ← Real.rpow_mul hS₃]
  have he₁ : (1 - 1 / (r : ℝ)) * ((2 * r : ℕ) : ℝ) = ((2 * r - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hr_pos.ne']
  have he₂ : 1 / (2 * (r : ℝ)) * ((2 * r : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact one_div_mul_cancel h2r_pos.ne'
  rw [he₁, he₂, Real.rpow_natCast, Real.rpow_one, Real.rpow_one]

/-- **Equality in `sum_mul_le_three_holder` on Constant Profiles**: for every finite set `s`,
every `r ≥ 1`, and arbitrary nonnegative constants `c, d ≥ 0`, constant vectors `ν ≡ c` and
`G ≡ d` achieve exact equality in the three-factor Hölder inequality. -/
theorem sum_mul_eq_three_holder_of_const {α : Type*} (s : Finset α) {r : ℕ} (hr : 1 ≤ r)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∑ _x ∈ s, c * d) =
      (∑ _x ∈ s, c) ^ (1 - 1 / (r : ℝ)) *
        (∑ _x ∈ s, c ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (∑ _x ∈ s, d ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  have h2r_pos : 0 < 2 * (r : ℝ) := by positivity
  have h2r_inv_ne : 1 / (2 * (r : ℝ)) ≠ 0 := (one_div_pos.mpr h2r_pos).ne'
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, Real.zero_rpow h2r_inv_ne, mul_zero]
  · have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    simp only [Finset.sum_const, nsmul_eq_mul]
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_mul, mul_zero, sq, zero_mul, mul_zero, Real.zero_rpow h2r_inv_ne, mul_zero, zero_mul]
    · rcases eq_or_lt_of_le hd with rfl | _
      · have h2r_ne : 2 * r ≠ 0 := by omega
        rw [mul_zero, mul_zero, zero_pow h2r_ne, mul_zero, Real.zero_rpow h2r_inv_ne, mul_zero]
      · rw [Real.mul_rpow hcard_pos.le hc, Real.mul_rpow hcard_pos.le (sq_nonneg c)]
        rw [Real.mul_rpow hcard_pos.le (pow_nonneg hd _)]
        have hc_pow : (c ^ 2) ^ (1 / (2 * (r : ℝ))) = c ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
          congr 1
          push_cast
          field_simp [hr_pos.ne']
        have hd_pow : (d ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) = d := by
          rw [← Real.rpow_natCast d (2 * r), ← Real.rpow_mul hd]
          have hexp : ((2 * r : ℕ) : ℝ) * (1 / (2 * (r : ℝ))) = 1 := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_one_div_cancel h2r_pos.ne'
          rw [hexp, Real.rpow_one]
        rw [hc_pow, hd_pow]
        have hrearr :
            (s.card : ℝ) ^ (1 - 1 / (r : ℝ)) * c ^ (1 - 1 / (r : ℝ)) *
                ((s.card : ℝ) ^ (1 / (2 * (r : ℝ))) * c ^ (1 / (r : ℝ))) *
                ((s.card : ℝ) ^ (1 / (2 * (r : ℝ))) * d) =
              ((s.card : ℝ) ^ (1 - 1 / (r : ℝ)) * (s.card : ℝ) ^ (1 / (2 * (r : ℝ))) *
                (s.card : ℝ) ^ (1 / (2 * (r : ℝ)))) *
                (c ^ (1 - 1 / (r : ℝ)) * c ^ (1 / (r : ℝ))) * d := by ring
        rw [hrearr, ← Real.rpow_add hcard_pos, ← Real.rpow_add hcard_pos, ← Real.rpow_add hc_pos]
        have hs_exp : 1 - 1 / (r : ℝ) + 1 / (2 * (r : ℝ)) + 1 / (2 * (r : ℝ)) = 1 := by
          field_simp [hr_pos.ne']
          ring
        have hc_exp : 1 - 1 / (r : ℝ) + 1 / (r : ℝ) = 1 := by ring
        rw [hs_exp, hc_exp, Real.rpow_one, Real.rpow_one, mul_assoc]

/-- **Equality on Subset-Indicator Profiles**: when `ν = c · 1_t` and `G = d · 1_t` are constant
multiples of the indicator of any subset `t ⊆ s` (`[DecidableEq α]`), equality holds in
`sum_mul_le_three_holder`, realizing the structured-support regime of Burgess dispersion. -/
theorem sum_mul_eq_three_holder_of_indicator {α : Type*} [DecidableEq α] {s t : Finset α}
    (hts : t ⊆ s) {r : ℕ} (hr : 1 ≤ r) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∑ x ∈ s, (if x ∈ t then c else 0) * (if x ∈ t then d else 0)) =
      (∑ x ∈ s, (if x ∈ t then c else 0)) ^ (1 - 1 / (r : ℝ)) *
        (∑ x ∈ s, (if x ∈ t then c else 0) ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (∑ x ∈ s, (if x ∈ t then d else 0) ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
  have h2r_ne : 2 * r ≠ 0 := by omega
  have hinter : s ∩ t = t := Finset.inter_eq_right.mpr hts
  have hsum_cd :
      (∑ x ∈ s, (if x ∈ t then c else 0) * (if x ∈ t then d else 0)) = ∑ _x ∈ t, c * d := by
    have hite : ∀ x, (if x ∈ t then c else 0) * (if x ∈ t then d else 0) =
        if x ∈ t then c * d else 0 := fun x ↦ by
      split_ifs
      · rfl
      · ring
    simp_rw [hite, Finset.sum_ite_mem, hinter]
  have hsum_c : (∑ x ∈ s, (if x ∈ t then c else 0)) = ∑ _x ∈ t, c := by
    rw [Finset.sum_ite_mem, hinter]
  have hsum_c2 : (∑ x ∈ s, (if x ∈ t then c else 0) ^ 2) = ∑ _x ∈ t, c ^ 2 := by
    have hite : ∀ x, (if x ∈ t then c else 0) ^ 2 = if x ∈ t then c ^ 2 else 0 := fun x ↦ by
      split_ifs
      · rfl
      · ring
    simp_rw [hite, Finset.sum_ite_mem, hinter]
  have hsum_d : (∑ x ∈ s, (if x ∈ t then d else 0) ^ (2 * r)) = ∑ _x ∈ t, d ^ (2 * r) := by
    have hite : ∀ x, (if x ∈ t then d else 0) ^ (2 * r) =
        if x ∈ t then d ^ (2 * r) else 0 := fun x ↦ by
      split_ifs
      · rfl
      · exact zero_pow h2r_ne
    simp_rw [hite, Finset.sum_ite_mem, hinter]
  rw [hsum_cd, hsum_c, hsum_c2, hsum_d]
  exact sum_mul_eq_three_holder_of_const t hr hc hd

private lemma fin_two_vec_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Fin 2) :
    0 ≤ (![a, b] i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact ha
  · exact hb

/-- Concrete non-constant numerical witness for `sum_mul_le_three_holder` at `r = 1` on `Fin 2`:
`ν = ![1, 2]` and `G = ![3, 4]` satisfy `∑ ν G = 11` and `(∑ ν G)^2 = 121 < 125 = 5 * 25`. -/
theorem three_holder_concrete_witness_r_one :
    ∃ ν G : Fin 2 → ℝ, (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ G i) ∧
      ∑ i : Fin 2, ν i * G i = 11 ∧
      (∑ i : Fin 2, ν i * G i) ^ 2 < (∑ i : Fin 2, ν i ^ 2) * (∑ i : Fin 2, G i ^ 2) ∧
      ∑ i : Fin 2, ν i * G i ≤
        (∑ i : Fin 2, ν i) ^ (1 - 1 / ((1 : ℕ) : ℝ)) *
          (∑ i : Fin 2, ν i ^ 2) ^ (1 / (2 * ((1 : ℕ) : ℝ))) *
          (∑ i : Fin 2, G i ^ (2 * 1)) ^ (1 / (2 * ((1 : ℕ) : ℝ))) := by
  refine ⟨![1, 2], ![3, 4], fun i ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i,
    fun i ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i, ?_, ?_,
    sum_mul_le_three_holder Finset.univ le_rfl
      (fun i _ ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i)
      (fun i _ ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i)⟩
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num

/-- Concrete numerical witness for `sum_mul_le_three_holder` at the quadratic Burgess exponent
`r = 2` on `Fin 2`: `ν = ![1, 3]` and `G = ![2, 1]` give `∑ ν G = 5` and `(∑ ν G)^4 < 2720`. -/
theorem three_holder_concrete_witness_r_two :
    ∃ ν G : Fin 2 → ℝ, (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ G i) ∧
      ∑ i : Fin 2, ν i * G i = 5 ∧
      (∑ i : Fin 2, ν i * G i) ^ 4 <
        (∑ i : Fin 2, ν i) ^ 2 * (∑ i : Fin 2, ν i ^ 2) * (∑ i : Fin 2, G i ^ 4) ∧
      ∑ i : Fin 2, ν i * G i ≤
        (∑ i : Fin 2, ν i) ^ (1 - 1 / ((2 : ℕ) : ℝ)) *
          (∑ i : Fin 2, ν i ^ 2) ^ (1 / (2 * ((2 : ℕ) : ℝ))) *
          (∑ i : Fin 2, G i ^ (2 * 2)) ^ (1 / (2 * ((2 : ℕ) : ℝ))) := by
  refine ⟨![1, 3], ![2, 1], fun i ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i,
    fun i ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i, ?_, ?_,
    sum_mul_le_three_holder Finset.univ (by decide : 1 ≤ 2)
      (fun i _ ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i)
      (fun i _ ↦ fin_two_vec_nonneg (by norm_num) (by norm_num) i)⟩
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num

private lemma fin_two_const_rhs_eq {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    (∑ _i : Fin 2, c) ^ θ *
        (∑ _i : Fin 2, c ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (∑ _i : Fin 2, (1 : ℝ) ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) =
      (2 * c) ^ (θ + 1 / (r : ℝ)) := by
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  have h2c_pos : 0 < 2 * c := by linarith
  simp only [Fin.sum_univ_two, one_pow]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have hcc : c + c = 2 * c := by ring
  have hc2 : c ^ 2 + c ^ 2 = 2 * c ^ 2 := by ring
  rw [hcc, hc2, h11, mul_assoc]
  rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * c ^ 2) (by norm_num : (0 : ℝ) ≤ 2)]
  have h4c : 2 * c ^ 2 * 2 = (2 * c) ^ (2 : ℕ) := by ring
  rw [h4c, ← Real.rpow_natCast (2 * c) 2, ← Real.rpow_mul h2c_pos.le]
  have hexp : ((2 : ℕ) : ℝ) * (1 / (2 * (r : ℝ))) = 1 / (r : ℝ) := by
    push_cast
    field_simp [hr_pos.ne']
  rw [hexp, ← Real.rpow_add h2c_pos]

/-- **Sharpness Counterexample When Exponent `1 - 1/r` Is Increased**: for any `r ≥ 1` and any
`θ > 1 - 1/r`, the constant vectors `ν = (1/4, 1/4)` and `G = (1, 1)` on `Fin 2` strictly violate
the three-factor inequality with first exponent `θ`. -/
theorem exists_fin_two_counterexample_of_gt_exponent {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (hθ : 1 - 1 / (r : ℝ) < θ) :
    ∃ ν G : Fin 2 → ℝ, (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ G i) ∧
      (∑ i : Fin 2, ν i) ^ θ * (∑ i : Fin 2, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ i : Fin 2, G i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) <
        ∑ i : Fin 2, ν i * G i := by
  refine ⟨fun _ ↦ (1 / 4 : ℝ), fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  rw [fin_two_const_rhs_eq hr (by norm_num : (0 : ℝ) < 1 / 4) θ]
  have hlhs : ∑ _i : Fin 2, (1 / 4 : ℝ) * 1 = 1 / 2 := by norm_num
  have hbase : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
  rw [hlhs, hbase]
  calc
    (1 / 2 : ℝ) ^ (θ + 1 / (r : ℝ)) < (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
    _ = 1 / 2 := Real.rpow_one _

/-- **Sharpness Counterexample When Exponent `1 - 1/r` Is Decreased**: for any `r ≥ 1` and any
`θ < 1 - 1/r`, the constant integer vectors `ν = (1, 1)` and `G = (1, 1)` on `Fin 2` strictly
violate the three-factor inequality with first exponent `θ`. -/
theorem exists_fin_two_counterexample_of_lt_exponent {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (hθ : θ < 1 - 1 / (r : ℝ)) :
    ∃ ν G : Fin 2 → ℝ, (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ G i) ∧
      (∑ i : Fin 2, ν i) ^ θ * (∑ i : Fin 2, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ i : Fin 2, G i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) <
        ∑ i : Fin 2, ν i * G i := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  rw [fin_two_const_rhs_eq hr one_pos θ]
  have hlhs : ∑ _i : Fin 2, (1 : ℝ) * 1 = 2 := by norm_num
  have hbase : (2 : ℝ) * 1 = 2 := by norm_num
  rw [hlhs, hbase]
  calc
    (2 : ℝ) ^ (θ + 1 / (r : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 2 := Real.rpow_one _

/-- **Exact Characterization of the Burgess `L¹` Dispersion Exponent `1 - 1/r`**: for every
`r ≥ 1`, the three-factor inequality `∑ ν G ≤ (∑ ν)^θ (∑ ν^2)^(1/(2r)) (∑ G^(2r))^(1/(2r))` holds
for all nonnegative vectors `ν, G : Fin 2 → ℝ` if and only if `θ = 1 - 1 / (r : ℝ)`. -/
theorem three_holder_first_exponent_eq_iff {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    (∀ ν G : Fin 2 → ℝ, (∀ i, 0 ≤ ν i) → (∀ i, 0 ≤ G i) →
        ∑ i : Fin 2, ν i * G i ≤
          (∑ i : Fin 2, ν i) ^ θ * (∑ i : Fin 2, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i : Fin 2, G i ^ (2 * r)) ^ (1 / (2 * (r : ℝ)))) ↔
      θ = 1 - 1 / (r : ℝ) := by
  refine ⟨fun hall ↦ ?_, fun hEq ν G hν hG ↦ ?_⟩
  · rcases lt_trichotomy θ (1 - 1 / (r : ℝ)) with hlt | hEq | hgt
    · obtain ⟨ν, G, hν, hG, hbad⟩ := exists_fin_two_counterexample_of_lt_exponent hr hlt
      exact absurd (hall ν G hν hG) (not_le_of_gt hbad)
    · exact hEq
    · obtain ⟨ν, G, hν, hG, hbad⟩ := exists_fin_two_counterexample_of_gt_exponent hr hgt
      exact absurd (hall ν G hν hG) (not_le_of_gt hbad)
  · rw [hEq]
    exact sum_mul_le_three_holder Finset.univ hr (fun i _ ↦ hν i) (fun i _ ↦ hG i)

/-! ### 5. Congruence-fiber multiplicity `ν(x)` and integrated Burgess dispersion step -/

/-- The Burgess congruence-fiber multiplicity `ν(x)` counting pairs
`(a, n) ∈ [1, A] × (M, M + N]` satisfying `n · a⁻¹ ≡ x (mod p)` in `ZMod p` (Iwaniec–Kowalski
§12.4, eq. (12.50)). -/
def shiftMultiplicity (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) : ℕ :=
  ((Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
    fun an : ℕ × ℤ ↦ (an.2 : ZMod p) * ((an.1 : ZMod p))⁻¹ = x).card

/-- Definitional unfolding of `shiftMultiplicity`. -/
theorem shiftMultiplicity_def (p : ℕ) (M : ℤ) (N A : ℕ) (x : ZMod p) :
    shiftMultiplicity p M N A x =
      ((Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ))).filter
        fun an : ℕ × ℤ ↦ (an.2 : ZMod p) * ((an.1 : ZMod p))⁻¹ = x).card :=
  rfl

@[simp]
theorem shiftMultiplicity_zero_length (p : ℕ) (M : ℤ) (A : ℕ) (x : ZMod p) :
    shiftMultiplicity p M 0 A x = 0 := by
  simp [shiftMultiplicity]

@[simp]
theorem shiftMultiplicity_zero_amp (p : ℕ) (M : ℤ) (N : ℕ) (x : ZMod p) :
    shiftMultiplicity p M N 0 x = 0 := by
  simp [shiftMultiplicity]

/-- Total mass identity `∑_{x ∈ ZMod p} ν(x) = A * N`: partitioning the Cartesian box
`[1, A] × (M, M + N]` by the residue map `(a, n) ↦ n · a⁻¹ (mod p)` sums to `A * N`. -/
theorem sum_shiftMultiplicity_eq {p : ℕ} [NeZero p] (M : ℤ) (N A : ℕ) :
    ∑ x : ZMod p, shiftMultiplicity p M N A x = A * N := by
  simp only [shiftMultiplicity_def]
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun an : ℕ × ℤ ↦ (an.2 : ZMod p) * ((an.1 : ZMod p))⁻¹)
    (fun _ _ ↦ Finset.mem_univ _)]
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Int.card_Ioc]
  have hsub : M + (N : ℤ) - M = (N : ℤ) := by ring
  rw [hsub, Int.toNat_natCast]

/-- Congruence-fiber grouping identity (Iwaniec–Kowalski §12.4, eq. (12.51)): summing
`‖shiftedShortSum χ B (n · a⁻¹)‖` over `a ∈ [1, A]` and `n ∈ (M, M + N]` equals
`∑_{x ∈ ZMod p} ν(x) ‖shiftedShortSum χ B x‖`. -/
theorem sum_norm_shiftedShortSum_eq_sum_shiftMultiplicity {p : ℕ} [NeZero p]
    (χ : MulChar (ZMod p) ℂ) (M : ℤ) (N A B : ℕ) :
    (∑ a ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ‖shiftedShortSum χ B ((n : ZMod p) * ((a : ZMod p))⁻¹)‖) =
      ∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) * ‖shiftedShortSum χ B x‖ := by
  rw [← Finset.sum_product']
  set S := Finset.Icc 1 A ×ˢ Finset.Ioc M (M + (N : ℤ))
  set π : ℕ × ℤ → ZMod p := fun an ↦ (an.2 : ZMod p) * ((an.1 : ZMod p))⁻¹
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr :
      (∑ an ∈ S.filter (fun an ↦ π an = x), ‖shiftedShortSum χ B (π an)‖) =
        ∑ _an ∈ S.filter (fun an ↦ π an = x), ‖shiftedShortSum χ B x‖ := by
    refine Finset.sum_congr rfl fun an han ↦ ?_
    rw [(Finset.mem_filter.mp han).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, shiftMultiplicity_def]

/-- Concrete witness for `shiftMultiplicity` modulo `3`: on `[1, 1] × (0, 2]`, the two pairs
`(1, 1)` and `(1, 2)` land in distinct fibers `1` and `2` modulo `3`, while fiber `0` is empty. -/
theorem shiftMultiplicity_mod_three_witness :
    shiftMultiplicity 3 0 2 1 1 = 1 ∧ shiftMultiplicity 3 0 2 1 2 = 1 ∧
      shiftMultiplicity 3 0 2 1 0 = 0 := by
  have hbox : Finset.Icc 1 1 ×ˢ Finset.Ioc (0 : ℤ) (0 + ((2 : ℕ) : ℤ)) = {(1, 1), (1, 2)} := by
    decide
  have hr1 : (((1 : ℤ) : ZMod 3) * (((1 : ℕ) : ZMod 3))⁻¹) = 1 := by simp
  have hr2 : (((2 : ℤ) : ZMod 3) * (((1 : ℕ) : ZMod 3))⁻¹) = 2 := by simp
  have hz12 : (1 : ZMod 3) ≠ 2 := by decide
  have hz10 : (1 : ZMod 3) ≠ 0 := by decide
  have hz20 : (2 : ZMod 3) ≠ 0 := by decide
  simp only [shiftMultiplicity_def, hbox, Finset.filter_insert, Finset.filter_singleton,
    hr1, hr2, hz12, hz12.symm, hz10, hz20, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete witness for `shiftMultiplicity` modulo `5`: on `[1, 2] × (0, 2]`, both diagonal pairs
`(1, 1)` and `(2, 2)` satisfy `n · a⁻¹ ≡ 1 (mod 5)` so `ν(1) = 2`, while total multiplicity across
`ZMod 5` equals `2 * 2 = 4`. -/
theorem shiftMultiplicity_mod_five_witness :
    shiftMultiplicity 5 0 2 2 1 = 2 ∧ ∑ x : ZMod 5, shiftMultiplicity 5 0 2 2 x = 4 := by
  refine ⟨?_, sum_shiftMultiplicity_eq 0 2 2⟩
  have hbox : Finset.Icc 1 2 ×ˢ Finset.Ioc (0 : ℤ) (0 + ((2 : ℕ) : ℤ)) =
      {(1, 1), (1, 2), (2, 1), (2, 2)} := by decide
  have h23 : ((2 : ℕ) : ZMod 5) * 3 = 1 := by decide
  have h2inv : (((2 : ℕ) : ZMod 5))⁻¹ = 3 := by
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_right h23
  have hr11 : (((1 : ℤ) : ZMod 5) * (((1 : ℕ) : ZMod 5))⁻¹) = 1 := by simp
  have hr12 : (((2 : ℤ) : ZMod 5) * (((1 : ℕ) : ZMod 5))⁻¹) = 2 := by simp
  have hr21 : (((1 : ℤ) : ZMod 5) * (((2 : ℕ) : ZMod 5))⁻¹) = 3 := by
    rw [h2inv, Int.cast_one, one_mul]
  have hr22 : (((2 : ℤ) : ZMod 5) * (((2 : ℕ) : ZMod 5))⁻¹) = 1 := by
    rw [h2inv]
    decide
  have hz21 : (2 : ZMod 5) ≠ 1 := by decide
  have hz31 : (3 : ZMod 5) ≠ 1 := by decide
  simp only [shiftMultiplicity_def, hbox, Finset.filter_insert, Finset.filter_singleton,
    hr11, hr12, hr21, hr22, hz21, hz31, ↓reduceIte]
  exact Finset.card_pair (by decide : ((1, 1) : ℕ × ℤ) ≠ (2, 2))

/-- **Integrated Burgess Bilinear-Hölder Dispersion Inequality** (Burgess 1962, §2, and
Iwaniec–Kowalski §12.4, eq. (12.53)): for every prime `p`, multiplicative character
`χ : MulChar (ZMod p) ℂ`, interval `(M, M + N]`, bilinear parameters `A < p` and `B`, and moment
parameter `r ≥ 1`, combining bilinear shift amplification, congruence-fiber grouping by `ν(x) =
shiftMultiplicity p M N A x`, `∑_x ν(x) = A N`, and the three-factor Hölder inequality bounds
`A B ‖intervalCharSum χ M N‖` in terms of the second moment of `ν` and the `2r`-th moment of
`shiftedShortSum χ B`. -/
theorem norm_intervalCharSum_mul_le_holder_dispersion {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (M : ℤ) (N : ℕ) {A B r : ℕ} (hAp : A < p) (hr : 1 ≤ r) :
    (A : ℝ) * (B : ℝ) * ‖intervalCharSum χ M N‖ ≤
      ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) +
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          (‖intervalCharSum χ M (a * b)‖ + ‖intervalCharSum χ (M + (N : ℤ)) (a * b)‖) := by
  refine (norm_intervalCharSum_mul_le_bilinear_shift χ M N hAp).trans ?_
  refine add_le_add ?_ le_rfl
  rw [sum_norm_shiftedShortSum_eq_sum_shiftMultiplicity χ M N A B]
  have hholder := sum_mul_le_three_holder (Finset.univ : Finset (ZMod p)) hr
    (ν := fun x ↦ (shiftMultiplicity p M N A x : ℝ))
    (G := fun x ↦ ‖shiftedShortSum χ B x‖)
    (fun x _ ↦ Nat.cast_nonneg _)
    (fun x _ ↦ norm_nonneg _)
  have hmass :
      (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ)) = ((A * N : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_shiftMultiplicity_eq M N A]
  rwa [hmass] at hholder

/-- Explicit error-term corollary of `norm_intervalCharSum_mul_le_holder_dispersion` with uniform
`2 A^2 B^2` boundary bound (Iwaniec–Kowalski §12.4, eqs. (12.48) and (12.53)). -/
theorem norm_intervalCharSum_mul_le_holder_dispersion_add_sq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (M : ℤ) (N : ℕ) {A B r : ℕ} (hAp : A < p) (hr : 1 ≤ r) :
    (A : ℝ) * (B : ℝ) * ‖intervalCharSum χ M N‖ ≤
      ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (∑ x : ZMod p, (shiftMultiplicity p M N A x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ x : ZMod p, ‖shiftedShortSum χ B x‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) +
        2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 :=
  (norm_intervalCharSum_mul_le_holder_dispersion χ M N hAp hr).trans
    (add_le_add le_rfl (bilinear_boundary_sum_le_two_mul_sq χ M N A B))

end BurgessPrimeBound
