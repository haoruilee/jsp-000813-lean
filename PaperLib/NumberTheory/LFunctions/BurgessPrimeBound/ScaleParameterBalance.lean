module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Burgess Scale Parameter Balance and Strong-Induction Closure

Real-analytic scale-selection balance, exponent algebra, strong-induction interval reduction,
logarithm-to-$p^\varepsilon$ absorption, and sub-quarter $p^{1/4 + \delta}$ power-saving threshold
for Burgess's character-sum bound (D. A. Burgess, *Proc. London Math. Soc.* (3) **12** (1962),
193–206, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications
**53**, 2004, Section 12.4, Theorem 12.6, pp. 326–330), verified under standard Lean axioms.

## Main declarations

* `BurgessPrimeBound.burgessExponent`, `BurgessPrimeBound.burgess_exponent_balance_identity`,
  `BurgessPrimeBound.burgess_lower_endpoint_exponent_identity`,
  `BurgessPrimeBound.burgess_bound_ge_trivial_below_threshold`,
  `BurgessPrimeBound.burgess_saving_at_quarter_plus_delta_iff`,
  `BurgessPrimeBound.burgess_sharpness_counterexample_r_two`.
* `BurgessPrimeBound.burgessScaleB`, `BurgessPrimeBound.burgessScaleA`,
  `BurgessPrimeBound.exists_prime_middle_window_admissible`, `BurgessPrimeBound.burgessMasterConst`,
  `BurgessPrimeBound.burgessMasterConst_pos`, `BurgessPrimeBound.burgess_strong_induction_closure`,
  `BurgessPrimeBound.burgessSqrtModel_satisfies_closure_bound`.
* `BurgessPrimeBound.one_add_log_le_const_mul_rpow`, `BurgessPrimeBound.exists_one_add_log_le_rpow`,
  `BurgessPrimeBound.burgessEpsConst`, `BurgessPrimeBound.burgess_eps_bound_of_log_bound`,
  `BurgessPrimeBound.burgessSubquarterRank`, `BurgessPrimeBound.exists_quarter_plus_delta_saving`,
  `BurgessPrimeBound.exists_subquarter_character_sum_saving`.
-/

@[expose] public section

open Finset Real

namespace BurgessPrimeBound

/-! ### Section 1: The Burgess exponent and endpoint balance identities -/

/-- The Burgess modulus exponent $(r + 1) / (4 r^2)$ attached to rank $r \in \mathbb{N}$ (matching
$1 / 2$ at $r = 1$ and decaying as $O(1 / r)$ as $r \to \infty$). -/
noncomputable def burgessExponent (r : ℕ) : ℝ :=
  ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)

/-- Definitional expansion of `burgessExponent`. -/
theorem burgessExponent_def (r : ℕ) : burgessExponent r = ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := rfl

@[simp] theorem burgessExponent_zero : burgessExponent 0 = 0 := by norm_num [burgessExponent]

@[simp] theorem burgessExponent_one : burgessExponent 1 = 1 / 2 := by norm_num [burgessExponent]

@[simp] theorem burgessExponent_two : burgessExponent 2 = 3 / 16 := by norm_num [burgessExponent]

@[simp] theorem burgessExponent_three : burgessExponent 3 = 1 / 9 := by norm_num [burgessExponent]

/-- `burgessExponent r` is non-negative for every natural number `r`. -/
theorem burgessExponent_nonneg (r : ℕ) : 0 ≤ burgessExponent r := by
  rw [burgessExponent_def]
  positivity

/-- For every rank `r ≥ 1`, `burgessExponent r` is strictly positive. -/
theorem burgessExponent_pos {r : ℕ} (hr : 1 ≤ r) : 0 < burgessExponent r := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  rw [burgessExponent_def]
  positivity

/-- For every natural number `r`, `burgessExponent r ≤ 1 / 2`. -/
theorem burgessExponent_le_half (r : ℕ) : burgessExponent r ≤ 1 / 2 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · norm_num
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    rw [burgessExponent_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- For `r ≥ 1`, `burgessExponent r ≤ 1 / (2 * r)` since `r + 1 ≤ 2 * r`. -/
theorem burgessExponent_le_inv_two_mul {r : ℕ} (hr : 1 ≤ r) :
    burgessExponent r ≤ 1 / (2 * (r : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  rw [burgessExponent_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `burgessExponent` is strictly decreasing on positive ranks `1 ≤ r₁ < r₂`. -/
theorem burgessExponent_strictAntiOn {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hlt : r₁ < r₂) :
    burgessExponent r₂ < burgessExponent r₁ := by
  have h1 : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
  have h12 : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hlt
  have h1_pos : (0 : ℝ) < (r₁ : ℝ) := by linarith
  have h2_pos : (0 : ℝ) < (r₂ : ℝ) := by linarith
  rw [burgessExponent_def, burgessExponent_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : 0 < (r₂ : ℝ) - (r₁ : ℝ) := sub_pos.mpr h12
  have hprod : 0 < (r₁ : ℝ) * (r₂ : ℝ) * ((r₂ : ℝ) - (r₁ : ℝ)) := by positivity
  nlinarith

/-- For every `ε > 0`, there exists an amplification rank `r ≥ 2` with `burgessExponent r < ε`. -/
theorem exists_burgessExponent_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r ≥ (2 : ℕ), burgessExponent r < ε := by
  refine ⟨max 2 (Nat.ceil (1 / (2 * ε)) + 1), le_max_left _ _, ?_⟩
  set r := max 2 (Nat.ceil (1 / (2 * ε)) + 1)
  have hr1 : 1 ≤ r := le_trans (by norm_num) (le_max_left 2 _)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 1) hr1
  have hceil : 1 / (2 * ε) < (r : ℝ) := by
    have hlt1 : 1 / (2 * ε) < (Nat.ceil (1 / (2 * ε)) : ℝ) + 1 := by
      linarith [Nat.le_ceil (1 / (2 * ε))]
    exact hlt1.trans_le (by exact_mod_cast le_max_right 2 (Nat.ceil (1 / (2 * ε)) + 1))
  have hinv : 1 / (2 * (r : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hceil
    linarith
  exact (burgessExponent_le_inv_two_mul hr1).trans_lt hinv

/-- Concrete rank-2 witness for `burgessExponent`: `burgessExponent 2 = 3 / 16 ∈ (0, 1 / 4)`. -/
theorem exists_burgessExponent_witness_two :
    ∃ r : ℕ, 2 ≤ r ∧ burgessExponent r = 3 / 16 ∧
      0 < burgessExponent r ∧ burgessExponent r < 1 / 4 :=
  ⟨2, le_rfl, burgessExponent_two, by norm_num, by norm_num⟩

/-- Concrete rank-3 witness for `burgessExponent`: `burgessExponent 3 = 1 / 9 < 3 / 16`. -/
theorem exists_burgessExponent_witness_three :
    ∃ r : ℕ, 3 ≤ r ∧ burgessExponent r = 1 / 9 ∧ burgessExponent r < burgessExponent 2 :=
  ⟨3, le_rfl, burgessExponent_three, by norm_num⟩

/-- Scaling relation `((r + 1) / (4 * r)) * (1 / r) = burgessExponent r` for all `r : ℕ`. -/
theorem burgess_lower_threshold_mul_inv (r : ℕ) :
    (((r : ℝ) + 1) / (4 * (r : ℝ))) * (1 / (r : ℝ)) = burgessExponent r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    rw [burgessExponent_def]
    field_simp

/-- Lower-endpoint exponent identity: $\frac{r + 1}{4 r}(1 - \frac{1}{r}) + \frac{r + 1}{4 r^2} =
\frac{r + 1}{4 r}$ for $r \ge 1$, matching the trivial bound $N^1$ at $N = p^{(r + 1)/(4 r)}$. -/
theorem burgess_lower_endpoint_exponent_identity {r : ℕ} (hr : 1 ≤ r) :
    (((r : ℝ) + 1) / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ)) + burgessExponent r =
      ((r : ℝ) + 1) / (4 * (r : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  rw [burgessExponent_def]
  field_simp
  ring

/-- Fundamental Burgess upper-endpoint exponent balance identity:
$(\frac{1}{2} + \frac{1}{4 r})(1 - \frac{1}{r}) + \frac{r + 1}{4 r^2} = \frac{1}{2}$ for $r \ge 1$,
matching the Pólya–Vinogradov exponent $\frac{1}{2}$ at $N = p^{1/2 + 1/(4 r)}$. -/
theorem burgess_exponent_balance_identity {r : ℕ} (hr : 1 ≤ r) :
    ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ)) + burgessExponent r = 1 / 2 := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  rw [burgessExponent_def]
  field_simp
  ring

/-- For `r ≥ 2`, `(r + 1) / (4 * r) < 1 / 2 + 1 / (4 * r)` (strictly positive window width). -/
theorem burgess_window_exponent_lt {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) + 1) / (4 * (r : ℝ)) < (1 / 2 : ℝ) + 1 / (4 * (r : ℝ)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have h_eq : ((r : ℝ) + 1) / (4 * (r : ℝ)) = (1 / 4 : ℝ) + 1 / (4 * (r : ℝ)) := by field_simp
  linarith

/-! ### Section 2: Sharpness of the lower threshold and rank necessity -/

/-- Sharpness of the lower Burgess threshold: for `r ≥ 1` and `(N : ℝ) ≤ p ^ ((r + 1) / (4 * r))`,
`N ≤ N ^ (1 - 1 / r) * p ^ burgessExponent r`, so rank `r` gives no nontrivial saving over `N` below
`p ^ ((r + 1) / (4 * r))`. -/
theorem burgess_bound_ge_trivial_below_threshold (p : ℕ) {r N : ℕ} (hr : 1 ≤ r)
    (hN : (N : ℝ) ≤ (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ)))) :
    (N : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Nat.cast_zero]
    positivity
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have h_pow : (N : ℝ) ^ (1 / (r : ℝ)) ≤ (p : ℝ) ^ burgessExponent r :=
      (Real.rpow_le_rpow hN_pos.le hN (by positivity)).trans_eq
        (by rw [← Real.rpow_mul (by positivity), burgess_lower_threshold_mul_inv])
    calc
      (N : ℝ) = (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ)) := by
        rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r :=
        mul_le_mul_of_nonneg_left h_pow (Real.rpow_nonneg hN_pos.le _)

/-- Strict sub-threshold sharpness: for `1 ≤ N` and `1 ≤ r`, if `N < p ^ ((r + 1) / (4 * r))`, then
the Burgess factor strictly exceeds the trivial bound `N`. -/
theorem burgess_bound_gt_trivial_strictly_below_threshold (p : ℕ) {r N : ℕ} (hr : 1 ≤ r)
    (hN_pos : 1 ≤ N) (hN : (N : ℝ) < (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ)))) :
    (N : ℝ) < (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r := by
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h_pow : (N : ℝ) ^ (1 / (r : ℝ)) < (p : ℝ) ^ burgessExponent r :=
    (Real.rpow_lt_rpow hN_real_pos.le hN (by positivity)).trans_eq
      (by rw [← Real.rpow_mul (by positivity), burgess_lower_threshold_mul_inv])
  calc
    (N : ℝ) = (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ)) := by
      rw [← Real.rpow_add hN_real_pos, sub_add_cancel, Real.rpow_one]
    _ < (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r :=
      mul_lt_mul_of_pos_left h_pow (Real.rpow_pos_of_pos hN_real_pos _)

/-- Necessary-and-sufficient condition for rank `r ≥ 1` to beat the trivial bound at scale
`x = p ^ (1 / 4 + δ)` (`p ≥ 2`): `x ^ (1 - 1 / r) * p ^ burgessExponent r < x ↔ 1 / (4 * r) < δ`. -/
theorem burgess_saving_at_quarter_plus_delta_iff {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (δ : ℝ) :
    ((p : ℝ) ^ ((1 / 4 : ℝ) + δ)) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r <
        (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ↔ 1 / (4 * (r : ℝ)) < δ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  rw [← Real.rpow_mul hp0.le, ← Real.rpow_add hp0, Real.rpow_lt_rpow_left_iff hp1]
  have h_alg :
      ((1 / 4 : ℝ) + δ) * (1 - 1 / (r : ℝ)) + burgessExponent r - ((1 / 4 : ℝ) + δ) =
        (1 / (r : ℝ)) * (1 / (4 * (r : ℝ)) - δ) := by
    rw [burgessExponent_def]
    field_simp
    ring
  have hinv_pos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  constructor
  · intro h
    by_contra hge
    push Not at hge
    linarith [sub_neg.mpr h, mul_nonneg hinv_pos.le (sub_nonneg.mpr hge)]
  · intro h
    linarith [h_alg, mul_neg_of_pos_of_neg hinv_pos (sub_neg.mpr h)]

/-- Concrete rank-2 sharpness counterexample at `p = 65536 = 2 ^ 16`: at `N = 16 = p ^ (1 / 4)`,
the rank-2 Burgess factor equals `32 > 16`, while at the threshold `N = 64 = p ^ (3 / 8)` it
equals `64 = N`. -/
theorem burgess_sharpness_counterexample_r_two :
    ((16 : ℕ) : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) * ((65536 : ℕ) : ℝ) ^ burgessExponent 2 = 32 ∧
      ((16 : ℕ) : ℝ) <
        ((16 : ℕ) : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) * ((65536 : ℕ) : ℝ) ^ burgessExponent 2 ∧
      ((64 : ℕ) : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) * ((65536 : ℕ) : ℝ) ^ burgessExponent 2 = 64 := by
  have h16 : ((16 : ℕ) : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have h64 : ((64 : ℕ) : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) = 8 := by
    rw [show ((64 : ℕ) : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have h65536 : ((65536 : ℕ) : ℝ) ^ burgessExponent 2 = 8 := by
    rw [burgessExponent_two, show ((65536 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h16, h64, h65536]
  norm_num

/-! ### Section 3: The Burgess amplification scales `burgessScaleB` and `burgessScaleA` -/

private lemma half_le_nat_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · have h1_real : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    linarith
  · linarith [Nat.sub_one_lt_floor x]

private lemma rpow_le_self_of_one_le_of_le_one {c e : ℝ} (hc : 1 ≤ c) (he : e ≤ 1) : c ^ e ≤ c :=
  (Real.rpow_le_rpow_of_exponent_le hc he).trans_eq (Real.rpow_one c)

/-- The Burgess multiplicative shift scale $B = \lfloor \frac{1}{2}\,p^{1/(2 r)} \rfloor$. -/
noncomputable def burgessScaleB (p r : ℕ) : ℕ :=
  Nat.floor ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ))))

/-- Definitional expansion of `burgessScaleB`. -/
theorem burgessScaleB_def (p r : ℕ) :
    burgessScaleB p r = Nat.floor ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) := rfl

@[simp] theorem burgessScaleB_zero_left (r : ℕ) : burgessScaleB 0 r = 0 := by
  rw [burgessScaleB_def]
  rcases eq_or_ne r 0 with rfl | hr0
  · norm_num
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hr_pos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
    rw [Nat.cast_zero, Real.zero_rpow hr_pos.ne']
    norm_num

@[simp] theorem burgessScaleB_one_left (r : ℕ) : burgessScaleB 1 r = 0 := by
  norm_num [burgessScaleB]

/-- At rank `r = 0`, `burgessScaleB p 0 = 0` for every `p : ℕ`. -/
theorem burgessScaleB_zero_right (p : ℕ) : burgessScaleB p 0 = 0 := by norm_num [burgessScaleB]

/-- Monotonicity of `burgessScaleB` in the modulus parameter `p`. -/
theorem burgessScaleB_mono_left {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (r : ℕ) :
    burgessScaleB p₁ r ≤ burgessScaleB p₂ r := by
  have hp_real : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hp_real (by positivity)) (by positivity))

/-- Upper sandwich bound `(burgessScaleB p r : ℝ) ≤ (1 / 2) * p ^ (1 / (2 * r))`. -/
theorem burgessScaleB_le (p r : ℕ) :
    (burgessScaleB p r : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ))) :=
  Nat.floor_le (by positivity)

/-- Whenever `1 ≤ r` and `4 ^ r ≤ p`, we have `1 ≤ burgessScaleB p r`. -/
theorem one_le_burgessScaleB {p r : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p) : 1 ≤ burgessScaleB p r := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hp_real : ((4 : ℝ) ^ r) ≤ (p : ℝ) := by exact_mod_cast hp
  have h4 : ((4 : ℝ) ^ r) ^ (1 / (2 * (r : ℝ))) = 2 := by
    rw [← Real.rpow_natCast 4 r, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * ((r : ℝ) * (1 / (2 * (r : ℝ)))) = 1 by field_simp, Real.rpow_one]
  have h2_le := h4.symm.trans_le (Real.rpow_le_rpow (by positivity) hp_real (by positivity))
  exact Nat.floor_pos.mpr (by linarith)

/-- Lower sandwich bound `(1 / 4) * p ^ (1 / (2 * r)) ≤ burgessScaleB p r` when `4 ^ r ≤ p`. -/
theorem quarter_rpow_le_burgessScaleB {p r : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p) :
    (1 / 4 : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ))) ≤ (burgessScaleB p r : ℝ) := by
  have hpos : 0 < burgessScaleB p r := one_le_burgessScaleB hr hp
  rw [burgessScaleB_def] at hpos ⊢
  linarith [half_le_nat_floor (Nat.floor_pos.mp hpos)]

/-- Moment dominance bound `(burgessScaleB p r : ℝ) ^ r ≤ √p` for `r ≥ 1`. -/
theorem burgessScaleB_pow_le_sqrt (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (burgessScaleB p r : ℝ) ^ r ≤ Real.sqrt (p : ℝ) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hB_le : (burgessScaleB p r : ℝ) ≤ (p : ℝ) ^ (1 / (2 * (r : ℝ))) := by
    linarith [burgessScaleB_le p r, show (0 : ℝ) ≤ (p : ℝ) ^ (1 / (2 * (r : ℝ))) by positivity]
  refine (pow_le_pow_left₀ (by positivity) hB_le r).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
  congr 1
  field_simp

/-- Exact evaluation `burgessScaleB ((2 * m) ^ (2 * r)) r = m` for `m : ℕ` and `r ≥ 1`. -/
theorem burgessScaleB_pow_two_mul (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    burgessScaleB ((2 * m) ^ (2 * r)) r = m := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  rw [burgessScaleB_def]
  have hcast : (((2 * m) ^ (2 * r) : ℕ) : ℝ) = (2 * (m : ℝ)) ^ (2 * (r : ℝ)) := by
    push_cast
    rw [← Real.rpow_natCast (2 * (m : ℝ)) (2 * r)]
    push_cast
    rfl
  rw [hcast, ← Real.rpow_mul (by positivity),
    show (2 * (r : ℝ)) * (1 / (2 * (r : ℝ))) = 1 by field_simp, Real.rpow_one,
    show (1 / 2 : ℝ) * (2 * (m : ℝ)) = (m : ℝ) by ring]
  exact Nat.floor_natCast m

/-- Concrete evaluation `burgessScaleB 16 2 = 1` at `16 = 4 ^ 2`. -/
theorem burgessScaleB_sixteen_two : burgessScaleB 16 2 = 1 := by
  simpa using burgessScaleB_pow_two_mul 1 (r := 2) (by norm_num)

/-- Concrete evaluation `burgessScaleB 256 2 = 2` at `256 = 4 ^ 4`. -/
theorem burgessScaleB_two_five_six_two : burgessScaleB 256 2 = 2 := by
  simpa using burgessScaleB_pow_two_mul 2 (r := 2) (by norm_num)

/-- The Burgess additive shift scale $A = \lfloor N / (16 B) \rfloor$. -/
noncomputable def burgessScaleA (p r N : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) / (16 * (burgessScaleB p r : ℝ)))

/-- Definitional expansion of `burgessScaleA`. -/
theorem burgessScaleA_def (p r N : ℕ) :
    burgessScaleA p r N = Nat.floor ((N : ℝ) / (16 * (burgessScaleB p r : ℝ))) := rfl

@[simp]
theorem burgessScaleA_zero_right (p r : ℕ) : burgessScaleA p r 0 = 0 := by norm_num [burgessScaleA]

/-- Monotonicity of `burgessScaleA` in the interval length `N`. -/
theorem burgessScaleA_mono_right (p r : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    burgessScaleA p r N₁ ≤ burgessScaleA p r N₂ := by
  have hN_real : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
  exact Nat.floor_mono (div_le_div_of_nonneg_right hN_real (by positivity))

/-- Upper sandwich bound `(burgessScaleA p r N : ℝ) ≤ N / (16 * burgessScaleB p r)`. -/
theorem burgessScaleA_le_div (p r N : ℕ) :
    (burgessScaleA p r N : ℝ) ≤ (N : ℝ) / (16 * (burgessScaleB p r : ℝ)) :=
  Nat.floor_le (by positivity)

/-- Above the lower Burgess threshold `16 * p ^ ((r + 1) / (4 * r)) < N` (with `1 ≤ r` and
`4 ^ r ≤ p`), we have `1 ≤ burgessScaleA p r N`. -/
theorem one_le_burgessScaleA {p r N : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p)
    (hN_lo : 16 * (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ))) < (N : ℝ)) :
    1 ≤ burgessScaleA p r N := by
  have hp4 : 4 ≤ p := le_trans (le_self_pow₀ (by norm_num) (by omega)) hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4) hp4
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hexp_le : 1 / (2 * (r : ℝ)) ≤ ((r : ℝ) + 1) / (4 * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hp_rpow := Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
  have hB_pos : (0 : ℝ) < (burgessScaleB p r : ℝ) := by exact_mod_cast one_le_burgessScaleB hr hp
  have h16B_lt : 16 * (burgessScaleB p r : ℝ) < (N : ℝ) := by linarith [burgessScaleB_le p r]
  rw [burgessScaleA_def]
  exact Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))

/-- Lower sandwich bound `N / (32 * B) ≤ burgessScaleA p r N` above the lower threshold. -/
theorem div_thirty_two_le_burgessScaleA {p r N : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p)
    (hN_lo : 16 * (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ))) < (N : ℝ)) :
    (N : ℝ) / (32 * (burgessScaleB p r : ℝ)) ≤ (burgessScaleA p r N : ℝ) := by
  have hpos : 0 < burgessScaleA p r N := one_le_burgessScaleA hr hp hN_lo
  rw [burgessScaleA_def] at hpos ⊢
  have hhalf := half_le_nat_floor (Nat.floor_pos.mp hpos)
  linarith [show ((N : ℝ) / (16 * (burgessScaleB p r : ℝ))) / 2 =
    (N : ℝ) / (32 * (burgessScaleB p r : ℝ)) by ring]

/-- Contraction bound `(burgessScaleA p r N : ℝ) * burgessScaleB p r ≤ N / 16` for `4 ^ r ≤ p`. -/
theorem burgessScaleA_mul_scaleB_le_div_sixteen {p r N : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p) :
    (burgessScaleA p r N : ℝ) * (burgessScaleB p r : ℝ) ≤ (N : ℝ) / 16 := by
  have hB_pos : (0 : ℝ) < (burgessScaleB p r : ℝ) := by exact_mod_cast one_le_burgessScaleB hr hp
  refine (mul_le_mul_of_nonneg_right (burgessScaleA_le_div p r N) hB_pos.le).trans_eq ?_
  field_simp

/-- Strict contraction `A * B < N` for `1 ≤ N`, `1 ≤ r`, and `4 ^ r ≤ p`. -/
theorem burgessScaleA_mul_scaleB_lt {p r N : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p) (hN : 1 ≤ N) :
    burgessScaleA p r N * burgessScaleB p r < N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hle := burgessScaleA_mul_scaleB_le_div_sixteen (N := N) hr hp
  have hlt : ((burgessScaleA p r N * burgessScaleB p r : ℕ) : ℝ) < (N : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hlt

/-- For `1 ≤ N`, `1 ≤ r`, and `4 ^ r ≤ p`, `burgessScaleA p r N ≤ N`. -/
theorem burgessScaleA_le_length {p r N : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p) (hN : 1 ≤ N) :
    burgessScaleA p r N ≤ N :=
  le_trans (Nat.le_mul_of_pos_right _ (one_le_burgessScaleB hr hp))
    (burgessScaleA_mul_scaleB_lt hr hp hN).le

/-- Below the upper Burgess threshold `N < (1 / 4) * p ^ (1 / 2 + 1 / (4 * r))`, the bilinear
non-degeneracy condition `2 * A * N < p` holds. -/
theorem two_mul_burgessScaleA_mul_lt_prime {p r N : ℕ} (hr : 1 ≤ r) (hp : 4 ^ r ≤ p)
    (hN_hi : (N : ℝ) < (1 / 4 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ)))) :
    2 * burgessScaleA p r N * N < p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 4)
      (le_trans (le_self_pow₀ (by norm_num) (by omega)) hp)
  have hB_lo := quarter_rpow_le_burgessScaleB hr hp
  have hp_rpow_pos : (0 : ℝ) < (p : ℝ) ^ (1 / (2 * (r : ℝ))) := Real.rpow_pos_of_pos hp_pos _
  have hA_hi := burgessScaleA_le_div p r N
  have h2AN_le : 2 * (burgessScaleA p r N : ℝ) * (N : ℝ) ≤
      (N : ℝ) ^ 2 / (2 * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
    calc
      2 * (burgessScaleA p r N : ℝ) * (N : ℝ)
          ≤ 2 * ((N : ℝ) / (16 * (burgessScaleB p r : ℝ))) * (N : ℝ) := by gcongr
      _ = (N : ℝ) ^ 2 / (8 * (burgessScaleB p r : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ 2 / (8 * ((1 / 4 : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ))))) := by gcongr
      _ = (N : ℝ) ^ 2 / (2 * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) := by ring
  have hN_sq_lt : (N : ℝ) ^ 2 < (1 / 16 : ℝ) * ((p : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
    have hsq := pow_lt_pow_left₀ hN_hi (by positivity : (0 : ℝ) ≤ (N : ℝ)) (by norm_num : 2 ≠ 0)
    have hrhs : ((1 / 4 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ)))) ^ 2 =
        (1 / 16 : ℝ) * ((p : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _) 2, ← Real.rpow_mul hp_pos.le]
      have hexp : ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ))) * ((2 : ℕ) : ℝ) =
          1 + 1 / (2 * (r : ℝ)) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hp_pos, Real.rpow_one]
      ring
    linarith
  have hdiv_lt : (N : ℝ) ^ 2 / (2 * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) < (p : ℝ) / 32 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show ((p : ℝ) / 32) * (2 * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) =
      (1 / 16 : ℝ) * ((p : ℝ) * (p : ℝ) ^ (1 / (2 * (r : ℝ)))) by ring]
  have hcast_lt : ((2 * burgessScaleA p r N * N : ℕ) : ℝ) < (p : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast_lt

/-- When `1 ≤ N` and `2 * A * N < p`, we also have `burgessScaleA p r N < p`. -/
theorem burgessScaleA_lt_prime {p r N : ℕ} (hN : 1 ≤ N) (h2AN : 2 * burgessScaleA p r N * N < p) :
    burgessScaleA p r N < p := by
  have hle : burgessScaleA p r N ≤ 2 * burgessScaleA p r N * N :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ hN)
  omega

/-- Concrete evaluation `burgessScaleA 16 2 32 = 2`. -/
theorem burgessScaleA_sixteen_two_thirty_two : burgessScaleA 16 2 32 = 2 := by
  rw [burgessScaleA_def, burgessScaleB_sixteen_two]
  norm_num

/-- Concrete dyadic witness in the rank-2 middle window at `p = 2 ^ 32` and `N = 2 ^ 17`. -/
theorem burgessScaleA_dyadic_middle_window_witness :
    burgessScaleB (2 ^ 32) 2 = 128 ∧ burgessScaleA (2 ^ 32) 2 (2 ^ 17) = 64 ∧
      burgessScaleA (2 ^ 32) 2 (2 ^ 17) * burgessScaleB (2 ^ 32) 2 < 2 ^ 17 ∧
      2 * burgessScaleA (2 ^ 32) 2 (2 ^ 17) * 2 ^ 17 < 2 ^ 32 := by
  have hB : burgessScaleB (2 ^ 32) 2 = 128 := by
    have h := burgessScaleB_pow_two_mul 128 (r := 2) (by norm_num)
    rw [show (2 * 128) ^ (2 * 2) = 2 ^ 32 by norm_num] at h
    exact h
  have hA : burgessScaleA (2 ^ 32) 2 (2 ^ 17) = 64 := by
    rw [burgessScaleA_def, hB]
    norm_num
  rw [hB, hA]
  norm_num

/-- Unconditional prime middle-window admissibility witness: there exist a prime `p` and `N` inside
the rank-2 window satisfying `4 ^ 2 ≤ p`, `1 ≤ A`, `1 ≤ B`, `A * B < N`, and `2 * A * N < p`. -/
theorem exists_prime_middle_window_admissible :
    ∃ p N : ℕ, p.Prime ∧ 4 ^ 2 ≤ p ∧ 1 ≤ burgessScaleA p 2 N ∧ 1 ≤ burgessScaleB p 2 ∧
      burgessScaleA p 2 N * burgessScaleB p 2 < N ∧ 2 * burgessScaleA p 2 N * N < p := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ 32)
  have hp4 : 4 ^ 2 ≤ p := le_trans (by norm_num) hp_ge
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4 ^ 2) hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_real : ((2 ^ 32 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have h_p_quarter : (256 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h256 : (256 : ℝ) = ((2 ^ 32 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show ((2 ^ 32 : ℕ) : ℝ) = (256 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by positivity)]
      norm_num
    exact h256.trans_le (Real.rpow_le_rpow (by positivity) hp_real (by positivity))
  have h_p_38 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hp1 (by positivity)
  have h_gap : 16 * (p : ℝ) ^ (3 / 8 : ℝ) + 2 < (1 / 4 : ℝ) * (p : ℝ) ^ (5 / 8 : ℝ) := by
    have h_split : (p : ℝ) ^ (5 / 8 : ℝ) = (p : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    rw [h_split]
    nlinarith
  set N : ℕ := Nat.floor (16 * (p : ℝ) ^ (3 / 8 : ℝ)) + 1
  have hN1 : 1 ≤ N := by omega
  have hN_lo : 16 * (p : ℝ) ^ (((2 : ℝ) + 1) / (4 * (2 : ℝ))) < (N : ℝ) := by
    rw [show ((2 : ℝ) + 1) / (4 * (2 : ℝ)) = 3 / 8 by norm_num]
    simpa [N] using Nat.lt_floor_add_one (16 * (p : ℝ) ^ (3 / 8 : ℝ))
  have hN_hi : (N : ℝ) < (1 / 4 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (2 : ℝ))) := by
    rw [show (1 / 2 : ℝ) + 1 / (4 * (2 : ℝ)) = 5 / 8 by norm_num]
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 16 * (p : ℝ) ^ (3 / 8 : ℝ))
    have hN_cast : (N : ℝ) = (Nat.floor (16 * (p : ℝ) ^ (3 / 8 : ℝ)) : ℝ) + 1 := by simp [N]
    linarith
  have hr1 : (1 : ℕ) ≤ 2 := by norm_num
  exact ⟨p, N, hp_prime, hp4, one_le_burgessScaleA (r := 2) hr1 hp4 (by simpa using hN_lo),
    one_le_burgessScaleB hr1 hp4, burgessScaleA_mul_scaleB_lt hr1 hp4 hN1,
    two_mul_burgessScaleA_mul_lt_prime (r := 2) hr1 hp4 (by simpa using hN_hi)⟩

/-! ### Section 4: Master constant and regime estimates -/

/-- The explicit Burgess strong-induction master constant
$\max(4^r, 2048\,\max(K_{\mathrm{mom}}, 1))$, dominating $4^r$, $16$, $8$, and twice the
middle-window main-term constant $1024\,K_{\mathrm{mom}}$. -/
noncomputable def burgessMasterConst (r : ℕ) (K_mom : ℝ) : ℝ :=
  max ((4 : ℝ) ^ r) (2048 * max K_mom 1)

/-- Definitional expansion of `burgessMasterConst`. -/
theorem burgessMasterConst_def (r : ℕ) (K_mom : ℝ) :
    burgessMasterConst r K_mom = max ((4 : ℝ) ^ r) (2048 * max K_mom 1) := rfl

@[simp] theorem burgessMasterConst_zero_one : burgessMasterConst 0 1 = 2048 := by
  norm_num [burgessMasterConst]

@[simp] theorem burgessMasterConst_one_one : burgessMasterConst 1 1 = 2048 := by
  norm_num [burgessMasterConst]

@[simp] theorem burgessMasterConst_two_one : burgessMasterConst 2 1 = 2048 := by
  norm_num [burgessMasterConst]

/-- For `K_mom ≥ 1`, `burgessMasterConst r K_mom = max (4 ^ r) (2048 * K_mom)`. -/
theorem burgessMasterConst_eq_of_one_le (r : ℕ) {K_mom : ℝ} (hK : 1 ≤ K_mom) :
    burgessMasterConst r K_mom = max ((4 : ℝ) ^ r) (2048 * K_mom) := by
  rw [burgessMasterConst_def, max_eq_left hK]

/-- `burgessMasterConst r K_mom` is at least `2048` for all `r` and `K_mom`. -/
theorem two_thousand_forty_eight_le_burgessMasterConst (r : ℕ) (K_mom : ℝ) :
    2048 ≤ burgessMasterConst r K_mom :=
  (by linarith [le_max_right K_mom 1] : (2048 : ℝ) ≤ 2048 * max K_mom 1).trans (le_max_right _ _)

/-- `2048 * K_mom ≤ burgessMasterConst r K_mom` for every `r` and `K_mom`. -/
theorem two_thousand_forty_eight_mul_le_burgessMasterConst (r : ℕ) (K_mom : ℝ) :
    2048 * K_mom ≤ burgessMasterConst r K_mom :=
  (mul_le_mul_of_nonneg_left (le_max_left K_mom 1) (by norm_num)).trans (le_max_right _ _)

/-- Positivity of `burgessMasterConst r K_mom` for `1 ≤ K_mom`. -/
theorem burgessMasterConst_pos (r : ℕ) {K_mom : ℝ} (hK : 1 ≤ K_mom) :
    0 < burgessMasterConst r K_mom :=
  (by linarith : 0 < 2048 * K_mom).trans_le (two_thousand_forty_eight_mul_le_burgessMasterConst r _)

/-- Non-negativity of `burgessMasterConst r K_mom` for arbitrary `r` and `K_mom`. -/
theorem burgessMasterConst_nonneg (r : ℕ) (K_mom : ℝ) : 0 ≤ burgessMasterConst r K_mom := by
  linarith [two_thousand_forty_eight_le_burgessMasterConst r K_mom]

/-- `(4 : ℝ) ^ r ≤ burgessMasterConst r K_mom`. -/
theorem four_pow_le_burgessMasterConst (r : ℕ) (K_mom : ℝ) :
    (4 : ℝ) ^ r ≤ burgessMasterConst r K_mom := le_max_left _ _

/-- Monotonicity of `burgessMasterConst` in the rank `r`. -/
theorem burgessMasterConst_mono_left {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (K_mom : ℝ) :
    burgessMasterConst r₁ K_mom ≤ burgessMasterConst r₂ K_mom :=
  max_le_max_right _ (pow_le_pow_right₀ (by norm_num) hr)

/-- Monotonicity of `burgessMasterConst` in `K_mom`. -/
theorem burgessMasterConst_mono_right (r : ℕ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    burgessMasterConst r K₁ ≤ burgessMasterConst r K₂ := by
  rw [burgessMasterConst_def, burgessMasterConst_def]
  gcongr

/-- Concrete witnesses for `burgessMasterConst` at `(2, 1)` and `(6, 1)`. -/
theorem exists_burgessMasterConst_witnesses :
    burgessMasterConst 2 1 = 2048 ∧ burgessMasterConst 6 1 = 4096 ∧
      burgessMasterConst 2 1 < burgessMasterConst 6 1 := by norm_num [burgessMasterConst]

private lemma one_le_one_add_log_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℝ) ≤ 1 + Real.log (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (p : ℝ))]

private lemma burgess_regime_rank_one {p : ℕ} {S : ℤ → ℕ → ℝ} (h_nonneg : ∀ M N, 0 ≤ S M N)
    (h_pv : ∀ M N, S M N ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) (K_mom : ℝ) (M : ℤ)
    (N : ℕ) :
    S M N ≤ burgessMasterConst 1 K_mom * (N : ℝ) ^ (1 - 1 / ((1 : ℕ) : ℝ)) *
      (p : ℝ) ^ burgessExponent 1 * (1 + Real.log (p : ℝ)) := by
  have hpv_nonneg := (h_nonneg M N).trans (h_pv M N)
  have hC_div : (1 : ℝ) ≤ burgessMasterConst 1 K_mom / 2 := by
    linarith [two_thousand_forty_eight_le_burgessMasterConst 1 K_mom]
  rw [show (N : ℝ) ^ (1 - 1 / ((1 : ℕ) : ℝ)) = 1 by norm_num, mul_one,
    burgessExponent_one, ← Real.sqrt_eq_rpow]
  calc
    S M N ≤ 1 * (2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := by simpa using h_pv M N
    _ ≤ (burgessMasterConst 1 K_mom / 2) * (2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) :=
      mul_le_mul_of_nonneg_right hC_div hpv_nonneg
    _ = burgessMasterConst 1 K_mom * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by ring

private lemma burgess_regime_small_modulus {p r N : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hp_small : p < 4 ^ r) (hN : 1 ≤ N) {S : ℤ → ℕ → ℝ} (h_triv : ∀ M N, S M N ≤ (N : ℝ))
    (h_pv : ∀ M N, S M N ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) (K_mom : ℝ) (M : ℤ) :
    S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
      (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_N : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (r : ℝ)) :=
    Real.one_le_rpow hN1 (by linarith [div_le_one_of_le₀ hr1 (by positivity : (0 : ℝ) ≤ r)])
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1_p := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ p) (burgessExponent_nonneg r)
  have h1_log := one_le_one_add_log_of_two_le hp
  have h1_NP := one_le_mul_of_one_le_of_one_le h1_N h1_p
  have h4_le := four_pow_le_burgessMasterConst r K_mom
  set T : ℝ := (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r
  rcases le_or_gt N p with hNp | hNp
  · have hN_lt : (N : ℝ) ≤ (4 : ℝ) ^ r := by exact_mod_cast le_trans hNp hp_small.le
    refine ((h_triv M N).trans (hN_lt.trans h4_le)).trans ?_
    refine (le_mul_of_one_le_right (burgessMasterConst_nonneg r K_mom)
      (one_le_mul_of_one_le_of_one_le h1_NP h1_log)).trans_eq ?_
    ring
  · have hsqrt_le : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ r := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num]
      exact_mod_cast hp_small.le
    have h2_pow : 2 * (2 : ℝ) ^ r ≤ (4 : ℝ) ^ r := by
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ r := le_self_pow₀ (by norm_num) (by omega)
      have h4_eq : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by
        rw [← mul_pow]
        norm_num
      nlinarith
    have hstep1 : S M N ≤ burgessMasterConst r K_mom * (1 + Real.log (p : ℝ)) := by
      nlinarith [h_pv M N]
    refine hstep1.trans ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (burgessMasterConst_nonneg r K_mom) h1_NP) (by linarith)).trans_eq ?_)
    dsimp [T]
    ring

private lemma burgess_regime_short_interval {p r N : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hN1 : 1 ≤ N) (hN_short : (N : ℝ) ≤ 16 * (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ))))
    {S : ℤ → ℕ → ℝ} (h_triv : ∀ M N, S M N ≤ (N : ℝ)) (K_mom : ℝ) (M : ℤ) :
    S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
      (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h_inv_le_one : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
  have h_N_inv : (N : ℝ) ^ (1 / (r : ℝ)) ≤ 16 * (p : ℝ) ^ burgessExponent r := by
    refine (Real.rpow_le_rpow hN_pos.le hN_short (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      burgess_lower_threshold_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le_of_le_one (by norm_num) h_inv_le_one) (by positivity)
  have hN_le : (N : ℝ) ≤ 16 * ((N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r) := by
    have hsplit : (N : ℝ) = (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ)) := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    conv_lhs => rw [hsplit]
    linarith [mul_le_mul_of_nonneg_left h_N_inv (Real.rpow_nonneg hN_pos.le (1 - 1 / (r : ℝ)))]
  have h16_le : (16 : ℝ) ≤ burgessMasterConst r K_mom := by
    linarith [two_thousand_forty_eight_le_burgessMasterConst r K_mom]
  refine (((h_triv M N).trans hN_le).trans
    (mul_le_mul_of_nonneg_right h16_le (by positivity))).trans ?_
  refine (le_mul_of_one_le_right (by positivity) (one_le_one_add_log_of_two_le hp)).trans_eq ?_
  ring

private lemma burgess_regime_long_interval {p r N : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hN_long : (1 / 4 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ))) ≤ (N : ℝ))
    {S : ℤ → ℕ → ℝ} (h_pv : ∀ M N, S M N ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))
    (K_mom : ℝ) (M : ℤ) :
    S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
      (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hexp_nonneg : (0 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    linarith [div_le_one_of_le₀ hr1 (by positivity : (0 : ℝ) ≤ (r : ℝ))]
  have hexp_le_one : 1 - 1 / (r : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity]
  have hquarter_le : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 - 1 / (r : ℝ)) :=
    (Real.rpow_one (1 / 4 : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le_one)
  have hsqrt_bound : (1 / 4 : ℝ) * Real.sqrt (p : ℝ) ≤
      (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r := by
    have h_eq : (1 / 4 : ℝ) * Real.sqrt (p : ℝ) = (1 / 4 : ℝ) *
        (((p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ)))) ^ (1 - 1 / (r : ℝ)) *
          (p : ℝ) ^ burgessExponent r) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [← burgess_exponent_balance_identity hr]
      rw [Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le]
    rw [h_eq]
    refine (?_ : _ ≤ ((1 / 4 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ)))) ^
        (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hN_long hexp_nonneg)
        (by positivity))
    rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hquarter_le (by positivity)) (by positivity)
  have hlog_nonneg := le_trans zero_le_one (one_le_one_add_log_of_two_le hp)
  have h8_le : (8 : ℝ) ≤ burgessMasterConst r K_mom := by
    linarith [two_thousand_forty_eight_le_burgessMasterConst r K_mom]
  have h2sqrt : 2 * Real.sqrt (p : ℝ) ≤
      8 * ((N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r) := by linarith
  refine ((h_pv M N).trans (mul_le_mul_of_nonneg_right h2sqrt hlog_nonneg)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h8_le (by positivity)) hlog_nonneg).trans_eq ?_
  ring

private lemma burgess_middle_window_main_term_le {p r N : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r)
    (hp : 4 ^ r ≤ p) {K_mom : ℝ} (hK_mom : 1 ≤ K_mom)
    (hN_lo : 16 * (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ))) < (N : ℝ)) :
    let A := burgessScaleA p r N
    let B := burgessScaleB p r
    ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (K_mom * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ))) ^
          (1 / (2 * (r : ℝ))) ≤
      (1024 * K_mom) * ((A : ℝ) * (B : ℝ)) * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  dsimp only
  set A := burgessScaleA p r N
  set B := burgessScaleB p r
  set α : ℝ := 1 / (2 * (r : ℝ))
  set L : ℝ := 1 + Real.log (p : ℝ)
  have hr1 : 1 ≤ r := by omega
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hα_pos : 0 < α := by positivity
  have hα_le_one : α ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h2α_eq : 2 * α = 1 / (r : ℝ) := by
    dsimp [α]
    field_simp
  have h2α_le_one : 2 * α ≤ 1 :=
    h2α_eq.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
  have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1_L : 1 ≤ L := one_le_one_add_log_of_two_le hp2
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast one_le_burgessScaleA hr1 hp hN_lo
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast one_le_burgessScaleB hr1 hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_lo.le
  have h_fac1 : ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) =
      (A : ℝ) ^ (1 - 2 * α) * (N : ℝ) ^ (1 - 1 / (r : ℝ)) := by
    push_cast
    rw [Real.mul_rpow hA_pos.le hN_pos.le, h2α_eq]
  have h_fac2 : (4 * (A : ℝ) * (N : ℝ) * L ^ 2) ^ α ≤ 4 * (A : ℝ) ^ α * (N : ℝ) ^ α * L := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ^ α ≤ 4 := rpow_le_self_of_one_le_of_le_one (by norm_num) hα_le_one
    have hL : (L ^ 2) ^ α ≤ L := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul (by linarith),
        show ((2 : ℕ) : ℝ) * α = 2 * α by norm_num]
      exact rpow_le_self_of_one_le_of_le_one h1_L h2α_le_one
    have h4L := mul_le_mul_of_nonneg_right (mul_le_mul h4 hL (by positivity) (by positivity))
      (by positivity : (0 : ℝ) ≤ (A : ℝ) ^ α * (N : ℝ) ^ α)
    linarith
  have h_NA_ratio : (A : ℝ) ^ (1 - 2 * α) * (A : ℝ) ^ α * (N : ℝ) ^ α ≤
      32 * (A : ℝ) * (B : ℝ) ^ α := by
    have hA_comb : (A : ℝ) ^ (1 - 2 * α) * (A : ℝ) ^ α = (A : ℝ) * (A : ℝ) ^ (-α) := by
      rw [← Real.rpow_add hA_pos, show 1 - 2 * α + α = (1 : ℝ) + (-α) by ring,
        Real.rpow_add hA_pos, Real.rpow_one]
    have hAN_div : (A : ℝ) ^ (-α) * (N : ℝ) ^ α = ((N : ℝ) / (A : ℝ)) ^ α := by
      rw [Real.rpow_neg hA_pos.le, div_eq_mul_inv, Real.mul_rpow hN_pos.le (by positivity),
        Real.inv_rpow hA_pos.le, mul_comm]
    have hA_lo := div_thirty_two_le_burgessScaleA hr1 hp hN_lo
    have hdiv_le : (N : ℝ) / (A : ℝ) ≤ 32 * (B : ℝ) := by
      rw [div_le_iff₀ hA_pos]
      rw [div_le_iff₀ (by positivity)] at hA_lo
      linarith
    have hrpow_div : ((N : ℝ) / (A : ℝ)) ^ α ≤ 32 * (B : ℝ) ^ α :=
      ((Real.rpow_le_rpow (by positivity) hdiv_le hα_pos.le).trans_eq
        (Real.mul_rpow (by positivity) hB_pos.le)).trans (mul_le_mul_of_nonneg_right
          (rpow_le_self_of_one_le_of_le_one (by norm_num) hα_le_one) (by positivity))
    rw [hA_comb, mul_assoc, hAN_div]
    linarith [mul_le_mul_of_nonneg_left hrpow_div hA_pos.le]
  have h_fac12 : ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) * (4 * (A : ℝ) * (N : ℝ) * L ^ 2) ^ α ≤
      128 * (A : ℝ) * (B : ℝ) ^ α * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * L := by
    rw [h_fac1]
    refine (mul_le_mul_of_nonneg_left h_fac2 (by positivity)).trans ?_
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_NA_ratio (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (r : ℝ)) * L)
    linarith
  have h_mom_inner : (p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) ≤
      2 * (p : ℝ) * (B : ℝ) ^ r := by
    have hterm := (mul_le_mul_of_nonneg_right (burgessScaleB_pow_le_sqrt p hr1)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp_pos.le)
    rw [two_mul, pow_add, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ r)]
  have h_fac3 : (K_mom * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ))) ^ α ≤
      2 * K_mom * (p : ℝ) ^ α * (B : ℝ) ^ (1 / 2 : ℝ) := by
    have hmul_le : K_mom * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)) ≤
        (2 * K_mom) * (p : ℝ) * (B : ℝ) ^ r := by nlinarith
    have hBr : ((B : ℝ) ^ r) ^ α = (B : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (B : ℝ) r, ← Real.rpow_mul hB_pos.le]
      congr 1
      dsimp [α]
      field_simp
    refine (Real.rpow_le_rpow (by positivity) hmul_le hα_pos.le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hp_pos.le, hBr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le_of_le_one (by linarith) hα_le_one) (by positivity)) (by positivity)
  set β : ℝ := ((r : ℝ) - 1) / (2 * (r : ℝ))
  have hβ_nonneg : 0 ≤ β := div_nonneg (by linarith) (by positivity)
  have hβ_le_one : β ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hB_lo : (1 / 4 : ℝ) * (p : ℝ) ^ α ≤ (B : ℝ) := quarter_rpow_le_burgessScaleB hr1 hp
  have hBp_comb : (B : ℝ) ^ α * (B : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ α ≤
      4 * (B : ℝ) * (p : ℝ) ^ burgessExponent r := by
    have hexp : α + (1 / 2 : ℝ) = (1 : ℝ) + (-β) := by
      dsimp [α, β]
      field_simp
      ring
    have hB_exp : (B : ℝ) ^ α * (B : ℝ) ^ (1 / 2 : ℝ) = (B : ℝ) * (B : ℝ) ^ (-β) := by
      rw [← Real.rpow_add hB_pos, hexp, Real.rpow_add hB_pos, Real.rpow_one]
    have hB_negβ : (B : ℝ) ^ (-β) ≤ 4 * (p : ℝ) ^ (-(α * β)) := by
      refine ((Real.rpow_le_rpow_of_nonpos (by positivity) hB_lo
          (neg_nonpos.mpr hβ_nonneg)).trans_eq ?_).trans (mul_le_mul_of_nonneg_right
          (rpow_le_self_of_one_le_of_le_one (by norm_num) hβ_le_one) (by positivity))
      rw [Real.mul_rpow (by positivity) (by positivity),
        show (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hp_pos.le]
      congr 2
      · ring
      · ring
    have hp_exp_eq : (p : ℝ) ^ (-(α * β)) * (p : ℝ) ^ α = (p : ℝ) ^ burgessExponent r := by
      rw [← Real.rpow_add hp_pos]
      congr 1
      dsimp [α, β]
      rw [burgessExponent_def]
      field_simp
      ring
    rw [hB_exp]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB_negβ hB_pos.le) (by positivity)).trans_eq ?_
    rw [show (B : ℝ) * (4 * (p : ℝ) ^ (-(α * β))) * (p : ℝ) ^ α =
      4 * (B : ℝ) * ((p : ℝ) ^ (-(α * β)) * (p : ℝ) ^ α) by ring, hp_exp_eq]
  refine ((mul_le_mul h_fac12 h_fac3 (by positivity) (by positivity)).trans_eq ?_).trans
    ((mul_le_mul_of_nonneg_left hBp_comb
      (by positivity : (0 : ℝ) ≤ 256 * K_mom * A * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * L)).trans_eq ?_)
  · ring
  · ring

private lemma burgess_middle_window_boundary_sum_le {p r N : ℕ} (hp2 : 2 ≤ p) (hr : 2 ≤ r)
    (hp : 4 ^ r ≤ p) (hN1 : 1 ≤ N) {S : ℤ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h_ih : ∀ m < N, ∀ M' : ℤ,
      S M' m ≤ C * (m : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r *
        (1 + Real.log (p : ℝ)))
    (M : ℤ) :
    let A := burgessScaleA p r N
    let B := burgessScaleB p r
    ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B, (S M (a * b) + S (M + (N : ℤ)) (a * b)) ≤
      (1 / 2 : ℝ) * C * ((A : ℝ) * (B : ℝ)) * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  dsimp only
  set A := burgessScaleA p r N
  set B := burgessScaleB p r
  have hr1 : 1 ≤ r := by omega
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hexp_half : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    have hinv_le : 1 / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h16_contract : (1 / 16 : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_half).trans_eq ?_
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have hAB_lt : A * B < N := burgessScaleA_mul_scaleB_lt hr1 hp hN1
  have hAB_div : (A : ℝ) * (B : ℝ) ≤ (N : ℝ) / 16 := burgessScaleA_mul_scaleB_le_div_sixteen hr1 hp
  have hlog_nonneg : (0 : ℝ) ≤ 1 + Real.log (p : ℝ) :=
    le_trans zero_le_one (one_le_one_add_log_of_two_le hp2)
  set U : ℝ := C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r *
    (1 + Real.log (p : ℝ))
  have h_term : ∀ a ∈ Finset.Icc 1 A, ∀ b ∈ Finset.Icc 1 B,
      S M (a * b) + S (M + (N : ℤ)) (a * b) ≤ (1 / 2 : ℝ) * U := by
    intro a ha b hb
    have hab_le_AB : a * b ≤ A * B :=
      Nat.mul_le_mul (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2
    have hab_lt : a * b < N := lt_of_le_of_lt hab_le_AB hAB_lt
    have hab_div : ((a * b : ℕ) : ℝ) ≤ (N : ℝ) / 16 := by
      have hab_real : ((a * b : ℕ) : ℝ) ≤ (A : ℝ) * (B : ℝ) := by exact_mod_cast hab_le_AB
      linarith
    have hab_pow : ((a * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        (1 / 4 : ℝ) * (N : ℝ) ^ (1 - 1 / (r : ℝ)) := by
      refine ((Real.rpow_le_rpow (by positivity) hab_div (by linarith)).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_right h16_contract (by positivity))
      rw [div_eq_inv_mul, inv_eq_one_div, Real.mul_rpow (by positivity) (by positivity)]
    have h_single : ∀ M' : ℤ, S M' (a * b) ≤ (1 / 4 : ℝ) * U := by
      intro M'
      refine (h_ih (a * b) hab_lt M').trans ?_
      dsimp [U]
      have hm := mul_le_mul_of_nonneg_left hab_pow
        (by positivity : (0 : ℝ) ≤ C * (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)))
      linarith
    linarith [h_single M, h_single (M + (N : ℤ))]
  calc
    ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B, (S M (a * b) + S (M + (N : ℤ)) (a * b))
        ≤ ∑ _ ∈ Finset.Icc 1 A, ∑ _ ∈ Finset.Icc 1 B, ((1 / 2 : ℝ) * U) :=
          Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ h_term a ha b hb
    _ = (1 / 2 : ℝ) * C * ((A : ℝ) * (B : ℝ)) * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, U]
          ring

/-! ### Section 5: The strong-induction closure engine and concrete non-vacuity model -/

/-- **Burgess Strong-Induction Closure Theorem**: for `p ≥ 2`, `r ≥ 1`, and a non-negative family
`S : ℤ → ℕ → ℝ` obeying `S M 0 = 0`, `S M N ≤ N`, `S M N ≤ 2 * √p * (1 + log p)`, and the Burgess
amplification step on `(burgessScaleA p r N, burgessScaleB p r)`, we have
`S M N ≤ burgessMasterConst r K_mom * N ^ (1 - 1 / r) * p ^ burgessExponent r * (1 + log p)`. -/
theorem burgess_strong_induction_closure {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {S : ℤ → ℕ → ℝ}
    (h_nonneg : ∀ M N, 0 ≤ S M N)
    (h_zero : ∀ M, S M 0 = 0)
    (h_triv : ∀ M N, S M N ≤ (N : ℝ))
    (h_pv : ∀ M N, S M N ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))
    {K_mom : ℝ} (hK_mom : 1 ≤ K_mom)
    (h_step : ∀ (M : ℤ) (N : ℕ), 2 ≤ r → 4 ^ r ≤ p →
      let A := burgessScaleA p r N
      let B := burgessScaleB p r
      1 ≤ A → 1 ≤ B → A ≤ N → A < p → A * B < N → 2 * A * N < p →
      (A : ℝ) * (B : ℝ) * S M N ≤
        ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (K_mom * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ))) ^
            (1 / (2 * (r : ℝ))) +
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          (S M (a * b) + S (M + (N : ℤ)) (a * b))) :
    ∀ (M : ℤ) (N : ℕ),
      S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · intro M N
    exact burgess_regime_rank_one h_nonneg h_pv K_mom M N
  · suffices h_all : ∀ (N : ℕ) (M : ℤ),
        S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) from
      fun M N ↦ h_all N M
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro M
      rcases eq_or_ne N 0 with rfl | hN0
      · rw [h_zero M]
        have hC := burgessMasterConst_nonneg r K_mom
        have hlog : (0 : ℝ) ≤ 1 + Real.log (p : ℝ) :=
          le_trans zero_le_one (one_le_one_add_log_of_two_le hp)
        positivity
      · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
        rcases lt_or_ge p (4 ^ r) with hp_small | hp_large
        · exact burgess_regime_small_modulus hp hr hp_small hN1 h_triv h_pv K_mom M
        · rcases le_or_gt (N : ℝ)
              (16 * (p : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ)))) with hN_short | hN_lo
          · exact burgess_regime_short_interval hp hr hN1 hN_short h_triv K_mom M
          · rcases le_or_gt ((1 / 4 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / (4 * (r : ℝ))))
                (N : ℝ) with hN_long | hN_hi
            · exact burgess_regime_long_interval hp hr hN_long h_pv K_mom M
            · set A := burgessScaleA p r N
              set B := burgessScaleB p r
              have hA1 : 1 ≤ A := one_le_burgessScaleA hr hp_large hN_lo
              have hB1 : 1 ≤ B := one_le_burgessScaleB hr hp_large
              have h2AN_lt : 2 * A * N < p := two_mul_burgessScaleA_mul_lt_prime hr hp_large hN_hi
              have hstep_inst := h_step M N hr2 hp_large hA1 hB1
                (burgessScaleA_le_length hr hp_large hN1) (burgessScaleA_lt_prime hN1 h2AN_lt)
                (burgessScaleA_mul_scaleB_lt hr hp_large hN1) h2AN_lt
              have hmain := burgess_middle_window_main_term_le hp hr2 hp_large hK_mom hN_lo
              have hbdry := burgess_middle_window_boundary_sum_le hp hr2 hp_large hN1
                (burgessMasterConst_nonneg r K_mom) ih M
              have h1024_le : 1024 * K_mom ≤ (1 / 2 : ℝ) * burgessMasterConst r K_mom := by
                linarith [two_thousand_forty_eight_mul_le_burgessMasterConst r K_mom]
              have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
              have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
              have hL_ge := one_le_one_add_log_of_two_le hp
              have htail_nonneg : (0 : ℝ) ≤ ((A : ℝ) * (B : ℝ)) *
                  ((N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r *
                    (1 + Real.log (p : ℝ))) := by positivity
              have hm := mul_le_mul_of_nonneg_right h1024_le htail_nonneg
              have hAB_S : (A : ℝ) * (B : ℝ) * S M N ≤
                  ((A : ℝ) * (B : ℝ)) * (burgessMasterConst r K_mom *
                    (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ burgessExponent r *
                    (1 + Real.log (p : ℝ))) := by linarith
              exact le_of_mul_le_mul_left hAB_S (by positivity)

/-- Square-root-cancellation model `burgessSqrtModel p M N = min (√N) (2 √p (1 + log p))`. -/
noncomputable def burgessSqrtModel (p : ℕ) : ℤ → ℕ → ℝ :=
  fun _ N ↦ min (Real.sqrt (N : ℝ)) (2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))

/-- Definitional expansion of `burgessSqrtModel`. -/
theorem burgessSqrtModel_def (p : ℕ) (M : ℤ) (N : ℕ) :
    burgessSqrtModel p M N =
      min (Real.sqrt (N : ℝ)) (2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := rfl

@[simp] theorem burgessSqrtModel_zero (p : ℕ) (M : ℤ) : burgessSqrtModel p M 0 = 0 := by
  rw [burgessSqrtModel_def, Nat.cast_zero, Real.sqrt_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
    have hlog : (0 : ℝ) ≤ 1 + Real.log (p : ℝ) := by linarith [Real.log_nonneg hp1]
    exact min_eq_left (by positivity)

/-- For `p ≥ 2`, `burgessSqrtModel p M 1 = 1`, witnessing nontrivial positivity. -/
theorem burgessSqrtModel_one {p : ℕ} (hp : 2 ≤ p) (M : ℤ) : burgessSqrtModel p M 1 = 1 := by
  rw [burgessSqrtModel_def, Nat.cast_one, Real.sqrt_one]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1_sqrt := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith : (1 : ℝ) ^ 2 ≤ p)
  have h1_log := one_le_one_add_log_of_two_le hp
  exact min_eq_left (by nlinarith)

/-- Concrete witnesses for `burgessSqrtModel` at `p = 2, N = 1` and `p = 17, N = 4`. -/
theorem exists_burgessSqrtModel_witnesses :
    burgessSqrtModel 2 0 1 = 1 ∧ burgessSqrtModel 17 0 4 = 2 := by
  refine ⟨burgessSqrtModel_one (by norm_num) 0, ?_⟩
  rw [burgessSqrtModel_def, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]
  have hsqrt17 := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num : (4 : ℝ) ^ 2 ≤ ((17 : ℕ) : ℝ))
  have hlog17 := one_le_one_add_log_of_two_le (p := 17) (by norm_num)
  exact min_eq_left (by nlinarith)

/-- Unconditional verification that `burgessSqrtModel p` satisfies all hypotheses of
`burgess_strong_induction_closure` (with `K_mom = 1`) and obeys the full Burgess master bound. -/
theorem burgessSqrtModel_satisfies_closure_bound {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (M : ℤ)
    (N : ℕ) :
    burgessSqrtModel p M N ≤ burgessMasterConst r 1 * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
      (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ)) := by
  have h_nonneg : ∀ M' N', 0 ≤ burgessSqrtModel p M' N' := fun _ _ ↦ by
    have hlog := one_le_one_add_log_of_two_le hp
    exact le_min (Real.sqrt_nonneg _) (by positivity)
  have h_triv : ∀ M' N', burgessSqrtModel p M' N' ≤ (N' : ℝ) := fun _ N' ↦ by
    refine (min_le_left _ _).trans ?_
    rcases eq_or_ne N' 0 with rfl | hN0
    · simp
    · have hN1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  apply burgess_strong_induction_closure hp hr h_nonneg (burgessSqrtModel_zero p)
    h_triv (fun _ _ ↦ min_le_right _ _) le_rfl _ M N
  intro M' N' hr2 _ A B hA1 hB1 _ _ hAB_lt h2AN_lt
  set AN : ℝ := ((A * N' : ℕ) : ℝ)
  set α : ℝ := 1 / (2 * (r : ℝ))
  have hB_le_N : B ≤ N' := le_trans (Nat.le_mul_of_pos_left B hA1) hAB_lt.le
  have hsqrtB_le : Real.sqrt (B : ℝ) ≤ Real.sqrt (N' : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hB_le_N)
  have h_lhs : (A : ℝ) * (B : ℝ) * burgessSqrtModel p M' N' ≤ AN * Real.sqrt (B : ℝ) := by
    have hB_sq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (B : ℝ))
    have hN_sq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (N' : ℝ))
    have hB_sqrtN : (B : ℝ) * Real.sqrt (N' : ℝ) ≤ (N' : ℝ) * Real.sqrt (B : ℝ) := by
      calc
        (B : ℝ) * Real.sqrt (N' : ℝ) =
            Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N' : ℝ)) := by
          conv_lhs => rw [← hB_sq]
          rw [mul_assoc]
        _ ≤ Real.sqrt (B : ℝ) * (Real.sqrt (N' : ℝ) * Real.sqrt (N' : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtB_le (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
        _ = (N' : ℝ) * Real.sqrt (B : ℝ) := by rw [hN_sq, mul_comm]
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
    dsimp [AN]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hB_sqrtN (by positivity : (0 : ℝ) ≤ (A : ℝ))]
  have hAN_pos : 0 < AN := Nat.cast_pos.mpr (Nat.mul_pos hA1 (le_trans hB1 hB_le_N))
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h_log1 : (1 : ℝ) ≤ (1 + Real.log (p : ℝ)) ^ 2 := by
    nlinarith [one_le_one_add_log_of_two_le hp]
  have h_f2_ge : AN ^ α ≤ (4 * (A : ℝ) * (N' : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ α := by
    refine Real.rpow_le_rpow hAN_pos.le ?_ (by positivity)
    dsimp [AN]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (A : ℝ) * (N' : ℝ) by positivity]
  have h_f3_ge : AN ^ α * Real.sqrt (B : ℝ) ≤
      ((1 : ℝ) * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ))) ^ α := by
    have hAN_le_p : AN ≤ (p : ℝ) := by
      have h_le : A * N' ≤ 2 * A * N' := by
        rw [Nat.mul_assoc, Nat.two_mul]
        exact Nat.le_add_left _ _
      exact Nat.cast_le.mpr (le_trans h_le h2AN_lt.le)
    have h_in : AN * (B : ℝ) ^ r ≤
        (1 : ℝ) * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ)) := by
      have hextra : (0 : ℝ) ≤ (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right hAN_le_p (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ r)]
    refine (?_ : AN ^ α * Real.sqrt (B : ℝ) = (AN * (B : ℝ) ^ r) ^ α).trans_le
      (Real.rpow_le_rpow (by positivity) h_in (by positivity))
    rw [Real.mul_rpow hAN_pos.le (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (B : ℝ) r, ← Real.rpow_mul (by positivity)]
    congr 2
    dsimp [α]
    field_simp
  have h_main_ge : AN * Real.sqrt (B : ℝ) ≤ AN ^ (1 - 1 / (r : ℝ)) *
      (4 * (A : ℝ) * (N' : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ α *
      ((1 : ℝ) * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ))) ^ α := by
    have hexp : 1 - 1 / (r : ℝ) + α + α = 1 := by
      dsimp [α]
      field_simp
      ring
    have hAN_id : (AN ^ (1 - 1 / (r : ℝ)) * AN ^ α) * (AN ^ α * Real.sqrt (B : ℝ)) =
        AN * Real.sqrt (B : ℝ) := by
      rw [show (AN ^ (1 - 1 / (r : ℝ)) * AN ^ α) * (AN ^ α * Real.sqrt (B : ℝ)) =
          (AN ^ (1 - 1 / (r : ℝ)) * AN ^ α * AN ^ α) * Real.sqrt (B : ℝ) by ring,
        ← Real.rpow_add hAN_pos, ← Real.rpow_add hAN_pos, hexp, Real.rpow_one]
    rw [← hAN_id]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h_f2_ge (by positivity)) h_f3_ge
      (by positivity) (by positivity)
  have h_sum_nonneg : (0 : ℝ) ≤ ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
      (burgessSqrtModel p M' (a * b) + burgessSqrtModel p (M' + (N' : ℤ)) (a * b)) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ add_nonneg (h_nonneg _ _) (h_nonneg _ _)
  exact h_lhs.trans (le_add_of_le_of_nonneg h_main_ge h_sum_nonneg)

/-! ### Section 6: Logarithm-to-`p ^ ε` absorption and `p ^ (burgessExponent r + ε)` bound -/

/-- Explicit logarithm-to-power absorption inequality: for `ε > 0` and `x ≥ 1`,
`1 + log x ≤ (1 + 1 / ε) * x ^ ε`. -/
theorem one_add_log_le_const_mul_rpow {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have hxε_ge : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hlog_pow : ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow hx_pos ε).symm
  have hlog_sub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
  have hlog_le : Real.log x ≤ (1 / ε) * x ^ ε := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hε]
    linarith
  linarith

/-- Existential logarithm-to-`x ^ ε` bound: for every `ε > 0`, there exists `L > 0` with
`1 + log x ≤ L * x ^ ε` for all `x ≥ 1`. -/
theorem exists_one_add_log_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ L * x ^ ε :=
  ⟨1 + 1 / ε, by positivity, fun _ hx ↦ one_add_log_le_const_mul_rpow hε hx⟩

/-- Explicit absorbed Burgess constant `burgessMasterConst r K_mom * (1 + 1 / ε)`. -/
noncomputable def burgessEpsConst (r : ℕ) (K_mom ε : ℝ) : ℝ :=
  burgessMasterConst r K_mom * (1 + 1 / ε)

/-- Definitional expansion of `burgessEpsConst`. -/
theorem burgessEpsConst_def (r : ℕ) (K_mom ε : ℝ) :
    burgessEpsConst r K_mom ε = burgessMasterConst r K_mom * (1 + 1 / ε) := rfl

@[simp] theorem burgessEpsConst_one_one_one : burgessEpsConst 1 1 1 = 4096 := by
  norm_num [burgessEpsConst, burgessMasterConst]

@[simp] theorem burgessEpsConst_two_one_half : burgessEpsConst 2 1 2⁻¹ = 6144 := by
  norm_num [burgessEpsConst, burgessMasterConst]

/-- Positivity of `burgessEpsConst r K_mom ε` for `1 ≤ K_mom` and `0 < ε`. -/
theorem burgessEpsConst_pos (r : ℕ) {K_mom ε : ℝ} (hK : 1 ≤ K_mom) (hε : 0 < ε) :
    0 < burgessEpsConst r K_mom ε := by
  rw [burgessEpsConst_def]
  have hC := burgessMasterConst_pos r hK
  positivity

/-- Concrete witnesses for `burgessEpsConst` at `(1, 1, 1)` and `(2, 1, 2⁻¹)`. -/
theorem exists_burgessEpsConst_witnesses :
    burgessEpsConst 1 1 1 = 4096 ∧ burgessEpsConst 2 1 2⁻¹ = 6144 ∧
      0 < burgessEpsConst 2 1 2⁻¹ :=
  ⟨burgessEpsConst_one_one_one, burgessEpsConst_two_one_half,
    burgessEpsConst_pos 2 le_rfl (by positivity)⟩

/-- Direct `p ^ (burgessExponent r + ε)` corollary from a logarithmic Burgess bound. -/
theorem burgess_eps_bound_of_log_bound (r : ℕ) {K_mom ε : ℝ} (hK_mom : 1 ≤ K_mom) (hε : 0 < ε) :
    ∃ C > 0, ∀ {p : ℕ}, 2 ≤ p → ∀ {S : ℤ → ℕ → ℝ},
      (∀ (M : ℤ) (N : ℕ), S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ))) →
      ∀ (M : ℤ) (N : ℕ),
        S M N ≤ C * (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) := by
  refine ⟨burgessEpsConst r K_mom ε, burgessEpsConst_pos r hK_mom hε, fun {p} hp {S} h_log M N ↦ ?_⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hC_nonneg := burgessMasterConst_nonneg r K_mom
  refine ((h_log M N).trans (mul_le_mul_of_nonneg_left
    (one_add_log_le_const_mul_rpow hε hp1) (by positivity))).trans_eq ?_
  rw [burgessEpsConst_def, Real.rpow_add hp_pos]
  ring

/-- Combined strong-induction closure with `p ^ ε` absorption. -/
theorem burgess_strong_induction_eps_closure {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    {S : ℤ → ℕ → ℝ} (h_nonneg : ∀ M N, 0 ≤ S M N) (h_zero : ∀ M, S M 0 = 0)
    (h_triv : ∀ M N, S M N ≤ (N : ℝ))
    (h_pv : ∀ M N, S M N ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))
    {K_mom ε : ℝ} (hK_mom : 1 ≤ K_mom) (hε : 0 < ε)
    (h_step : ∀ (M : ℤ) (N : ℕ), 2 ≤ r → 4 ^ r ≤ p →
      let A := burgessScaleA p r N
      let B := burgessScaleB p r
      1 ≤ A → 1 ≤ B → A ≤ N → A < p → A * B < N → 2 * A * N < p →
      (A : ℝ) * (B : ℝ) * S M N ≤
        ((A * N : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (K_mom * ((p : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (p : ℝ))) ^
            (1 / (2 * (r : ℝ))) +
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
          (S M (a * b) + S (M + (N : ℤ)) (a * b)))
    (M : ℤ) (N : ℕ) :
    S M N ≤ burgessEpsConst r K_mom ε * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
      (p : ℝ) ^ (burgessExponent r + ε) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h_main := burgess_strong_induction_closure hp hr h_nonneg h_zero h_triv h_pv hK_mom h_step
    M N
  have hC_nonneg := burgessMasterConst_nonneg r K_mom
  refine (h_main.trans (mul_le_mul_of_nonneg_left
    (one_add_log_le_const_mul_rpow hε hp1) (by positivity))).trans_eq ?_
  rw [burgessEpsConst_def, Real.rpow_add hp_pos]
  ring

/-! ### Section 7: The `p ^ (1 / 4 + δ)` subconvexity power-saving threshold -/

/-- Explicit amplification rank selector `burgessSubquarterRank δ = ⌈1 / (2 δ)⌉₊ + 1`. -/
noncomputable def burgessSubquarterRank (δ : ℝ) : ℕ := Nat.ceil (1 / (2 * δ)) + 1

/-- Definitional expansion of `burgessSubquarterRank`. -/
theorem burgessSubquarterRank_def (δ : ℝ) :
    burgessSubquarterRank δ = Nat.ceil (1 / (2 * δ)) + 1 := rfl

@[simp] theorem burgessSubquarterRank_zero : burgessSubquarterRank 0 = 1 := by
  norm_num [burgessSubquarterRank]

@[simp] theorem burgessSubquarterRank_one : burgessSubquarterRank 1 = 2 := by
  rw [burgessSubquarterRank_def, show Nat.ceil (1 / (2 * (1 : ℝ))) = 1 from
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))]

@[simp] theorem burgessSubquarterRank_quarter : burgessSubquarterRank 4⁻¹ = 3 := by
  rw [burgessSubquarterRank_def, show (1 : ℝ) / (2 * (4⁻¹ : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
    Nat.ceil_natCast]

/-- For every `δ > 0`, `2 ≤ burgessSubquarterRank δ`. -/
theorem two_le_burgessSubquarterRank {δ : ℝ} (hδ : 0 < δ) : 2 ≤ burgessSubquarterRank δ := by
  rw [burgessSubquarterRank_def]
  have hpos : 1 ≤ Nat.ceil (1 / (2 * δ)) := Nat.ceil_pos.mpr (by positivity)
  omega

/-- Key inverse-rank bound `1 / (4 * burgessSubquarterRank δ) < δ / 2` for `δ > 0`. -/
theorem inv_four_mul_subquarterRank_lt {δ : ℝ} (hδ : 0 < δ) :
    1 / (4 * (burgessSubquarterRank δ : ℝ)) < δ / 2 := by
  have hr_pos : (0 : ℝ) < (burgessSubquarterRank δ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_burgessSubquarterRank hδ)
  have hlt : 1 / (2 * δ) < (burgessSubquarterRank δ : ℝ) := by
    rw [burgessSubquarterRank_def]
    push_cast
    linarith [Nat.le_ceil (1 / (2 * δ))]
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hlt
  linarith

/-- Concrete witnesses for `burgessSubquarterRank` at `δ = 1` and `δ = 4⁻¹`. -/
theorem exists_burgessSubquarterRank_witnesses :
    burgessSubquarterRank 1 = 2 ∧ burgessSubquarterRank 4⁻¹ = 3 ∧
      2 ≤ burgessSubquarterRank 4⁻¹ :=
  ⟨burgessSubquarterRank_one, burgessSubquarterRank_quarter,
    two_le_burgessSubquarterRank (by positivity)⟩

/-- Quantitative sub-quarter power-saving inequality: for `δ > 0`, `r := burgessSubquarterRank δ`,
`ε := δ / (8 * r)`, and `η := δ / (4 * r)`, every `p ≥ 2` and `N ≥ p ^ (1 / 4 + δ)` obeys
`N ^ (1 - 1 / r) * p ^ (burgessExponent r + ε) ≤ N * p ^ (-η)`. -/
theorem quarter_plus_delta_saving_of_rank {δ : ℝ} (hδ : 0 < δ) {p N : ℕ} (hp : 2 ≤ p)
    (hN : (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ)) :
    let r := burgessSubquarterRank δ
    let ε := δ / (8 * (r : ℝ))
    let η := δ / (4 * (r : ℝ))
    (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) ≤ (N : ℝ) * (p : ℝ) ^ (-η) := by
  dsimp only
  set r := burgessSubquarterRank δ
  set ε : ℝ := δ / (8 * (r : ℝ))
  set η : ℝ := δ / (4 * (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_burgessSubquarterRank hδ)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlo_pos : (0 : ℝ) < (p : ℝ) ^ ((1 / 4 : ℝ) + δ) := Real.rpow_pos_of_pos hp_pos _
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hlo_pos hN
  have hN_split : (N : ℝ) ^ (1 - 1 / (r : ℝ)) = (N : ℝ) * (N : ℝ) ^ (-(1 / (r : ℝ))) := by
    rw [show 1 - 1 / (r : ℝ) = (1 : ℝ) + (-(1 / (r : ℝ))) by ring,
      Real.rpow_add hN_pos, Real.rpow_one]
  have hN_neg : (N : ℝ) ^ (-(1 / (r : ℝ))) ≤ (p : ℝ) ^ (-(((1 / 4 : ℝ) + δ) / (r : ℝ))) := by
    refine (Real.rpow_le_rpow_of_nonpos hlo_pos hN (neg_nonpos.mpr (by positivity))).trans_eq ?_
    rw [← Real.rpow_mul hp_pos.le]
    congr 1
    ring
  have hexp_le : -(((1 / 4 : ℝ) + δ) / (r : ℝ)) + (burgessExponent r + ε) ≤ -η := by
    have h_ident : -(((1 / 4 : ℝ) + δ) / (r : ℝ)) + burgessExponent r =
        (1 / (r : ℝ)) * (1 / (4 * (r : ℝ)) - δ) := by
      rw [burgessExponent_def]
      field_simp
      ring
    have hsub_lt : 1 / (4 * (r : ℝ)) - δ < -(δ / 2) := by
      linarith [inv_four_mul_subquarterRank_lt hδ]
    have hprod_lt : (1 / (r : ℝ)) * (1 / (4 * (r : ℝ)) - δ) < -(δ / (2 * (r : ℝ))) := by
      linarith [mul_lt_mul_of_pos_left hsub_lt (show (0 : ℝ) < 1 / (r : ℝ) by positivity),
        show (1 / (r : ℝ)) * (-(δ / 2)) = -(δ / (2 * (r : ℝ))) by ring]
    have h_eq : -(δ / (2 * (r : ℝ))) + ε - (-η) = -(δ / (8 * (r : ℝ))) := by
      dsimp [ε, η]
      field_simp
      ring
    linarith [show (0 : ℝ) < δ / (8 * (r : ℝ)) by positivity]
  rw [hN_split, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hN_neg (Real.rpow_nonneg hp_pos.le _)) hN_pos.le).trans ?_
  rw [← Real.rpow_add hp_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 hexp_le) hN_pos.le

/-- **Sub-Quarter Power-Saving Theorem**: for `δ > 0`, `r := Nat.ceil (1 / (2 * δ)) + 1 ≥ 2`,
`ε := δ / (8 * r) > 0`, and `η := δ / (4 * r) > 0` satisfy
`N ^ (1 - 1 / r) * p ^ (burgessExponent r + ε) ≤ N * p ^ (-η)` whenever `2 ≤ p` and
`p ^ (1 / 4 + δ) ≤ N`. -/
theorem exists_quarter_plus_delta_saving {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ≥ (2 : ℕ), ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (p : ℕ), 2 ≤ p → ∀ (N : ℕ),
      (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ) →
        (N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε) ≤
          (N : ℝ) * (p : ℝ) ^ (-η) := by
  set r := burgessSubquarterRank δ
  have hr2 : 2 ≤ r := two_le_burgessSubquarterRank hδ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hr2
  exact ⟨r, hr2, δ / (8 * (r : ℝ)), by positivity, δ / (4 * (r : ℝ)), by positivity,
    fun _ hp _ hN ↦ quarter_plus_delta_saving_of_rank hδ hp hN⟩

/-- End-to-end subconvexity saving corollary above `p ^ (1 / 4 + δ)`: for every `δ > 0` and
`K_mom ≥ 1`, there exist `r ≥ 2`, `η > 0`, and `C > 0` such that `S M N ≤ C * N * p ^ (-η)`
whenever `p ≥ 2`, `p ^ (1 / 4 + δ) ≤ N`, and `S` obeys the `r`-th logarithmic Burgess bound. -/
theorem exists_subquarter_character_sum_saving {δ K_mom : ℝ} (hδ : 0 < δ) (hK_mom : 1 ≤ K_mom) :
    ∃ r ≥ (2 : ℕ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {p : ℕ}, 2 ≤ p → ∀ {S : ℤ → ℕ → ℝ},
      (∀ (M : ℤ) (N : ℕ), S M N ≤ burgessMasterConst r K_mom * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
        (p : ℝ) ^ burgessExponent r * (1 + Real.log (p : ℝ))) →
      ∀ (M : ℤ) (N : ℕ), (p : ℝ) ^ ((1 / 4 : ℝ) + δ) ≤ (N : ℝ) →
        S M N ≤ C * (N : ℝ) * (p : ℝ) ^ (-η) := by
  obtain ⟨r, hr2, ε, hε, η, hη, h_save⟩ := exists_quarter_plus_delta_saving hδ
  obtain ⟨C, hC, h_eps⟩ := burgess_eps_bound_of_log_bound r hK_mom hε
  refine ⟨r, hr2, η, hη, C, hC, fun {p} hp {S} h_log M N hN ↦ ?_⟩
  have h1 : S M N ≤ C * ((N : ℝ) ^ (1 - 1 / (r : ℝ)) * (p : ℝ) ^ (burgessExponent r + ε)) := by
    linarith [h_eps hp h_log M N]
  exact (h1.trans (mul_le_mul_of_nonneg_left (h_save p hp N hN) hC.le)).trans_eq (by ring)

end BurgessPrimeBound
