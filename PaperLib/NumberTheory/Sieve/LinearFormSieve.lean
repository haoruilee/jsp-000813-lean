module

public import PaperLib.NumberTheory.Sieve.Basic
public import Mathlib.NumberTheory.Primorial

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Linear Form Discriminants, Singular Series Euler Factors, and Upper-Bound Prime Sieves
Discriminants, local congruence solution counts, and singular-series Euler factors for integer
linear forms $L_i(n) = a_i n + b_i$, simultaneous prime-value counts $\mathcal{N}(g, a, b; y)$,
$\mathcal{M}(g, a, b; y)$, and $\mathcal{M}(h; y)$, Selberg $\Lambda^2$ upper bounds via
`BoundingSieve`, sifting reductions, and the single-linear-form Brun--Titchmarsh inequality.

## Main declarations

- `Int.linearFormDiscriminant`, `Int.linearFormSolutionCount`, `Int.singularEulerFactor`,
  `Int.linearFormsPrimeCount`, `Int.linearFormsSiftedCount`, `Int.linearFormsBoundingSieve`,
  `Int.linearFormsSiftedCount_le_div_selbergSum_add`,
  `Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log`
-/

@[expose] public section

namespace Int

/-- Discriminant $E(a, b)$ of $g$ integer linear forms $L_i(n) = a_i n + b_i$. -/
def linearFormDiscriminant (g : ℕ) (a b : Fin g → ℤ) : ℤ :=
  (∏ i, a i) * ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)

/-- Definitional unfolding of `Int.linearFormDiscriminant`. -/
lemma linearFormDiscriminant_def (g : ℕ) (a b : Fin g → ℤ) :
    linearFormDiscriminant g a b = (∏ i : Fin g, a i) *
      ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1) := rfl

/-- The empty family of linear forms has discriminant $1$. -/
@[simp, grind =] lemma linearFormDiscriminant_zero (a b : Fin 0 → ℤ) :
    linearFormDiscriminant 0 a b = 1 := by simp [linearFormDiscriminant_def]

/-- Extended prime-argument discriminant $E^*(a, b)$ of $n$ and $a_i n + b_i$. -/
def primeLinearFormDiscriminant (g : ℕ) (a b : Fin g → ℤ) : ℤ := (∏ i, (a i * b i)) *
  ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)

/-- Definitional unfolding of `Int.primeLinearFormDiscriminant`. -/
lemma primeLinearFormDiscriminant_def (g : ℕ) (a b : Fin g → ℤ) :
    primeLinearFormDiscriminant g a b = (∏ i : Fin g, (a i * b i)) *
      ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1) := rfl

/-- Shift discriminant $E_{h_0,\dots,h_{g-1}} := (\prod_i h_i) \prod_{r < s} (h_s - h_r)$. -/
def shiftDiscriminant (g : ℕ) (h : Fin g → ℤ) : ℤ :=
  (∏ i : Fin g, h i) * ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (h p.1.2 - h p.1.1)

/-- Definitional unfolding of `Int.shiftDiscriminant`. -/
lemma shiftDiscriminant_def (g : ℕ) (h : Fin g → ℤ) :
    shiftDiscriminant g h =
      (∏ i : Fin g, h i) * ∏ p : {p : Fin g × Fin g // p.1 < p.2}, (h p.1.2 - h p.1.1) := rfl

/-- Local congruence solution count $\rho(m)$ in $[0, m)$ for $\prod_i (a_i n + b_i) \equiv 0$. -/
def linearFormSolutionCount (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- Definitional unfolding of `Int.linearFormSolutionCount`. -/
lemma linearFormSolutionCount_def (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) :
    linearFormSolutionCount g a b m =
      ((Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card := rfl

/-- At modulus $m = 0$, `Int.linearFormSolutionCount` vanishes. -/
@[simp, grind =] lemma linearFormSolutionCount_zero (g : ℕ) (a b : Fin g → ℤ) :
    linearFormSolutionCount g a b 0 = 0 := by simp [linearFormSolutionCount_def]

/-- Extended local congruence solution count $\rho^*(m)$ for $n \prod_i (a_i n + b_i) \equiv 0$. -/
def primeLinearFormSolutionCount (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun n : ℕ ↦ (↑n * ∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- Definitional unfolding of `Int.primeLinearFormSolutionCount`. -/
lemma primeLinearFormSolutionCount_def (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) :
    primeLinearFormSolutionCount g a b m =
      ((Finset.range m).filter fun n : ℕ ↦ (↑n * ∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card :=
  rfl

/-- At modulus $m = 0$, `Int.primeLinearFormSolutionCount` vanishes. -/
@[simp, grind =] lemma primeLinearFormSolutionCount_zero (g : ℕ) (a b : Fin g → ℤ) :
    primeLinearFormSolutionCount g a b 0 = 0 := by simp [primeLinearFormSolutionCount_def]

/-- Singular-series Euler factor $\mathfrak{S}_0(a, b)$ ($0$ when $E(a, b) = 0$). -/
noncomputable def singularEulerFactor (g : ℕ) (a b : Fin g → ℤ) : ℝ :=
  if linearFormDiscriminant g a b = 0 then 0
  else ∏ p ∈ (linearFormDiscriminant g a b).natAbs.primeFactors,
    ((1 : ℝ) - ↑(linearFormSolutionCount g a b p) / ↑p) * ((1 : ℝ) - 1 / ↑p) ^ (-↑g : ℤ)

/-- Definitional unfolding of `Int.singularEulerFactor`. -/
lemma singularEulerFactor_def (g : ℕ) (a b : Fin g → ℤ) :
    singularEulerFactor g a b = if linearFormDiscriminant g a b = 0 then 0
      else ∏ p ∈ (linearFormDiscriminant g a b).natAbs.primeFactors,
        ((1 : ℝ) - ↑(linearFormSolutionCount g a b p) / ↑p) * ((1 : ℝ) - 1 / ↑p) ^ (-↑g : ℤ) := rfl

/-- Extended singular-series Euler factor $\mathfrak{S}_0^*(a, b)$ ($0$ when $E^*(a, b) = 0$). -/
noncomputable def primeSingularEulerFactor (g : ℕ) (a b : Fin g → ℤ) : ℝ :=
  if primeLinearFormDiscriminant g a b = 0 then 0
  else ∏ p ∈ (primeLinearFormDiscriminant g a b).natAbs.primeFactors,
    ((1 : ℝ) - ↑(primeLinearFormSolutionCount g a b p) / ↑p) *
      ((1 : ℝ) - 1 / ↑p) ^ (-(↑g + 1 : ℤ))

/-- Definitional unfolding of `Int.primeSingularEulerFactor`. -/
lemma primeSingularEulerFactor_def (g : ℕ) (a b : Fin g → ℤ) :
    primeSingularEulerFactor g a b = if primeLinearFormDiscriminant g a b = 0 then 0
      else ∏ p ∈ (primeLinearFormDiscriminant g a b).natAbs.primeFactors,
        ((1 : ℝ) - ↑(primeLinearFormSolutionCount g a b p) / ↑p) *
          ((1 : ℝ) - 1 / ↑p) ^ (-(↑g + 1 : ℤ)) := rfl

/-- Identification of `Int.linearFormSolutionCount` with the solution count in $\mathrm{ZMod}\,m$
for `[NeZero m]`. -/
lemma linearFormSolutionCount_eq_card_zmod (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) [NeZero m] :
    linearFormSolutionCount g a b m = (Finset.univ.filter
      fun x : ZMod m ↦ ∏ i : Fin g, ((a i : ZMod m) * x + (b i : ZMod m)) = 0).card := by
  rw [linearFormSolutionCount_def]
  refine Finset.card_bij (fun n _ ↦ (n : ZMod m)) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn; simpa using hn.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] at hval
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and,
      ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [ZMod.natCast_zmod_val] using hx

/-- Chinese Remainder Theorem multiplicativity $\rho(m k) = \rho(m) \rho(k)$ for coprime $m, k$. -/
theorem linearFormSolutionCount_mul_of_coprime (g : ℕ) (a b : Fin g → ℤ) {m k : ℕ}
    (hcop : m.Coprime k) : linearFormSolutionCount g a b (m * k) =
      linearFormSolutionCount g a b m * linearFormSolutionCount g a b k := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  have : NeZero m := ⟨hm0⟩; have : NeZero k := ⟨hk0⟩
  have : NeZero (m * k) := ⟨mul_ne_zero hm0 hk0⟩
  rw [linearFormSolutionCount_eq_card_zmod, linearFormSolutionCount_eq_card_zmod,
    linearFormSolutionCount_eq_card_zmod, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  have hiff : ∀ x : ZMod (m * k),
      (∏ i : Fin g, ((a i : ZMod (m * k)) * x + (b i : ZMod (m * k))) = 0) ↔
        (∏ i : Fin g, ((a i : ZMod m) * (e x).1 + (b i : ZMod m)) = 0) ∧
          (∏ i : Fin g, ((a i : ZMod k) * (e x).2 + (b i : ZMod k)) = 0) := fun x ↦ by
    let P0 := ∏ i : Fin g, ((a i : ZMod (m * k)) * x + (b i : ZMod (m * k)))
    have h0 : P0 = 0 ↔ ((RingHom.fst _ _).comp e.toRingHom) P0 = 0 ∧
        ((RingHom.snd _ _).comp e.toRingHom) P0 = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ e.injective (by rw [map_zero]; exact Prod.ext h1 h2)⟩
    simpa [P0, e, map_prod] using h0
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa [hiff x] using hx)
    (fun _ _ _ _ h ↦ e.injective h) fun ⟨y, z⟩ hyz ↦ ⟨e.symm (y, z), ?_, e.apply_symm_apply _⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
  rwa [hiff, e.apply_symm_apply]

/-- Factorization $E^*(a, b) = (\prod_{i=0}^{g-1} b_i) E(a, b)$. -/
theorem primeLinearFormDiscriminant_eq_prod_mul (g : ℕ) (a b : Fin g → ℤ) :
    primeLinearFormDiscriminant g a b = (∏ i : Fin g, b i) * linearFormDiscriminant g a b := by
  rw [primeLinearFormDiscriminant_def, linearFormDiscriminant_def, Finset.prod_mul_distrib]; ring

/-- Nonvanishing criterion $E^*(a, b) \ne 0 \iff (\forall i, b_i \ne 0) \land E(a, b) \ne 0$. -/
theorem primeLinearFormDiscriminant_ne_zero_iff (g : ℕ) (a b : Fin g → ℤ) :
    primeLinearFormDiscriminant g a b ≠ 0 ↔ (∀ i, b i ≠ 0) ∧ linearFormDiscriminant g a b ≠ 0 := by
  rw [primeLinearFormDiscriminant_eq_prod_mul, mul_ne_zero_iff, Finset.prod_ne_zero_iff]; simp

/-- Absolute-value specialization $|E_{h_0,\dots,h_{g-1}}| = |E(h, 1)|$. -/
theorem natAbs_shiftDiscriminant_eq (g : ℕ) (h : Fin g → ℤ) :
    (shiftDiscriminant g h).natAbs = (linearFormDiscriminant g h (fun _ ↦ 1)).natAbs := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_natAbs, Int.natCast_natAbs, shiftDiscriminant_def, linearFormDiscriminant_def,
    abs_mul, abs_mul]; congr 1
  rw [Finset.abs_prod, Finset.abs_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [mul_one, mul_one, abs_sub_comm]

/-- Nonvanishing of `Int.shiftDiscriminant` for strictly increasing positive shifts. -/
theorem shiftDiscriminant_ne_zero_of_strictMono {g : ℕ} {h : Fin g → ℤ} (hmono : StrictMono h)
    (hpos : ∀ i : Fin g, 0 < h i) : shiftDiscriminant g h ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne')
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ sub_ne_zero.mpr (hmono p.2).ne')

private lemma prod_subtype_lt_sub_eq_prod_ite {n : ℕ} (a b : Fin n → ℤ) :
    (∏ p : {p : Fin n × Fin n // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)) =
      ∏ r : Fin n, ∏ s : Fin n, if r < s then a r * b s - a s * b r else 1 := by
  rw [show (∏ p : {p : Fin n × Fin n // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        (a p.1 * b p.2 - a p.2 * b p.1) by
      simpa using (Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (fun _ ↦ by simp) fun p ↦ a p.1 * b p.2 - a p.2 * b p.1).symm,
    Finset.prod_filter, Fintype.prod_prod_type]

/-- Augmentation identity $E((1, a), (0, b)) = E^*(a, b)$. -/
theorem linearFormDiscriminant_cons_one_zero (g : ℕ) (a b : Fin g → ℤ) :
    linearFormDiscriminant (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) =
      primeLinearFormDiscriminant g a b := by
  rw [linearFormDiscriminant_def, primeLinearFormDiscriminant_def, Fin.prod_univ_succ,
    Fin.cons_zero, one_mul]; simp only [Fin.cons_succ]
  rw [prod_subtype_lt_sub_eq_prod_ite, prod_subtype_lt_sub_eq_prod_ite, Fin.prod_univ_succ]
  have h0 : (∏ s : Fin (g + 1), if (0 : Fin (g + 1)) < s then
      (Fin.cons 1 a : Fin (g + 1) → ℤ) 0 * (Fin.cons 0 b : Fin (g + 1) → ℤ) s -
        (Fin.cons 1 a : Fin (g + 1) → ℤ) s * (Fin.cons 0 b : Fin (g + 1) → ℤ) 0
      else 1) = ∏ j : Fin g, b j := by rw [Fin.prod_univ_succ]; simp [Fin.succ_pos]
  have hsucc : (∏ i : Fin g, ∏ s : Fin (g + 1), if i.succ < s then
      (Fin.cons 1 a : Fin (g + 1) → ℤ) i.succ * (Fin.cons 0 b : Fin (g + 1) → ℤ) s -
        (Fin.cons 1 a : Fin (g + 1) → ℤ) s * (Fin.cons 0 b : Fin (g + 1) → ℤ) i.succ
      else 1) = ∏ r : Fin g, ∏ s : Fin g, if r < s then a r * b s - a s * b r else 1 :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [Fin.prod_univ_succ]; simp [Fin.succ_lt_succ_iff]
  rw [h0, hsucc, Finset.prod_mul_distrib]; ring

/-- Augmentation identity $\rho_{(1, a), (0, b)}(m) = \rho^*(m)$. -/
theorem linearFormSolutionCount_cons_one_zero (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) :
    linearFormSolutionCount (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) m =
      primeLinearFormSolutionCount g a b m := by
  rw [linearFormSolutionCount_def, primeLinearFormSolutionCount_def]; congr 2; ext n
  rw [Fin.prod_univ_succ]; simp

/-- Augmentation identity $\mathfrak{S}_0((1, a), (0, b)) = \mathfrak{S}_0^*(a, b)$. -/
theorem singularEulerFactor_cons_one_zero (g : ℕ) (a b : Fin g → ℤ) :
    singularEulerFactor (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) = primeSingularEulerFactor g a b := by
  rw [singularEulerFactor_def, primeSingularEulerFactor_def, linearFormDiscriminant_cons_one_zero]
  split_ifs; · rfl
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [linearFormSolutionCount_cons_one_zero, Nat.cast_add, Nat.cast_one]

end Int

namespace Nat

/-- Telescoping evaluation $\prod_{n=2}^M (1 - 1 / n^2) = \frac{M + 1}{2 M}$ for $M \ge 1$. -/
theorem prod_Ioc_one_sub_inv_sq {M : ℕ} (hM : 1 ≤ M) :
    (∏ n ∈ Finset.Ioc 1 M, (1 - 1 / (n : ℝ) ^ 2)) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ioc_succ_top (by omega), ih]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring

/-- Harmonic lower bound $\log(z + 1) \le \sum_{m=1}^z m^{-1}$ for every $z \in \mathbb{N}$. -/
theorem log_one_add_le_sum_Icc_inv (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 z, (m : ℝ)⁻¹ := by
  simpa [harmonic_eq_sum_Icc] using log_add_one_le_harmonic z

end Nat

private lemma one_sub_inv_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 1 - 1 / (↑p : ℝ) :=
  sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast lt_of_lt_of_le one_lt_two hp))

namespace Finset
private lemma one_sub_inv_sq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 - 1 / (↑n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) < ↑n := by exact_mod_cast lt_of_lt_of_le one_lt_two hn
  linarith [(div_lt_one (by positivity)).mpr (by nlinarith : (1 : ℝ) < (↑n : ℝ) ^ 2)]

/-- Lower bound $\frac{1}{2} \le \prod_{p \in S} (1 - 1 / p^2)$ for integers $\ge 2$. -/
theorem one_div_two_le_prod_one_sub_inv_sq {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  let M : ℕ := S.sup id + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hsub : S ⊆ Finset.Ioc 1 M := fun p hp ↦ Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le one_lt_two
    (hS p hp), Nat.le_succ_of_le (Finset.le_sup (f := id) hp)⟩
  refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    (fun n hn ↦ (one_sub_inv_sq_pos (Finset.mem_Ioc.mp hn).1).le)
    fun n _ _ ↦ sub_le_self 1 (by positivity))
  rw [Nat.prod_Ioc_one_sub_inv_sq hM, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [show (0 : ℝ) < (M : ℝ) by exact_mod_cast hM]

/-- Upper bound $\prod_{p \in S} (1 - 1 / p^2)^{-1} \le 2$ for integers $\ge 2$. -/
theorem prod_inv_one_sub_inv_sq_le_two {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹) ≤ 2 := by
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_le_iff₀
    (Finset.prod_pos fun p hp ↦ one_sub_inv_sq_pos (hS p hp))]
  linarith [one_div_two_le_prod_one_sub_inv_sq hS]

/-- Euler-factor bound $\prod_{p \in S} (1 - 1 / p)^{-g} \le 2^g \prod_{p \in S} (1 + 1 / p)^g$. -/
theorem prod_one_sub_inv_zpow_neg_le {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (g : ℕ) :
    (∏ p ∈ S, ((1 : ℝ) - 1 / ↑p) ^ (-↑g : ℤ)) ≤ (2 : ℝ) ^ g * ∏ p ∈ S, ((1 : ℝ) + 1 / ↑p) ^ g := by
  rw [show (∏ p ∈ S, ((1 : ℝ) - 1 / ↑p) ^ (-↑g : ℤ)) =
      ((∏ p ∈ S, (1 - 1 / (↑p : ℝ) ^ 2)⁻¹) ^ g) * ∏ p ∈ S, ((1 : ℝ) + 1 / ↑p) ^ g by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hsub := (one_sub_inv_pos (hS p hp)).ne'; have hsq := (one_sub_inv_sq_pos (hS p hp)).ne'
    rw [zpow_neg, zpow_natCast, ← inv_pow, show (1 - 1 / (↑p : ℝ))⁻¹ =
      (1 - 1 / (↑p : ℝ) ^ 2)⁻¹ * (1 + 1 / (↑p : ℝ)) by
        rw [inv_eq_one_div, inv_eq_one_div, div_mul_eq_mul_div, div_eq_div_iff hsub hsq]; ring,
      mul_pow]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦
    inv_nonneg.mpr (one_sub_inv_sq_pos (hS p hp)).le) (prod_inv_one_sub_inv_sq_le_two hS) g)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Smooth reciprocal sum in $[1, z]$ bounded by $\prod_{p \in S} (1 - p^{-1})^{-1}$. -/
theorem sum_inv_primeFactors_subset_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ S), (u : ℝ)⁻¹) ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  let F : (∀ p ∈ S, ℕ) → ℕ := fun f ↦ ∏ p ∈ S.attach, p.1 ^ f p.1 p.2
  have hsub : (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ S) ⊆
      (S.pi fun _ ↦ Finset.range (z + 1)).image F := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huIcc, huS⟩
    rcases Finset.mem_Icc.mp huIcc with ⟨hu1, huz⟩
    refine Finset.mem_image.mpr ⟨fun p _ ↦ u.factorization p, Finset.mem_pi.mpr fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (((Nat.lt_pow_self (hS p hp).one_lt).le.trans
        (Nat.le_of_dvd hu1 (Nat.ordProj_dvd u p))).trans huz)), ?_⟩
    dsimp [F]; rw [Finset.prod_attach S (fun p ↦ p ^ u.factorization p),
      ← Finset.prod_subset huS fun p _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]]
    exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans ?_)
  rw [show (∑ f ∈ S.pi fun _ ↦ Finset.range (z + 1), (F f : ℝ)⁻¹) =
      ∏ p ∈ S, ∑ e ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ e by
    rw [Finset.prod_sum]; exact Finset.sum_congr rfl fun f _ ↦ by
      dsimp [F]; rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow, inv_pow]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (hS p hp).one_lt)
  rw [geom_sum_eq hlt.ne, show (((p : ℝ)⁻¹) ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
    (1 - ((p : ℝ)⁻¹) ^ (z + 1)) / (1 - (p : ℝ)⁻¹) by
      rw [div_eq_div_iff (sub_ne_zero.mpr hlt.ne) (sub_ne_zero.mpr hlt.ne')]; ring,
    inv_eq_one_div (1 - (p : ℝ)⁻¹)]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (sub_nonneg.mpr hlt.le)

end Finset

namespace Int
private lemma one_sub_solutionCount_div_nonneg (g : ℕ) (a b : Fin g → ℤ) {p : ℕ} (hp : 0 < p) :
    0 ≤ 1 - ↑(linearFormSolutionCount g a b p) / (↑p : ℝ) :=
  sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp)).mpr (Nat.cast_le.mpr
    (by rw [linearFormSolutionCount_def]; exact (Finset.card_filter_le _ _).trans (by simp))))

private lemma one_sub_solutionCount_div_pos_iff (g : ℕ) (a b : Fin g → ℤ) {p : ℕ} (hp : 0 < p) :
    0 < 1 - ↑(linearFormSolutionCount g a b p) / (↑p : ℝ) ↔ linearFormSolutionCount g a b p < p :=
  by rw [sub_pos, div_lt_one (by exact_mod_cast hp)]; exact_mod_cast Iff.rfl

/-- Nonnegativity $\mathfrak{S}_0(a, b) \ge 0$ of `Int.singularEulerFactor`. -/
theorem singularEulerFactor_nonneg (g : ℕ) (a b : Fin g → ℤ) : 0 ≤ singularEulerFactor g a b := by
  rw [singularEulerFactor_def]; split_ifs; · exact le_rfl
  exact Finset.prod_nonneg fun p hp ↦ mul_nonneg
    (one_sub_solutionCount_div_nonneg g a b (Nat.prime_of_mem_primeFactors hp).pos)
    (zpow_pos (one_sub_inv_pos (Nat.prime_of_mem_primeFactors hp).two_le) _).le

/-- Positivity criterion for `Int.singularEulerFactor`. -/
theorem singularEulerFactor_pos_iff (g : ℕ) (a b : Fin g → ℤ) :
    0 < singularEulerFactor g a b ↔ linearFormDiscriminant g a b ≠ 0 ∧
      ∀ p ∈ (linearFormDiscriminant g a b).natAbs.primeFactors,
        linearFormSolutionCount g a b p < p := by
  rw [singularEulerFactor_def]; split_ifs with hE
  · exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (h.1 hE)⟩
  · refine ⟨fun hpos ↦ ⟨hE, fun p hp ↦ ?_⟩, fun ⟨_, hlt⟩ ↦ Finset.prod_pos fun p hp ↦ mul_pos
      ((one_sub_solutionCount_div_pos_iff g a b (Nat.prime_of_mem_primeFactors hp).pos).mpr
        (hlt p hp)) (zpow_pos (one_sub_inv_pos (Nat.prime_of_mem_primeFactors hp).two_le) _)⟩
    have hfac_ne := (Finset.prod_ne_zero_iff.mp hpos.ne') p hp
    exact (one_sub_solutionCount_div_pos_iff g a b (Nat.prime_of_mem_primeFactors hp).pos).mp
      (lt_of_le_of_ne (one_sub_solutionCount_div_nonneg g a b
        (Nat.prime_of_mem_primeFactors hp).pos) (left_ne_zero_of_mul hfac_ne).symm)

/-- Strict positivity of `Int.singularEulerFactor` when $E(a, b) \ne 0$ and $\rho(p) < p$. -/
theorem singularEulerFactor_pos {g : ℕ} {a b : Fin g → ℤ} (hE : linearFormDiscriminant g a b ≠ 0)
    (h : ∀ p ∈ (linearFormDiscriminant g a b).natAbs.primeFactors,
      linearFormSolutionCount g a b p < p) : 0 < singularEulerFactor g a b :=
  (singularEulerFactor_pos_iff g a b).mpr ⟨hE, h⟩

/-- Vanishing $\mathfrak{S}_0(a, b) = 0$ when a prime $p \mid |E(a, b)|$ has $\rho(p) = p$. -/
theorem singularEulerFactor_eq_zero_of_dvd {g : ℕ} {a b : Fin g → ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ (linearFormDiscriminant g a b).natAbs)
    (hsol : linearFormSolutionCount g a b p = p) : singularEulerFactor g a b = 0 := by
  rw [singularEulerFactor_def]; split_ifs with hE; · rfl
  refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Int.natAbs_ne_zero.mpr hE⟩) ?_
  rw [hsol, div_self (by exact_mod_cast hp.ne_zero), sub_self, zero_mul]

/-- Nonnegativity $\mathfrak{S}_0^*(a, b) \ge 0$ of `Int.primeSingularEulerFactor`. -/
theorem primeSingularEulerFactor_nonneg (g : ℕ) (a b : Fin g → ℤ) :
    0 ≤ primeSingularEulerFactor g a b :=
  singularEulerFactor_cons_one_zero g a b ▸ singularEulerFactor_nonneg (g + 1) _ _

/-- Positivity criterion for `Int.primeSingularEulerFactor`. -/
theorem primeSingularEulerFactor_pos_iff (g : ℕ) (a b : Fin g → ℤ) :
    0 < primeSingularEulerFactor g a b ↔ primeLinearFormDiscriminant g a b ≠ 0 ∧
      ∀ p ∈ (primeLinearFormDiscriminant g a b).natAbs.primeFactors,
        primeLinearFormSolutionCount g a b p < p := by
  rw [← singularEulerFactor_cons_one_zero, singularEulerFactor_pos_iff,
    linearFormDiscriminant_cons_one_zero]
  simp_rw [linearFormSolutionCount_cons_one_zero]

/-- Positivity of `Int.primeSingularEulerFactor` when $E^*(a, b) \ne 0$ and $\rho^*(p) < p$. -/
theorem primeSingularEulerFactor_pos {g : ℕ} {a b : Fin g → ℤ}
    (hE : primeLinearFormDiscriminant g a b ≠ 0) (h : ∀ p ∈
      (primeLinearFormDiscriminant g a b).natAbs.primeFactors,
        primeLinearFormSolutionCount g a b p < p) : 0 < primeSingularEulerFactor g a b :=
  (primeSingularEulerFactor_pos_iff g a b).mpr ⟨hE, h⟩

/-- Upper bound $\mathfrak{S}_0(a, b) \le \prod_{p \mid |E(a, b)|} (1 - 1 / p)^{-g}$. -/
theorem singularEulerFactor_le_prod_zpow_neg {g : ℕ} {a b : Fin g → ℤ}
    (hE : linearFormDiscriminant g a b ≠ 0) : singularEulerFactor g a b ≤
      ∏ p ∈ (linearFormDiscriminant g a b).natAbs.primeFactors, ((1 : ℝ) - 1 / ↑p) ^ (-↑g : ℤ) := by
  rw [singularEulerFactor_def, ite_eq_right_iff.mpr (hE · |>.elim)]
  refine Finset.prod_le_prod₀ (fun p hp ↦ mul_nonneg
    (one_sub_solutionCount_div_nonneg g a b (Nat.prime_of_mem_primeFactors hp).pos)
    (zpow_pos (one_sub_inv_pos (Nat.prime_of_mem_primeFactors hp).two_le) _).le) fun p hp ↦ ?_
  have hpos := zpow_pos (one_sub_inv_pos (Nat.prime_of_mem_primeFactors hp).two_le) (-↑g : ℤ)
  simpa using mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) hpos.le

/-- Upper bound $\mathfrak{S}_0(a, b) \le 2^g \prod_{p \mid |E(a, b)|} (1 + 1 / p)^g$. -/
theorem singularEulerFactor_le_two_pow_mul_prod_one_add_inv_pow {g : ℕ} {a b : Fin g → ℤ}
    (hE : linearFormDiscriminant g a b ≠ 0) :
    singularEulerFactor g a b ≤ (2 : ℝ) ^ g *
      ∏ p ∈ (linearFormDiscriminant g a b).natAbs.primeFactors, ((1 : ℝ) + 1 / ↑p) ^ g :=
  (singularEulerFactor_le_prod_zpow_neg hE).trans
    (Finset.prod_one_sub_inv_zpow_neg_le (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) g)

/-- Shift specialization $\mathfrak{S}_0(h, 1) \le 2^g \prod_{p \mid |E_h|} (1 + 1 / p)^g$. -/
theorem singularEulerFactor_shift_le {g : ℕ} {h : Fin g → ℤ} (hE : shiftDiscriminant g h ≠ 0) :
    singularEulerFactor g h (fun _ ↦ 1) ≤ (2 : ℝ) ^ g *
      ∏ p ∈ (shiftDiscriminant g h).natAbs.primeFactors, ((1 : ℝ) + 1 / ↑p) ^ g := by
  have hE' : linearFormDiscriminant g h (fun _ ↦ 1) ≠ 0 := by
    rwa [← Int.natAbs_ne_zero, ← natAbs_shiftDiscriminant_eq, Int.natAbs_ne_zero]
  rw [natAbs_shiftDiscriminant_eq]
  exact singularEulerFactor_le_two_pow_mul_prod_one_add_inv_pow hE'

/-- Integers $n \in [1, \lfloor y \rfloor_+]$ where every $a_i n + b_i$ is a positive prime. -/
noncomputable def linearFormsPrimeFinset (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q

/-- Definitional unfolding of `Int.linearFormsPrimeFinset`. -/
lemma linearFormsPrimeFinset_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    linearFormsPrimeFinset g a b y = (by classical exact (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦
      ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q)) := rfl

/-- Membership characterization for `Int.linearFormsPrimeFinset`. -/
@[simp, grind =] lemma mem_linearFormsPrimeFinset_iff {g : ℕ} {a b : Fin g → ℤ} {y : ℝ} {n : ℕ} :
    n ∈ linearFormsPrimeFinset g a b y ↔
      (1 ≤ n ∧ n ≤ ⌊y⌋₊) ∧ ∀ i : Fin g, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q := by
  rw [linearFormsPrimeFinset_def]; classical simp

/-- Integer-argument simultaneous prime count $\mathcal{N}(g, a, b; y)$. -/
noncomputable def linearFormsPrimeCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : ℕ :=
  (linearFormsPrimeFinset g a b y).card

/-- Definitional unfolding of `Int.linearFormsPrimeCount`. -/
lemma linearFormsPrimeCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    linearFormsPrimeCount g a b y = (linearFormsPrimeFinset g a b y).card := rfl

/-- Primes $p \in [1, \lfloor y \rfloor_+]$ where every $a_i p + b_i$ is a positive prime. -/
noncomputable def primeLinearFormsFinset (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦
    p.Prime ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑p + b i = ↑q)

/-- Definitional unfolding of `Int.primeLinearFormsFinset`. -/
lemma primeLinearFormsFinset_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    primeLinearFormsFinset g a b y = (by classical exact (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑p + b i = ↑q)) := rfl

/-- Membership characterization for `Int.primeLinearFormsFinset`. -/
@[simp, grind =] lemma mem_primeLinearFormsFinset_iff {g : ℕ} {a b : Fin g → ℤ} {y : ℝ} {p : ℕ} :
    p ∈ primeLinearFormsFinset g a b y ↔ (1 ≤ p ∧ p ≤ ⌊y⌋₊) ∧ p.Prime ∧
      ∀ i : Fin g, ∃ q : ℕ, q.Prime ∧ a i * ↑p + b i = ↑q := by
  rw [primeLinearFormsFinset_def]; classical simp

/-- Prime-argument simultaneous prime count $\mathcal{M}(g, a, b; y)$. -/
noncomputable def primeLinearFormsCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : ℕ :=
  (primeLinearFormsFinset g a b y).card

/-- Definitional unfolding of `Int.primeLinearFormsCount`. -/
lemma primeLinearFormsCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    primeLinearFormsCount g a b y = (primeLinearFormsFinset g a b y).card := rfl

/-- Unit-intercept prime-argument simultaneous prime count $\mathcal{M}(h; y)$. -/
noncomputable def primeShiftOneCount (g : ℕ) (h : Fin g → ℤ) (y : ℝ) : ℕ :=
  primeLinearFormsCount g h (fun _ ↦ 1) y

/-- Definitional unfolding of `Int.primeShiftOneCount`. -/
lemma primeShiftOneCount_def (g : ℕ) (h : Fin g → ℤ) (y : ℝ) :
    primeShiftOneCount g h y = primeLinearFormsCount g h (fun _ ↦ 1) y := rfl

/-- Interval congruence count $\mathcal{A}_{a,b}(y; m)$ on $[1, \lfloor y \rfloor_+]$. -/
noncomputable def linearFormsCongruenceCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- Definitional unfolding of `Int.linearFormsCongruenceCount`. -/
lemma linearFormsCongruenceCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (m : ℕ) :
    linearFormsCongruenceCount g a b y m =
      ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card :=
  rfl

/-- Sifted count $S(\mathcal{A}_{a,b}(y), P)$ on $[1, \lfloor y \rfloor_+]$. -/
noncomputable def linearFormsSiftedCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)).natAbs.gcd P = 1).card

/-- Definitional unfolding of `Int.linearFormsSiftedCount`. -/
lemma linearFormsSiftedCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ) :
    linearFormsSiftedCount g a b y P = ((Finset.Icc 1 ⌊y⌋₊).filter
      fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)).natAbs.gcd P = 1).card := rfl

/-- Reduction $\mathcal{M}(g, a, b; y) = \mathcal{N}(g + 1, (1, a), (0, b); y)$. -/
theorem primeLinearFormsCount_eq_linearFormsPrimeCount_cons (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    primeLinearFormsCount g a b y =
      linearFormsPrimeCount (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) y := by
  rw [primeLinearFormsCount_def, linearFormsPrimeCount_def]; congr 1; ext n
  rw [mem_primeLinearFormsFinset_iff, mem_linearFormsPrimeFinset_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, add_zero]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hn ↦ ⟨n, hn, rfl⟩, ?_⟩
  rintro ⟨q, hq, hnq⟩; exact Int.ofNat.inj hnq ▸ hq

/-- Unit-intercept reduction $\mathcal{M}(h; y) = \mathcal{N}(g + 1, (1, h), (0, 1); y)$. -/
theorem primeShiftOneCount_eq_linearFormsPrimeCount_cons (g : ℕ) (h : Fin g → ℤ) (y : ℝ) :
    primeShiftOneCount g h y = linearFormsPrimeCount (g + 1) (Fin.cons 1 h) (Fin.cons 0 1) y :=
  primeLinearFormsCount_eq_linearFormsPrimeCount_cons g h (fun _ ↦ 1) y

/-- At $g = 1$ with $h_0 = 1$, $\mathcal{M}((1); y) = \mathcal{N}(2, (1, 1), (0, 1); y)$. -/
theorem primeShiftOneCount_one_one_eq_linearFormsPrimeCount_two (y : ℝ) :
    primeShiftOneCount 1 (fun _ ↦ 1) y = linearFormsPrimeCount 2 (Fin.cons 1 1) (Fin.cons 0 1) y :=
  primeShiftOneCount_eq_linearFormsPrimeCount_cons 1 (fun _ ↦ 1) y

/-- Evaluation $\mathcal{M}((1); y) = 1$ if $y \ge 2$ and $0$ if $y < 2$. -/
theorem primeShiftOneCount_one_one_eq_ite (y : ℝ) :
    primeShiftOneCount 1 (fun _ ↦ 1) y = if 2 ≤ y then 1 else 0 := by
  classical
  rw [primeShiftOneCount_def, primeLinearFormsCount_def]; split_ifs with hy
  · rw [show primeLinearFormsFinset 1 (fun _ ↦ 1) (fun _ ↦ 1) y = {2} by
      ext p; rw [mem_primeLinearFormsFinset_iff, Fin.forall_fin_one, Finset.mem_singleton]
      simp only [one_mul]; refine ⟨fun ⟨_, hp, ⟨q, hq, hpq⟩⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨by omega,
        Nat.le_floor (by exact_mod_cast hy)⟩, Nat.prime_two, ⟨3, Nat.prime_three, by norm_num⟩⟩⟩
      have hqp : q = p + 1 := by exact_mod_cast hpq.symm
      subst hqp; rcases hp.eq_two_or_odd with rfl | hodd; · rfl
      have := (hq.dvd_iff_eq (by decide)).mp (by omega : 2 ∣ p + 1); have := hp.two_le; omega,
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
    rw [mem_primeLinearFormsFinset_iff] at hp
    have hp_le := hp.1.2; have hp2 := hp.2.1.two_le
    by_cases hy0 : 0 ≤ y
    · have : ⌊y⌋₊ < 2 := (Nat.floor_lt hy0).mpr (by exact_mod_cast not_le.mp hy)
      omega
    · have := Nat.floor_of_nonpos (not_le.mp hy0).le; omega

private lemma prod_emod_eq_zero_mod (g : ℕ) (a b : Fin g → ℤ) (m n : ℕ) :
    ((∏ i : Fin g, (a i * ↑(n % m) + b i)) % ↑m = 0) ↔
      ((∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0) := by
  simp only [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp

/-- Lower bound $(\lfloor y \rfloor_+ / m) \rho(m) \le \mathcal{A}_{a,b}(y; m)$ for $m \ge 1$. -/
theorem mul_linearFormSolutionCount_le_linearFormsCongruenceCount (g : ℕ) (a b : Fin g → ℤ)
    (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (⌊y⌋₊ / m) * linearFormSolutionCount g a b m ≤ linearFormsCongruenceCount g a b y m := by
  rw [linearFormsCongruenceCount_def, linearFormSolutionCount_def,
    ← Finset.card_range (⌊y⌋₊ / m), ← Finset.card_product]
  have hmod : ∀ q r, r < m → (q * m + if r = 0 then m else r) % m = r := fun q r hr ↦ by
    rcases eq_or_ne r 0 with rfl | hr0 <;> simp [*, Nat.mod_eq_of_lt hr]
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 * m + if p.2 = 0 then m else p.2)
    (fun ⟨q, r⟩ hqr ↦ ?_) fun ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq ↦ ?_
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Finset.mem_Icc] at hqr ⊢
    have hqm := (Nat.mul_le_mul_right m hqr.1).trans (Nat.div_mul_le_self ⌊y⌋₊ m)
    have hr_le : (if r = 0 then m else r) ≤ m := by split_ifs <;> omega
    have hr_pos : 1 ≤ (if r = 0 then m else r) := by split_ifs <;> omega
    refine ⟨⟨by omega, by nlinarith⟩, (prod_emod_eq_zero_mod g a b m _).mp ?_⟩
    rw [hmod q r hqr.2.1]; exact hqr.2.2
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h₁ h₂
    dsimp only at heq
    have hr : r₁ = r₂ := by rw [← hmod q₁ r₁ h₁.2.1, heq, hmod q₂ r₂ h₂.2.1]
    subst hr; exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel heq)) rfl

/-- Upper bound $\mathcal{A}_{a,b}(y; m) \le (\lfloor y \rfloor_+ / m + 1) \rho(m)$ ($m \ge 1$). -/
theorem linearFormsCongruenceCount_le_nat (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    linearFormsCongruenceCount g a b y m ≤ (⌊y⌋₊ / m + 1) * linearFormSolutionCount g a b m := by
  rw [linearFormsCongruenceCount_def, linearFormSolutionCount_def,
    ← Finset.card_range (⌊y⌋₊ / m + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n / m, n % m)) (fun n hn ↦ ?_)
    fun n₁ _ n₂ _ h ↦ ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_range] at hn ⊢
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), Nat.mod_lt n hm,
      (prod_emod_eq_zero_mod g a b m n).mpr hn.2⟩
  · rw [Prod.mk.injEq] at h; rw [← Nat.div_add_mod n₁ m, h.1, h.2, Nat.div_add_mod n₂ m]

/-- Discrepancy bound $|\mathcal{A}_{a,b}(y; m) - (y / m) \rho(m)| \le \rho(m)$ ($y \ge 0$). -/
theorem abs_linearFormsCongruenceCount_sub_le (g : ℕ) (a b : Fin g → ℤ) {y : ℝ} (hy : 0 ≤ y)
    {m : ℕ} (hm : 1 ≤ m) : |(linearFormsCongruenceCount g a b y m : ℝ) -
      (y / (m : ℝ)) * (linearFormSolutionCount g a b m : ℝ)| ≤ linearFormSolutionCount g a b m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow : ((⌊y⌋₊ / m : ℕ) : ℝ) * linearFormSolutionCount g a b m ≤
      linearFormsCongruenceCount g a b y m := by
    exact_mod_cast mul_linearFormSolutionCount_le_linearFormsCongruenceCount g a b y hm
  have hhigh : (linearFormsCongruenceCount g a b y m : ℝ) ≤
      (((⌊y⌋₊ / m : ℕ) : ℝ) + 1) * linearFormSolutionCount g a b m := by
    exact_mod_cast linearFormsCongruenceCount_le_nat g a b y hm
  have hy_low : ((⌊y⌋₊ / m : ℕ) : ℝ) ≤ y / m := (le_div_iff₀ hm_pos).mpr <|
    (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ m : ((⌊y⌋₊ / m : ℕ) : ℝ) * m ≤ ⌊y⌋₊).trans
      (Nat.floor_le hy)
  have hy_high : y / m ≤ ((⌊y⌋₊ / m : ℕ) : ℝ) + 1 := (div_le_iff₀ hm_pos).mpr <| by
    have hle_m : (⌊y⌋₊ : ℝ) + 1 ≤ (((⌊y⌋₊ / m + 1) * m : ℕ) : ℝ) := by
      exact_mod_cast (by rw [add_mul, one_mul, mul_comm]; exact Nat.lt_mul_div_succ ⌊y⌋₊ hm)
    push_cast at hle_m; linarith [Nat.lt_floor_add_one y]
  have hnn : (0 : ℝ) ≤ linearFormSolutionCount g a b m := Nat.cast_nonneg _
  rw [abs_le]; constructor <;>
    linarith [mul_le_mul_of_nonneg_right hy_low hnn, mul_le_mul_of_nonneg_right hy_high hnn]

/-- Multiplicative local-density arithmetic function $\nu(d) = \rho(d) / d$ ($0$ at $d = 0$). -/
noncomputable def linearFormNu (g : ℕ) (a b : Fin g → ℤ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then (0 : ℝ) else ↑(linearFormSolutionCount g a b d) / ↑d
  map_zero' := rfl

/-- Evaluation of `Int.linearFormNu` at $d \in \mathbb{N}$. -/
@[simp, grind =] lemma linearFormNu_apply (g : ℕ) (a b : Fin g → ℤ) (d : ℕ) :
    linearFormNu g a b d =
      if d = 0 then (0 : ℝ) else ↑(linearFormSolutionCount g a b d) / ↑d := rfl

/-- At modulus $m = 1$, `Int.linearFormSolutionCount` equals $1$. -/
@[simp, grind =] lemma linearFormSolutionCount_one (g : ℕ) (a b : Fin g → ℤ) :
    linearFormSolutionCount g a b 1 = 1 := by simp [linearFormSolutionCount_def]

/-- Multiplicativity of `Int.linearFormNu` via the Chinese Remainder Theorem. -/
theorem isMultiplicative_linearFormNu (g : ℕ) (a b : Fin g → ℤ) :
    (linearFormNu g a b).IsMultiplicative := by
  refine ⟨by simp, fun {m k} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  simp only [linearFormNu_apply, hm0, hk0, mul_ne_zero hm0 hk0, ↓reduceIte,
    linearFormSolutionCount_mul_of_coprime g a b hcop, Nat.cast_mul]; field_simp

/-- Pushed-forward `BoundingSieve` for $g$ integer linear forms on $[1, \lfloor y \rfloor_+]$. -/
@[simps] noncomputable def linearFormsBoundingSieve (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) : BoundingSieve where
  support := (Finset.Icc 1 ⌊y⌋₊).image fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights m :=
    (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs = m).card : ℝ)
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := max y 0
  nu := linearFormNu g a b
  nu_mult := isMultiplicative_linearFormNu g a b
  nu_pos_of_prime p hp hpP := by
    simp only [linearFormNu_apply, hp.ne_zero, ↓reduceIte]
    exact div_pos (by exact_mod_cast hpos p hp hpP) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hpP := by
    simp only [linearFormNu_apply, hp.ne_zero, ↓reduceIte]
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hlt p hp hpP

private lemma sum_filter_image_card_eq (s : Finset ℕ) (F : ℕ → ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ m ∈ (s.image F).filter Q, ((s.filter fun n ↦ F n = m).card : ℝ) =
      ((s.filter fun n ↦ Q (F n)).card : ℝ) := by
  let A : Finset ℕ := s.filter fun n ↦ Q (F n)
  rw [Finset.card_eq_sum_card_image F A, Nat.cast_sum, show (s.image F).filter Q = A.image F by
    ext m; simp only [A, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨n, hn, hFn⟩, hQ⟩ ↦ ⟨n, ⟨hn, hFn ▸ hQ⟩, hFn⟩,
      fun ⟨n, ⟨hn, hQ⟩, hFn⟩ ↦ ⟨⟨n, hn, hFn⟩, hFn ▸ hQ⟩⟩]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n₀, hn₀, hFn₀⟩ := Finset.mem_image.mp hm
  have hQ₀ : Q (F n₀) := (Finset.mem_filter.mp hn₀).2
  congr 1; congr 1; ext n; simp only [A, Finset.mem_filter]
  exact ⟨fun ⟨hn, hFn⟩ ↦ ⟨⟨hn, hFn ▸ hFn₀ ▸ hQ₀⟩, hFn⟩, fun ⟨⟨hn, _⟩, hFn⟩ ↦ ⟨hn, hFn⟩⟩

/-- Sifted sum of `Int.linearFormsBoundingSieve` equals `Int.linearFormsSiftedCount`. -/
@[simp, grind =]
theorem linearFormsBoundingSieve_siftedSum (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).siftedSum =
      (linearFormsSiftedCount g a b y P : ℝ) := by
  rw [BoundingSieve.siftedSum_eq_finset_siftedSum, Finset.siftedSum_def,
    linearFormsBoundingSieve_support, linearFormsBoundingSieve_prodPrimes,
    linearFormsSiftedCount_def]
  simp_rw [linearFormsBoundingSieve_weights]; rw [sum_filter_image_card_eq]
  congr 2; ext n; simp [Nat.gcd_comm]

/-- Level-$d$ multiple sum of `Int.linearFormsBoundingSieve` equals congruence count. -/
@[grind =] theorem linearFormsBoundingSieve_multSum (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) (d : ℕ) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).multSum d =
      (linearFormsCongruenceCount g a b y d : ℝ) := by
  rw [BoundingSieve.multSum, ← Finset.sum_filter, linearFormsBoundingSieve_support,
    linearFormsCongruenceCount_def]
  simp_rw [linearFormsBoundingSieve_weights]; rw [sum_filter_image_card_eq]
  congr 2; ext n; simp [Int.natCast_dvd]

/-- Level-$d$ remainder bound $|R_d| \le \rho(d)$ for `Int.linearFormsBoundingSieve` ($d \ge 1$). -/
theorem abs_linearFormsBoundingSieve_rem_le (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {d : ℕ} (hd : 1 ≤ d) :
    |(linearFormsBoundingSieve g a b y P hP hpos hlt).rem d| ≤
      (linearFormSolutionCount g a b d : ℝ) := by
  rw [BoundingSieve.rem, linearFormsBoundingSieve_multSum]
  simp only [linearFormsBoundingSieve, linearFormNu_apply, show d ≠ 0 by omega, ↓reduceIte]
  rw [show linearFormsCongruenceCount g a b y d = linearFormsCongruenceCount g a b (max y 0) d by
      rw [linearFormsCongruenceCount_def, linearFormsCongruenceCount_def]; by_cases hy : 0 ≤ y
      · rw [max_eq_left hy]
      · rw [max_eq_right (not_le.mp hy).le, Nat.floor_of_nonpos (not_le.mp hy).le, Nat.floor_zero],
    show ((linearFormSolutionCount g a b d : ℝ) / (d : ℝ)) * max y 0 =
      (max y 0 / (d : ℝ)) * (linearFormSolutionCount g a b d : ℝ) by ring]
  exact abs_linearFormsCongruenceCount_sub_le g a b (le_max_right y 0) hd

/-- Pointwise Selberg $\Lambda^2$-sieve upper bound for linear forms when $w(1) = 1$. -/
theorem linearFormsSiftedCount_le_sum_sq_sum_divisors (g : ℕ) (a b : Fin g → ℤ) (y : ℝ)
    (P : ℕ) {w : ℕ → ℝ} (hw : w 1 = 1) :
    (linearFormsSiftedCount g a b y P : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (∑ d ∈ ((∏ i : Fin g, (a i * (n : ℤ) + b i)).natAbs.gcd P).divisors, w d) ^ 2 := by
  rw [linearFormsSiftedCount_def, ← Finset.sum_boole]
  exact Finset.sum_le_sum fun n _ ↦ Nat.ite_one_zero_le_sq_sum_divisors hw _

private lemma nat_prime_dvd_natAbs_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ (∏ i ∈ s, f i).natAbs) : ∃ i ∈ s, p ∣ (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp [hp.not_dvd_one] at hdvd
  | cons a t _ ih =>
    rw [Finset.prod_cons, Int.natAbs_mul] at hdvd
    exact (hp.dvd_mul.mp hdvd).elim (⟨a, Finset.mem_cons_self a t, ·⟩)
      fun h ↦ let ⟨b, hb, hbp⟩ := ih h; ⟨b, Finset.mem_cons_of_mem hb, hbp⟩

/-- Sifting reduction $\mathcal{N}(g, a, b; y) \le z + S(\mathcal{A}_{a,b}(y), P(z))$. -/
theorem linearFormsPrimeCount_le_add_siftedCount (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, 1 ≤ a i) (hb : ∀ i : Fin g, 0 ≤ b i) (y : ℝ) (z : ℕ) :
    linearFormsPrimeCount g a b y ≤ z + linearFormsSiftedCount g a b y (primorial z) := by
  classical
  refine (Finset.card_le_card (t := Finset.Icc 1 z ∪ (Finset.Icc 1 ⌊y⌋₊).filter
      fun n : ℕ ↦ (∏ i : Fin g, (a i * (n : ℤ) + b i)).natAbs.gcd (primorial z) = 1)
    fun n hn ↦ ?_).trans ((Finset.card_union_le _ _).trans (by simp [linearFormsSiftedCount_def]))
  rw [mem_linearFormsPrimeFinset_iff] at hn; simp only [Finset.mem_union, Finset.mem_Icc,
    Finset.mem_filter]
  by_cases hnz : n ≤ z; · exact Or.inl ⟨hn.1.1, hnz⟩
  refine Or.inr ⟨hn.1, Nat.coprime_of_dvd fun p hp hdvd_abs hdvd_prim ↦ ?_⟩
  obtain ⟨i, _, hi_dvd⟩ := nat_prime_dvd_natAbs_prod hp hdvd_abs
  obtain ⟨q, hq, hqi⟩ := hn.2 i; rw [hqi, Int.natAbs_natCast] at hi_dvd
  have hp_eq_q : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hi_dvd).symm
  have hn_le_q : (n : ℤ) ≤ (q : ℤ) := by have := ha i; have := hb i; nlinarith
  exact hnz ((Int.ofNat_le.mp hn_le_q).trans (hp_eq_q ▸ hp.dvd_primorial_iff.mp hdvd_prim))

/-- Sifting-product reduction $\mathcal{N}(g, a, b; y) \le g z + S(\mathcal{A}_{a,b}(y), P)$. -/
theorem linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, a i ≠ 0) (y : ℝ) {z P : ℕ} (hP : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ z) :
    linearFormsPrimeCount g a b y ≤ g * z + linearFormsSiftedCount g a b y P := by
  classical
  let B := (linearFormsPrimeFinset g a b y).filter
    fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs.gcd P ≠ 1
  refine (Finset.card_le_card (t := B ∪ (Finset.Icc 1 ⌊y⌋₊).filter
      (fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs.gcd P = 1)) fun n hn ↦ ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  · simp only [B, Finset.mem_union, Finset.mem_filter]
    exact if h : (∏ i, (a i * ↑n + b i)).natAbs.gcd P = 1
      then Or.inr ⟨Finset.mem_Icc.mpr (mem_linearFormsPrimeFinset_iff.mp hn).1, h⟩
      else Or.inl ⟨hn, h⟩
  · refine (Finset.card_le_card (t := Finset.univ.biUnion fun i : Fin g ↦
        (linearFormsPrimeFinset g a b y).filter (fun n : ℕ ↦ (a i * ↑n + b i).natAbs ∈
          Finset.Icc 1 z)) fun n hn ↦ ?_).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum
        (g := fun _ ↦ z) fun i _ ↦ ?_).trans (by simp)))
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (Finset.mem_filter.mp hn).2
      obtain ⟨i, _, hi⟩ := nat_prime_dvd_natAbs_prod hp (hp_dvd.trans (Nat.gcd_dvd_left _ _))
      obtain ⟨q, hq, hqi⟩ := (mem_linearFormsPrimeFinset_iff.mp (Finset.mem_filter.mp hn).1).2 i
      have hpq := ((hq.dvd_iff_eq hp.ne_one).mp (by rwa [hqi, Int.natAbs_natCast] at hi)).symm
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn).1, Finset.mem_Icc.mpr ?_⟩⟩
      rw [hqi, Int.natAbs_natCast, ← hpq]
      exact ⟨hp.pos, hP p hp (hp_dvd.trans (Nat.gcd_dvd_right _ _))⟩
    · refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 z)
        (fun n : ℕ ↦ (a i * ↑n + b i).natAbs)
        (fun n hn ↦ (Finset.mem_filter.mp hn).2) fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).trans
        (by simp : (Finset.Icc 1 z).card ≤ z)
      obtain ⟨q₁, _, hq₁⟩ := (mem_linearFormsPrimeFinset_iff.mp (Finset.mem_filter.mp hn₁).1).2 i
      obtain ⟨q₂, _, hq₂⟩ := (mem_linearFormsPrimeFinset_iff.mp (Finset.mem_filter.mp hn₂).1).2 i
      dsimp only at heq; rw [hq₁, hq₂, Int.natAbs_natCast, Int.natAbs_natCast] at heq; subst heq
      exact Int.ofNat_inj.mp (mul_left_cancel₀ (ha i) (by linarith))

/-- Primorial reduction $\mathcal{N}(g, a, b; y) \le g z + S(\mathcal{A}_{a,b}(y), P(z))$. -/
theorem linearFormsPrimeCount_le_mul_add_siftedCount (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, a i ≠ 0) (y : ℝ) (z : ℕ) :
    linearFormsPrimeCount g a b y ≤ g * z + linearFormsSiftedCount g a b y (primorial z) :=
  linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le g ha y
    fun _ hp hdvd ↦ hp.dvd_primorial_iff.mp hdvd

/-- Prime-argument sifting reduction $\mathcal{M}(g, a, b; y) \le z + S(\dots)$ ($a_i \ge 1$). -/
theorem primeLinearFormsCount_le_add_siftedCount (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, 1 ≤ a i) (hb : ∀ i : Fin g, 0 ≤ b i) (y : ℝ) (z : ℕ) :
    primeLinearFormsCount g a b y ≤
      z + linearFormsSiftedCount (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) y (primorial z) := by
  rw [primeLinearFormsCount_eq_linearFormsPrimeCount_cons]
  exact linearFormsPrimeCount_le_add_siftedCount (g + 1)
    (Fin.forall_fin_succ.mpr ⟨le_rfl, ha⟩) (Fin.forall_fin_succ.mpr ⟨le_rfl, hb⟩) y z

/-- Unit-intercept sifting reduction $\mathcal{M}(h; y) \le z + S(\dots)$ ($h_i \ge 1$). -/
theorem primeShiftOneCount_le_add_siftedCount (g : ℕ) {h : Fin g → ℤ}
    (hh : ∀ i : Fin g, 1 ≤ h i) (y : ℝ) (z : ℕ) :
    primeShiftOneCount g h y ≤
      z + linearFormsSiftedCount (g + 1) (Fin.cons 1 h) (Fin.cons 0 (fun _ ↦ 1)) y (primorial z) :=
  primeLinearFormsCount_le_add_siftedCount g hh (fun _ ↦ zero_le_one) y z

/-- Unconditional Selberg $\Lambda^2$-sieve upper bound for $g$ integer linear forms ($z \ge 1$). -/
theorem linearFormsSiftedCount_le_div_selbergSum_add (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {z : ℕ} (hz : 1 ≤ z) :
    (linearFormsSiftedCount g a b y P : ℝ) ≤
      max y 0 / (linearFormsBoundingSieve g a b y P hP hpos hlt).selbergSum z +
        ∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          (linearFormSolutionCount g a b (d₁.lcm d₂) : ℝ) := by
  have hmain := (linearFormsBoundingSieve g a b y P hP hpos hlt).siftedSum_le_div_selbergSum_add hz
  rw [linearFormsBoundingSieve_siftedSum, linearFormsBoundingSieve_prodPrimes,
    linearFormsBoundingSieve_totalMass] at hmain
  exact hmain.trans (add_le_add_right (Finset.sum_le_sum fun d₁ hd₁ ↦
    Finset.sum_le_sum fun d₂ hd₂ ↦ abs_linearFormsBoundingSieve_rem_le g a b y P hP hpos hlt
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero (Nat.lcm_dvd
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1))))) _)

/-- Unique congruence solution $\rho(m) = 1$ for $q n + a \equiv 0 \pmod m$ when $\gcd(m,q)=1$. -/
theorem linearFormSolutionCount_one_eq_one_of_coprime {q m : ℕ} (hm : 1 ≤ m)
    (hcop : m.Coprime q) (a : ℤ) :
    linearFormSolutionCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) m = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime q hcop.symm
  have hu : (u : ZMod m) = (q : ZMod m) := ZMod.coe_unitOfCoprime q hcop.symm
  rw [show (Finset.univ.filter
      fun x : ZMod m ↦ ∏ i : Fin 1, (((q : ℤ) : ZMod m) * x + (a : ZMod m)) = 0) =
      {-(↑u⁻¹ * (a : ZMod m))} by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_one,
      Int.cast_natCast, Finset.mem_singleton, ← hu]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ by rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul,
      neg_add_cancel]⟩
    have hmul : (↑u⁻¹ : ZMod m) * ((u : ZMod m) * x + (a : ZMod m)) = 0 := by rw [hx, mul_zero]
    rwa [mul_add, ← mul_assoc, Units.inv_mul, one_mul, add_eq_zero_iff_eq_neg] at hmul,
    Finset.card_singleton]

private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / ↑p)⁻¹) = ↑q / ↑q.totient := by
  have htot : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / ↑p) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_eq_div_iff
    (right_ne_zero_of_mul (htot ▸ htot_pos.ne')) htot_pos.ne', htot, one_mul, mul_comm]

/-- Evaluation $\mathfrak{S}_0((q), (a)) = q / \varphi(q)$ for $q \ge 1$ and $\gcd(|a|, q) = 1$. -/
theorem singularEulerFactor_one_eq_div_totient {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : a.natAbs.Coprime q) :
    singularEulerFactor 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) = (q : ℝ) / (q.totient : ℝ) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hdisc : linearFormDiscriminant 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) = (q : ℤ) := by
    have : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun ⟨_, hp⟩ ↦ by omega⟩
    simp [linearFormDiscriminant_def]
  rw [singularEulerFactor_def, hdisc, ite_eq_right_iff.mpr (hq0 · |>.elim), Int.natAbs_natCast,
    Nat.cast_one, ← prod_primeFactors_inv_one_sub_inv_eq_div_totient hq]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp; have hpq := Nat.dvd_of_mem_primeFactors hp
  have hsol : linearFormSolutionCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) p = 0 := by
    rw [linearFormSolutionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ hmod; rw [Fin.prod_univ_one] at hmod
    exact hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp
      ((Int.dvd_add_right (_root_.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpq) (n : ℤ))).mp
        (Int.dvd_of_emod_eq_zero hmod))) hpq)
  rw [hsol]; simp

/-- Single-form sifting reduction $\mathcal{N}(1, (q), (a); y) \le z + S(\dots)$ ($q \ge 1$). -/
theorem linearFormsPrimeCount_one_le_add_siftedCount {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (y : ℝ) (z : ℕ) :
    linearFormsPrimeCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) y ≤
      z + linearFormsSiftedCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) y (primorial z) := by
  have ha : ∀ _ : Fin 1, (q : ℤ) ≠ 0 := fun _ ↦ by exact_mod_cast Nat.ne_of_gt hq
  simpa using linearFormsPrimeCount_le_mul_add_siftedCount 1 ha y z

/-- Harmonic lower bound $\log(z + 1) \le \frac{q}{\varphi(q)} S(z)$ for a single linear form. -/
theorem log_add_one_le_div_totient_mul_selbergSum {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (y : ℝ) {P : ℕ}
    (hP : Squarefree P) (hcop_P : P.Coprime q)
    (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p < p)
    {z : ℕ} (hPz : ∀ p, p.Prime → p ≤ z → ¬ p ∣ q → p ∣ P) :
    Real.log ((z : ℝ) + 1) ≤ ((q : ℝ) / (q.totient : ℝ)) *
      (linearFormsBoundingSieve 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P hP hpos hlt).selbergSum z := by
  classical
  let s := linearFormsBoundingSieve 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) y P hP hpos hlt
  refine (Nat.log_one_add_le_sum_Icc_inv z).trans ?_
  let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ q.primeFactors, p
  have hL_mem : ∀ m ∈ Finset.Icc 1 z, L m ∈ P.divisors.filter (· ≤ z) ∧ L m ∣ m ∧
      (m / L m).primeFactors ⊆ q.primeFactors ∪ (L m).primeFactors := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmz⟩
    have hLm : L m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
      (Nat.prod_primeFactors_dvd m)
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
      fun p hp ↦ ?_).trans (Nat.prod_primeFactors_dvd P), hP.ne_zero⟩,
      (Nat.le_of_dvd hm1 hLm).trans hmz⟩, hLm, fun p hp ↦ ?_⟩
    · rcases Finset.mem_sdiff.mp hp with ⟨hpm, hpq⟩; have hp' := Nat.prime_of_mem_primeFactors hpm
      exact Nat.mem_primeFactors.mpr ⟨hp', hPz p hp' ((Nat.le_of_dvd hm1
        (Nat.dvd_of_mem_primeFactors hpm)).trans hmz) fun hd ↦ hpq
          (Nat.mem_primeFactors.mpr ⟨hp', hd, by omega⟩), hP.ne_zero⟩
    · have hpm := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm), by omega⟩
      exact if hpq : p ∈ q.primeFactors then Finset.mem_union_left _ hpq else
        Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hpm, hpq⟩),
          ne_zero_of_dvd_ne_zero (by omega) hLm⟩)
  rw [← Finset.sum_fiberwise_of_maps_to fun m hm ↦ (hL_mem m hm).1, s.selbergSum_def,
    linearFormsBoundingSieve_prodPrimes, Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1).ne'
  have hcop_lq := hcop_P.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)
  have hnu : ∀ d ≠ 0, d.Coprime q → s.nu d = (d : ℝ)⁻¹ := fun d hd0 hcd ↦ by
    rw [linearFormsBoundingSieve_nu, linearFormNu_apply, ite_eq_right_iff.mpr (hd0 · |>.elim),
      linearFormSolutionCount_one_eq_one_of_coprime (Nat.pos_of_ne_zero hd0) hcd a,
      Nat.cast_one, one_div]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := ((Finset.Icc 1 z).filter fun u : ℕ ↦
      u.primeFactors ⊆ q.primeFactors ∪ l.primeFactors).image (l * ·)) (fun m hm ↦ ?_)
    fun _ _ _ ↦ by positivity).trans ?_
  · rcases Finset.mem_filter.mp hm with ⟨hmIcc, hL_eq⟩
    rcases hL_mem m hmIcc with ⟨_, hLm, hu_pf⟩; rw [hL_eq] at hLm hu_pf
    have hm_mul : l * (m / l) = m := Nat.mul_div_cancel' hLm
    exact Finset.mem_image.mpr ⟨m / l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hm_mul; have := (Finset.mem_Icc.mp hmIcc).1; omega,
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl0)).trans
          (hm_mul.symm ▸ (Finset.mem_Icc.mp hmIcc).2)⟩, hu_pf⟩, hm_mul⟩
  rw [Finset.sum_image fun x _ x' _ hxx ↦ mul_left_cancel₀ hl0 hxx,
    Finset.sum_congr rfl fun u _ ↦ by push_cast; rw [mul_inv], ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_inv_primeFactors_subset_le (fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hpq | hpl <;> exact Nat.prime_of_mem_primeFactors ‹_›) z)
    (by positivity)).trans (le_of_eq ?_)
  have htot := prod_primeFactors_inv_one_sub_inv_eq_div_totient hq; simp only [one_div] at htot
  have hnu_p : (∏ p ∈ l.primeFactors, (1 - s.nu p)⁻¹) = ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hnu p (Nat.prime_of_mem_primeFactors hp).ne_zero
      (hcop_lq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))]
  rw [Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop_lq.symm),
    BoundingSieve.selbergTerms_apply, hnu l hl0 hcop_lq, htot, hnu_p]; ring

/-- Brun--Titchmarsh bound $\mathcal{N}(1, (q), (a); y) \le 8 \frac{q}{\varphi(q)} y / \log y$. -/
theorem linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log {q : ℕ} (hq : 1 ≤ q) (a : ℤ)
    {y : ℝ} (hy : 1 < y) : (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
      8 * ((q : ℝ) / q.totient) * (y / Real.log y) := by
  classical
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  let R := Real.exp (Real.log y / 4); let z := ⌊R⌋₊
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1.le)
  let S := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ q; let P := ∏ p ∈ S, p
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hr).2.1).mpr hne))
    fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
  have hcop_P : P.Coprime q := Nat.Coprime.prod_left fun p hp ↦
    ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hp).2.2
  have hsol_one : ∀ d ≠ 0, d ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) d = 1 :=
    fun d hd0 hdP ↦ linearFormSolutionCount_one_eq_one_of_coprime (Nat.pos_of_ne_zero hd0)
      (hcop_P.coprime_dvd_left hdP) a
  have hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p :=
    fun p hp hpP ↦ by rw [hsol_one p hp.ne_zero hpP]; exact zero_lt_one
  have hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p < p :=
    fun p hp hpP ↦ by rw [hsol_one p hp.ne_zero hpP]; exact hp.one_lt
  let s := linearFormsBoundingSieve 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P hP_sq hpos hlt
  have hsifted : (linearFormsSiftedCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P : ℝ) ≤
      y / s.selbergSum z + (z : ℝ) ^ 2 := by
    have hmain := linearFormsSiftedCount_le_div_selbergSum_add 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P
      hP_sq hpos hlt hz1
    rw [max_eq_left (zero_le_one.trans hy.le)] at hmain
    refine hmain.trans (add_le_add_right ?_ _)
    have hcard : ((P.divisors.filter (· ≤ z)).card : ℝ) ≤ z := by
      exact_mod_cast (Finset.card_le_card (t := Finset.Icc 1 z) fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩).trans
        (by simp)
    refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun d₂ hd₂ ↦ ?_).trans (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← sq]; gcongr)
    have hdvd := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1)
    rw [hsol_one _ (ne_zero_of_dvd_ne_zero hP_sq.ne_zero hdvd) hdvd, Nat.cast_one]
  have hharm : Real.log (Real.exp (Real.log y / 4)) ≤ ((q : ℝ) / q.totient) * s.selbergSum z :=
    (Real.log_lt_log (by positivity) (Nat.lt_floor_add_one R)).le.trans
      (log_add_one_le_div_totient_mul_selbergSum hq a y hP_sq hcop_P hpos hlt fun p hp hpz hpq ↦
        Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩,
          hp, hpq⟩))
  rw [Real.log_exp] at hharm
  have hS_pos : 0 < s.selbergSum z := zero_lt_one.trans_le (s.one_le_selbergSum hz1)
  have hmain_term : y / s.selbergSum z ≤ 4 * ((q : ℝ) / q.totient) * (y / Real.log y) := by
    rw [div_le_iff₀ hS_pos]
    calc y = (4 / Real.log y) * (y * (Real.log y / 4)) := by field_simp [hlog_pos.ne']
      _ ≤ (4 / Real.log y) * (y * (((q : ℝ) / q.totient) * s.selbergSum z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm (by positivity)) (by positivity)
      _ = 4 * ((q : ℝ) / q.totient) * (y / Real.log y) * s.selbergSum z := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hR_bound : (z : ℝ) + (z : ℝ) ^ 2 ≤ 4 * (y / Real.log y) := by
    have hkey' : (Real.log y / 2) * R ^ 2 ≤ y := calc
      (Real.log y / 2) * R ^ 2 ≤ Real.exp (Real.log y / 2) * R ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (Real.log y / 2)]) (by positivity)
      _ = y := by
        dsimp [R]; rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        exact Real.exp_log (by linarith)
    have hR2 : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * R ^ 2 := by
      nlinarith [Nat.floor_le (by positivity : 0 ≤ R), hR1]
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]; nlinarith [hR2, hkey', hlog_pos]
  have hcount : (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
      z + linearFormsSiftedCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P := by
    simpa only [one_mul, Nat.cast_add] using Nat.cast_le (α := ℝ).mpr
      (linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 1 (b := fun _ ↦ a)
        (fun _ ↦ by exact_mod_cast Nat.ne_of_gt hq) y fun p hp hpP ↦ by
          rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
            ((((Finset.mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr).symm ▸ hrS)).1).2)
  have hphi1 : 1 ≤ (q : ℝ) / q.totient :=
    (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr (by exact_mod_cast Nat.totient_le q)
  linarith [show 4 * (y / Real.log y) ≤ 4 * ((q : ℝ) / q.totient) * (y / Real.log y) by
    nlinarith [hphi1, show 0 ≤ y / Real.log y by positivity]]

/-- Brun--Titchmarsh inequality in singular-series form ($q \ge 1$, $\gcd(|a|, q) = 1$). -/
theorem linearFormsPrimeCount_one_le_mul_singularEulerFactor_mul_div_log {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (hcop : a.natAbs.Coprime q) {y : ℝ} (hy : 1 < y) :
    (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
      8 * singularEulerFactor 1 (fun _ ↦ ↑q) (fun _ ↦ a) * (y / Real.log y) := by
  rw [singularEulerFactor_one_eq_div_totient hq hcop]
  exact linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log hq a hy

end Int
