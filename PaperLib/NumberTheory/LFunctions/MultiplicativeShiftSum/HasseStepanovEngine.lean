module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Hasse-Derivative and Stepanov Auxiliary-Polynomial Character Sum Engine

Establishes from first principles under standard Lean axioms the general order-`d` Stepanov
auxiliary-polynomial bound for multiplicative character sums `∑ x : F, ψ (f.eval x)` over an
arbitrary finite field `F`, where `ψ : MulChar F ℂ` has order `d ≥ 2` and `f : Polynomial F` is
monic of positive degree and not a `q`-th power in `Polynomial F` for any prime divisor `q ∣ d`
(Stepanov 1969, Schmidt, Springer LNM 536, 1976, Ch. I, Lemma 2D and Theorem 2C, and Iwaniec and
Kowalski, AMS Colloq. Publ. 53, 2004, Sections 11.3–11.7).

Paired 1-to-1
(`\label{subsec:mss-hasse-stepanov-engine}`): `stepanovThreshold`, `stepanovCosetSet`,
`stepanovCosetConst`, `stepanovCharConst`, `stepanovCharConst_pos`, `eq_of_eval_X_pow_eq`,
`sum_eval_X_pow_mul_pow_ne_zero`, `abs_card_stepanovCosetSet_sub_div_le`,
`norm_sum_mulChar_eval_le_stepanov`, `norm_sum_mulChar_eval_le_stepanov_of_coprime`,
`exists_mulChar_orderOf_eq`, concrete `ZMod 5` and `ZMod 7` witnesses, and sharpness results.
-/

@[expose] public section

open Polynomial Finset
open scoped Matrix

namespace MultiplicativeShiftSum

/-! ### 1. Thresholds, Coset Level Sets, and Stepanov Constants -/

/-- Explicit field-size threshold `(4 * (d + 1) * (D + 2)) ^ 2` for the Stepanov method. -/
def stepanovThreshold (d D : ℕ) : ℕ := (4 * (d + 1) * (D + 2)) ^ 2

/-- Definitional unfolding of `stepanovThreshold`. -/
theorem stepanovThreshold_def (d D : ℕ) :
    stepanovThreshold d D = (4 * (d + 1) * (D + 2)) ^ 2 := rfl

@[simp] theorem stepanovThreshold_zero_zero : stepanovThreshold 0 0 = 64 := rfl

/-- `stepanovThreshold d D` is strictly positive for all `d, D : ℕ`. -/
theorem stepanovThreshold_pos (d D : ℕ) : 0 < stepanovThreshold d D := by
  rw [stepanovThreshold_def]
  positivity

/-- Concrete evaluation of `stepanovThreshold` at `(d, D) = (2, 1)`. -/
theorem stepanovThreshold_two_one : stepanovThreshold 2 1 = 1296 := rfl

/-- Concrete evaluation of `stepanovThreshold` at `(d, D) = (3, 2)`. -/
theorem stepanovThreshold_three_two : stepanovThreshold 3 2 = 4096 := rfl

/-- The coset fiber `{x ∈ R | f.eval x ≠ 0 ∧ (f.eval x) ^ E = ζ}` associated with `f`, `E`, `ζ`. -/
noncomputable def stepanovCosetSet {R : Type*} [CommRing R] [Fintype R]
    (f : Polynomial R) (E : ℕ) (ζ : R) : Finset R :=
  @Finset.filter R (fun x : R ↦ f.eval x ≠ 0 ∧ (f.eval x) ^ E = ζ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `stepanovCosetSet` via classical filtering on `Finset.univ`. -/
theorem stepanovCosetSet_def {R : Type*} [CommRing R] [Fintype R]
    (f : Polynomial R) (E : ℕ) (ζ : R) :
    stepanovCosetSet f E ζ = @Finset.filter R (fun x : R ↦ f.eval x ≠ 0 ∧ (f.eval x) ^ E = ζ)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `stepanovCosetSet`. -/
theorem mem_stepanovCosetSet {R : Type*} [CommRing R] [Fintype R]
    {f : Polynomial R} {E : ℕ} {ζ x : R} :
    x ∈ stepanovCosetSet f E ζ ↔ f.eval x ≠ 0 ∧ (f.eval x) ^ E = ζ := by
  rw [stepanovCosetSet_def]
  exact (@Finset.mem_filter R (fun y : R ↦ f.eval y ≠ 0 ∧ (f.eval y) ^ E = ζ)
    (Classical.decPred _) Finset.univ x).trans (and_iff_right (Finset.mem_univ x))

@[simp] theorem stepanovCosetSet_zero (R : Type*) [CommRing R] [Fintype R] (E : ℕ) (ζ : R) :
    stepanovCosetSet (0 : Polynomial R) E ζ = ∅ := by
  ext x
  simp [mem_stepanovCosetSet]

/-- Concrete witness for `stepanovCosetSet` over `ZMod 5` with `f = X ^ 2 + C 2`. -/
theorem mem_stepanovCosetSet_zmod5 :
    (2 : ZMod 5) ∈ stepanovCosetSet (X ^ 2 + C 2 : Polynomial (ZMod 5)) 1 (1 : ZMod 5) := by
  rw [mem_stepanovCosetSet]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  decide

/-- Concrete witness for `stepanovCosetSet` over `ZMod 7` with `f = X ^ 3 + C 2`. -/
theorem mem_stepanovCosetSet_zmod7 :
    (1 : ZMod 7) ∈ stepanovCosetSet (X ^ 3 + C 2 : Polynomial (ZMod 7)) 2 (2 : ZMod 7) := by
  rw [mem_stepanovCosetSet]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  decide

/-- Explicit constant bounding `|(stepanovCosetSet f E ζ).card - Q / d| / √Q`. -/
noncomputable def stepanovCosetConst (d D : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * (6 * ((d + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) + 4) + ((D + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `stepanovCosetConst`. -/
theorem stepanovCosetConst_def (d D : ℕ) :
    stepanovCosetConst d D =
      ((d + 1 : ℕ) : ℝ) * (6 * ((d + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) + 4) +
        ((D + 1 : ℕ) : ℝ) := rfl

@[simp] theorem stepanovCosetConst_zero_zero : stepanovCosetConst 0 0 = 11 := by
  norm_num [stepanovCosetConst_def]

/-- `stepanovCosetConst d D` is strictly positive for all `d, D : ℕ`. -/
theorem stepanovCosetConst_pos (d D : ℕ) : 0 < stepanovCosetConst d D := by
  rw [stepanovCosetConst_def]
  positivity

/-- Concrete evaluation of `stepanovCosetConst` at `(d, D) = (2, 1)`. -/
theorem stepanovCosetConst_two_one : stepanovCosetConst 2 1 = 122 := by
  norm_num [stepanovCosetConst_def]

/-- Concrete evaluation of `stepanovCosetConst` at `(d, D) = (3, 2)`. -/
theorem stepanovCosetConst_three_two : stepanovCosetConst 3 2 = 307 := by
  norm_num [stepanovCosetConst_def]

/-- Explicit constant `16 * (d + 1) ^ 3 * (D + 2)` in the Stepanov character sum bound. -/
noncomputable def stepanovCharConst (d D : ℕ) : ℝ :=
  16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((D + 2 : ℕ) : ℝ)

/-- Definitional unfolding of `stepanovCharConst`. -/
theorem stepanovCharConst_def (d D : ℕ) :
    stepanovCharConst d D = 16 * ((d + 1 : ℕ) : ℝ) ^ 3 * ((D + 2 : ℕ) : ℝ) := rfl

@[simp] theorem stepanovCharConst_zero_zero : stepanovCharConst 0 0 = 32 := by
  norm_num [stepanovCharConst_def]

/-- `stepanovCharConst d D` is strictly positive for all `d, D : ℕ`. -/
theorem stepanovCharConst_pos (d D : ℕ) : 0 < stepanovCharConst d D := by
  rw [stepanovCharConst_def]
  positivity

/-- Concrete evaluation of `stepanovCharConst` at `(d, D) = (2, 1)`. -/
theorem stepanovCharConst_two_one : stepanovCharConst 2 1 = 1296 := by
  norm_num [stepanovCharConst_def]

/-- Concrete evaluation of `stepanovCharConst` at `(d, D) = (3, 2)`. -/
theorem stepanovCharConst_three_two : stepanovCharConst 3 2 = 4096 := by
  norm_num [stepanovCharConst_def]

/-! ### 2. Multiplicative Characters on Finite Fields and Small-Field Bounds -/

/-- The order of `ψ : MulChar F ℂ` on a finite field `F` divides `Fintype.card F - 1`. -/
theorem orderOf_mulChar_dvd_card_sub_one {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) : orderOf ψ ∣ Fintype.card F - 1 := by
  classical
  have hdvd : orderOf ψ ∣ Fintype.card Fˣ := orderOf_dvd_of_pow_eq_one ψ.pow_card_eq_one
  rwa [Fintype.card_units] at hdvd

/-- Every value of `ψ : MulChar F ℂ` on a finite field `F` has complex norm at most `1`. -/
theorem norm_mulChar_apply_le_one {F : Type*} [Field F] [Finite F]
    (ψ : MulChar F ℂ) (y : F) : ‖ψ y‖ ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ψ.map_zero, norm_zero]
    exact zero_le_one
  · have h : ‖ψ y‖ ^ orderOf ψ = 1 := by
      rw [← norm_pow, show y = ↑(Units.mk0 y hy) from rfl, ← ψ.pow_apply_coe,
        pow_orderOf_eq_one, MulChar.one_apply_coe, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) ψ.orderOf_pos.ne').mp h).le

private lemma cast_le_mul_sqrt_of_le_threshold {Q d D : ℕ} (hQ : Q ≤ stepanovThreshold d D) :
    (Q : ℝ) ≤ ((4 * (d + 1) * (D + 2) : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by
  have hQ_R : (Q : ℝ) ≤ ((4 * (d + 1) * (D + 2) : ℕ) : ℝ) ^ 2 := by
    rw [stepanovThreshold_def] at hQ
    exact_mod_cast hQ
  calc
    (Q : ℝ) = Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm
    _ ≤ ((4 * (d + 1) * (D + 2) : ℕ) : ℝ) * Real.sqrt (Q : ℝ) :=
      mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by positivity)).mpr hQ_R)
        (Real.sqrt_nonneg _)

/-! ### 3. Bivariate `Q`-adic Uniqueness and Kummer–Cramer Auxiliary Non-Vanishing -/

private lemma natDegree_sum_le_of_forall_le {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) {B : ℕ} (hf : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B :=
  (Polynomial.natDegree_sum_le s f).trans (Finset.sup_le fun i hi ↦ hf i hi)

private lemma coeff_sum_monomial_fin {R : Type*} [Semiring R] {n : ℕ}
    (f : Fin n → R) (j : Fin n) :
    (∑ i : Fin n, Polynomial.monomial (i : ℕ) (f i)).coeff (j : ℕ) = f j := by
  rw [Polynomial.finsetSum_coeff]
  have h : ∀ i : Fin n, (Polynomial.monomial (i : ℕ) (f i)).coeff (j : ℕ) =
      if i = j then f j else 0 := fun i ↦ by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij), Fin.ext hij]
    · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (congrArg Fin.val h))]
  simp_rw [h]
  exact (Finset.sum_ite_eq' Finset.univ j (fun _ ↦ f j)).trans (ite_eq_left (Finset.mem_univ j))

/-- **Bivariate `Q`-adic evaluation uniqueness**: if `P₁, P₂ : Polynomial (Polynomial F)` have all
`Y`-coefficients of `X`-degree `< Q` and satisfy `P₁.eval (X ^ Q) = P₂.eval (X ^ Q)`, then
`P₁ = P₂`. -/
theorem eq_of_eval_X_pow_eq {F : Type*} [CommRing F] {Q : ℕ}
    {P₁ P₂ : Polynomial (Polynomial F)}
    (hdeg₁ : ∀ m : ℕ, (P₁.coeff m).natDegree < Q)
    (hdeg₂ : ∀ m : ℕ, (P₂.coeff m).natDegree < Q)
    (heval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q)) : P₁ = P₂ := by
  set P := P₁ - P₂
  suffices hzero : P = 0 from sub_eq_zero.mp hzero
  have hdeg : ∀ m : ℕ, (P.coeff m).natDegree < Q := fun m ↦ by
    rw [Polynomial.coeff_sub]
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (hdeg₁ m) (hdeg₂ m))
  have hev0 : P.eval (X ^ Q) = 0 := by rw [Polynomial.eval_sub, heval, sub_self]
  ext m r
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
  by_cases hr : r < Q
  · have hqmr : (P.eval (X ^ Q)).coeff (Q * m + r) = (P.coeff m).coeff r := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      have hterm : ∀ i : ℕ, (P.coeff i * (X ^ Q) ^ i).coeff (Q * m + r) =
          if i = m then (P.coeff m).coeff r else 0 := fun i ↦ by
        rw [← pow_mul, Polynomial.coeff_mul_X_pow']
        by_cases him : i = m
        · subst him
          rw [ite_eq_left (Nat.le_add_right _ _), ite_eq_left rfl, Nat.add_sub_cancel_left]
        · rw [ite_eq_right him]
          rcases lt_or_gt_of_ne him with hlt | hgt
          · rw [ite_eq_left ((Nat.mul_le_mul_left Q hlt.le).trans (Nat.le_add_right _ _))]
            have h1 := Nat.mul_le_mul_left Q hlt
            rw [Nat.mul_succ] at h1
            exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_le (by omega))
          · have h1 := Nat.mul_le_mul_left Q hgt
            rw [Nat.mul_succ] at h1
            rw [ite_eq_right (by omega)]
      simp_rw [hterm, Finset.sum_ite_eq']
      by_cases hm : m ∈ P.support
      · exact ite_eq_left hm
      · rw [ite_eq_right hm, Polynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]
    rw [← hqmr, hev0, Polynomial.coeff_zero]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg m).trans_le (Nat.le_of_not_lt hr))

private lemma eval_map_C_X_pow_card {F : Type*} [Field F] [Fintype F] (f : Polynomial F) :
    (f.map Polynomial.C).eval (X ^ Fintype.card F) = f ^ Fintype.card F := by
  let φ := (FiniteField.frobeniusAlgHom F (Polynomial F)).toRingHom
  have heval := Polynomial.hom_eval₂ f Polynomial.C φ X
  rw [Polynomial.eval₂_C_X,
    show φ.comp Polynomial.C = Polynomial.C from RingHom.ext fun a ↦
      (FiniteField.frobeniusAlgHom F (Polynomial F)).commutes a] at heval
  rw [Polynomial.eval_map]
  exact heval.symm

private lemma exists_cyclic_gen_units (F : Type*) [Field F] [Fintype F] :
    ∃ g : Fˣ, (∀ u : Fˣ, u ∈ Subgroup.zpowers g) ∧ orderOf g = Fintype.card F - 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨g, hg, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]

private lemma exists_primitiveRoot_of_dvd_card_sub_one {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hdvd : d ∣ Fintype.card F - 1) : ∃ ζ₀ : F, IsPrimitiveRoot ζ₀ d := by
  obtain ⟨g, _, hord_g⟩ := exists_cyclic_gen_units F
  have hprim : IsPrimitiveRoot (g ^ ((Fintype.card F - 1) / d)) d :=
    IsPrimitiveRoot.pow (Nat.sub_pos_of_lt Fintype.one_lt_card)
      (IsPrimitiveRoot.iff_orderOf.mpr hord_g) (Nat.div_mul_cancel hdvd).symm
  exact ⟨((g ^ ((Fintype.card F - 1) / d) : Fˣ) : F), IsPrimitiveRoot.coe_units_iff.mpr hprim⟩

private lemma natDegree_coeff_mul_le {F : Type*} [CommRing F]
    {P₁ P₂ : Polynomial (Polynomial F)} {B₁ B₂ : ℕ}
    (h₁ : ∀ n : ℕ, (P₁.coeff n).natDegree ≤ B₁)
    (h₂ : ∀ n : ℕ, (P₂.coeff n).natDegree ≤ B₂) (n : ℕ) :
    ((P₁ * P₂).coeff n).natDegree ≤ B₁ + B₂ := by
  rw [Polynomial.coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun ab _ ↦
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (h₁ ab.1) (h₂ ab.2))

private lemma natDegree_coeff_prod_le {F : Type*} [CommRing F] {ι : Type*}
    (s : Finset ι) (P : ι → Polynomial (Polynomial F)) (B : ι → ℕ)
    (hP : ∀ i ∈ s, ∀ n : ℕ, ((P i).coeff n).natDegree ≤ B i) :
    ∀ n : ℕ, ((∏ i ∈ s, P i).coeff n).natDegree ≤ ∑ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact Polynomial.natDegree_one.le
    · exact Polynomial.natDegree_zero.le
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact natDegree_coeff_mul_le (hP a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) n

private lemma adjoinRoot_pow_basis_eq_zero {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (a : K) {v : Fin d → K}
    (hsum : ∑ j : Fin d, AdjoinRoot.of (X ^ d - Polynomial.C a) (v j) *
      (AdjoinRoot.root (X ^ d - Polynomial.C a)) ^ (j : ℕ) = 0) :
    ∀ j : Fin d, v j = 0 := by
  set p : Polynomial K := X ^ d - Polynomial.C a
  set g : Polynomial K := ∑ j : Fin d, Polynomial.monomial (j : ℕ) (v j)
  have hdvd : p ∣ g := AdjoinRoot.mk_eq_zero.mp <| by
    rw [← hsum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hg0 : g = 0 := by
    by_contra hg_ne
    have hp_le : d ≤ g.natDegree :=
      (Polynomial.natDegree_X_pow_sub_C (a := a)).symm.trans_le
        (Polynomial.natDegree_le_of_dvd hdvd hg_ne)
    have hle : g.natDegree ≤ d - 1 := natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_monomial_le (v j)).trans (by omega)
    omega
  intro j
  rw [← coeff_sum_monomial_fin v j, show (∑ i : Fin d, Polynomial.monomial (i : ℕ) (v i)) = g
    from rfl, hg0, Polynomial.coeff_zero]

private lemma fin_val_add_lt_or_sub {d : ℕ} (j k : Fin d) :
    ((j : ℕ) + (k : ℕ) < d ∧ ((j + k : Fin d) : ℕ) = (j : ℕ) + (k : ℕ)) ∨
      (d ≤ (j : ℕ) + (k : ℕ) ∧ ((j + k : Fin d) : ℕ) = (j : ℕ) + (k : ℕ) - d) := by
  by_cases hjk : (j : ℕ) + (k : ℕ) < d
  · exact Or.inl ⟨hjk, (Fin.val_add j k).trans (Nat.mod_eq_of_lt hjk)⟩
  · refine Or.inr ⟨Nat.le_of_not_lt hjk, ?_⟩
    rw [Fin.val_add]
    conv_lhs => rw [show (j : ℕ) + (k : ℕ) = ((j : ℕ) + (k : ℕ) - d) + d by omega]
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private noncomputable def kummerMatrix {F : Type*} [CommRing F] {d : ℕ}
    (f : Polynomial F) (U : Fin d → Polynomial (Polynomial F)) :
    Matrix (Fin d) (Fin d) (Polynomial (Polynomial F)) :=
  Matrix.of fun m k ↦ if (k : ℕ) = 0 then U m
    else if (k : ℕ) ≤ (m : ℕ) then Polynomial.C f * U (m - k) else f.map Polynomial.C * U (m - k)

private lemma kummer_cramer_det_ne_zero {F : Type*} [Field F] [Fintype F]
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (hdvd : d ∣ Fintype.card F - 1)
    {f : Polynomial F} (hf_monic : f.Monic)
    (hf_npow : ∀ q : ℕ, q.Prime → q ∣ d → ¬ ∃ g : Polynomial F, f = g ^ q)
    {U : Fin d → Polynomial (Polynomial F)} (hU_ne : ∃ j : Fin d, U j ≠ 0) :
    (kummerMatrix f U).det ≠ 0 := by
  intro hdet_zero
  let R := Polynomial (Polynomial F)
  let K := FractionRing R
  set f_Y : R := f.map Polynomial.C
  set c_f : R := Polynomial.C f
  set M := kummerMatrix f U
  have hmap_cf_ne : algebraMap R K c_f ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := R) (K := K)).not.mpr
      (Polynomial.C_ne_zero.mpr hf_monic.ne_zero)
  set a : K := algebraMap R K f_Y / algebraMap R K c_f
  have ha_npow : ∀ q : ℕ, q.Prime → q ∣ d → ∀ c : K, c ^ q ≠ a := fun q hq hqd c hc ↦ by
    have hfY_monic : f_Y.Monic := hf_monic.map Polynomial.C
    obtain ⟨AB, hAB⟩ := IsLocalization.surj (nonZeroDivisors R) c
    have hB_ne : AB.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp AB.2.2
    have hpow_AB : c ^ q * algebraMap R K (AB.2.1 ^ q) = algebraMap R K (AB.1 ^ q) := by
      rw [map_pow, ← mul_pow, hAB, map_pow]
    rw [hc, div_mul_eq_mul_div, div_eq_iff hmap_cf_ne, ← map_mul, ← map_mul] at hpow_AB
    have hpoly_eq : f_Y * AB.2.1 ^ q = AB.1 ^ q * c_f := IsFractionRing.injective R K hpow_AB
    have hA_ne : AB.1 ≠ 0 := fun hA0 ↦ by
      rw [hA0, zero_pow hq.ne_zero, zero_mul] at hpoly_eq
      exact mul_ne_zero hfY_monic.ne_zero (pow_ne_zero q hB_ne) hpoly_eq
    have hlead := congrArg Polynomial.leadingCoeff hpoly_eq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hfY_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_C] at hlead
    obtain ⟨g₀, hg₀⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hq.ne_zero).mp ⟨f, hlead⟩
    rw [hg₀, mul_pow] at hlead
    have hAl_ne : AB.1.leadingCoeff ^ q ≠ 0 :=
      pow_ne_zero q (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
    exact hf_npow q hq hqd ⟨g₀, mul_left_cancel₀ hAl_ne (by linear_combination -hlead)⟩
  obtain ⟨ζ₀, hζ₀⟩ := exists_primitiveRoot_of_dvd_card_sub_one hdvd
  have hinj : Function.Injective ((algebraMap R K).comp (Polynomial.C.comp Polynomial.C)) :=
    (IsFractionRing.injective R K).comp (Polynomial.C_injective.comp Polynomial.C_injective)
  set p : Polynomial K := X ^ d - Polynomial.C a
  have hfact : Fact (Irreducible p) :=
    ⟨TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot (hζ₀.map_of_injective hinj) ha_npow⟩
  let z : AdjoinRoot p := AdjoinRoot.root p
  let ofK : K →+* AdjoinRoot p := AdjoinRoot.of p
  let ι : R →+* AdjoinRoot p := ofK.comp (algebraMap R K)
  have hcf_z : ι c_f * z ^ d = ι f_Y := by
    have hroot := AdjoinRoot.eval₂_root p
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hroot
    rw [sub_eq_zero.mp hroot]
    dsimp only [ι, a, RingHom.comp_apply]
    rw [← map_mul, mul_div_cancel₀ _ hmap_cf_ne]
  set u : AdjoinRoot p := ∑ j : Fin d, ι (U j) * z ^ (j : ℕ)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hall := adjoinRoot_pow_basis_eq_zero (by omega) a hu0
    obtain ⟨j₀, hj₀⟩ := hU_ne
    exact hj₀ (IsFractionRing.injective R K (by simpa using hall j₀))
  have hcol_mul : ∀ k : Fin d, ∑ m : Fin d, ι (M m k) * z ^ (m : ℕ) =
      ι (if (k : ℕ) = 0 then 1 else c_f) * z ^ (k : ℕ) * u := fun k ↦ by
    by_cases hk0 : (k : ℕ) = 0
    · rw [ite_eq_left hk0, hk0, pow_zero, map_one, one_mul, one_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [M, kummerMatrix, Matrix.of_apply]
      rw [ite_eq_left hk0]
    · rw [ite_eq_right hk0,
        ← Equiv.sum_comp (Equiv.addRight k) (fun m : Fin d ↦ ι (M m k) * z ^ (m : ℕ))]
      dsimp only [u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ι (M (j + k) k) * z ^ ((j + k : Fin d) : ℕ) = _
      rcases fin_val_add_lt_or_sub j k with ⟨hjk, hval⟩ | ⟨hjk, hval⟩
      · have hkm : (k : ℕ) ≤ ((j + k : Fin d) : ℕ) := by omega
        dsimp only [M, kummerMatrix, Matrix.of_apply]
        rw [ite_eq_right hk0, ite_eq_left hkm, add_sub_cancel_right, hval, map_mul, pow_add]
        ring
      · have hkm : ¬ (k : ℕ) ≤ ((j + k : Fin d) : ℕ) := by omega
        have hpz : z ^ (k : ℕ) * z ^ (j : ℕ) = z ^ d * z ^ ((j : ℕ) + (k : ℕ) - d) := by
          rw [← pow_add, ← pow_add, show (k : ℕ) + (j : ℕ) = d + ((j : ℕ) + (k : ℕ) - d) by omega]
        dsimp only [M, kummerMatrix, Matrix.of_apply]
        rw [ite_eq_right hk0, ite_eq_right hkm, add_sub_cancel_right, hval, map_mul]
        linear_combination -ι (U j) * z ^ ((j : ℕ) + (k : ℕ) - d) * hcf_z - ι c_f * ι (U j) * hpz
  obtain ⟨v, hv_ne, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff
    (M := (algebraMap R K).mapMatrix M)).mpr (by rw [← RingHom.map_det, hdet_zero, map_zero])
  have hv_sum_zero : (∑ k : Fin d,
      ofK (v k * algebraMap R K (if (k : ℕ) = 0 then 1 else c_f)) * z ^ (k : ℕ)) * u = 0 := by
    rw [Finset.sum_mul]
    have hlhs : ∀ k : Fin d,
        ofK (v k * algebraMap R K (if (k : ℕ) = 0 then 1 else c_f)) * z ^ (k : ℕ) * u =
        ∑ m : Fin d, ι (M m k) * ofK (v k) * z ^ (m : ℕ) := fun k ↦ by
      have hc : ofK (v k * algebraMap R K (if (k : ℕ) = 0 then 1 else c_f)) * z ^ (k : ℕ) * u =
          ofK (v k) * (ι (if (k : ℕ) = 0 then 1 else c_f) * z ^ (k : ℕ) * u) := by
        rw [map_mul]
        dsimp only [ι, RingHom.comp_apply]
        ring
      rw [hc, ← hcol_mul k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    have hrhs : ∑ m : Fin d, ∑ k : Fin d, ι (M m k) * ofK (v k) * z ^ (m : ℕ) =
        ∑ m : Fin d, ofK (((algebraMap R K).mapMatrix M *ᵥ v) m) * z ^ (m : ℕ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_mul, Matrix.mulVec, dotProduct, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by simp [ι]
    rw [hrhs, hMv]
    simp
  have hv_all :=
    adjoinRoot_pow_basis_eq_zero (by omega) a ((mul_eq_zero.mp hv_sum_zero).resolve_right hu_ne)
  refine hv_ne (funext fun k ↦ (mul_eq_zero.mp (hv_all k)).resolve_right ?_)
  split_ifs
  · rw [map_one]
    exact one_ne_zero
  · exact hmap_cf_ne

/-- **Stepanov–Schmidt Kummer–Cramer auxiliary polynomial non-vanishing**: over a finite field `F`
of cardinality `Q = Fintype.card F` with `2 ≤ d` and `d * E = Q - 1`, if `f : Polynomial F` is
monic and not a `q`-th power for any prime `q ∣ d`, and `U : Fin d → Polynomial (Polynomial F)` is
not identically zero with every `Y`-coefficient of `X`-degree at most `K'` where
`d * K' + (d - 1) * f.natDegree < Q`, then
`∑ j : Fin d, (U j).eval (X ^ Q) * f ^ ((j : ℕ) * E) ≠ 0`. -/
theorem sum_eval_X_pow_mul_pow_ne_zero {F : Type*} [Field F] [Fintype F]
    {d E K' : ℕ} (hd : 2 ≤ d) (hdE : d * E = Fintype.card F - 1)
    {f : Polynomial F} (hf_monic : f.Monic)
    (hf_npow : ∀ q : ℕ, q.Prime → q ∣ d → ¬ ∃ g : Polynomial F, f = g ^ q)
    {U : Fin d → Polynomial (Polynomial F)} (hU_ne : ∃ j : Fin d, U j ≠ 0)
    (hU_deg : ∀ (j : Fin d) (m : ℕ), ((U j).coeff m).natDegree ≤ K')
    (hK' : d * K' + (d - 1) * f.natDegree < Fintype.card F) :
    ∑ j : Fin d, (U j).eval (X ^ Fintype.card F) * f ^ ((j : ℕ) * E) ≠ 0 := by
  intro hsum_zero
  set Q : ℕ := Fintype.card F
  have hQ_eq : Q = d * E + 1 := by omega
  have hd_ne : NeZero d := ⟨by omega⟩
  set M := kummerMatrix f U
  let ev : Polynomial (Polynomial F) →+* Polynomial F := Polynomial.evalRingHom (X ^ Q)
  let w : Fin d → Polynomial F := fun m ↦ f ^ ((m : ℕ) * E)
  have hmulVec : (ev.mapMatrix M)ᵀ *ᵥ w = 0 := by
    funext k
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hk0 : (k : ℕ) = 0
    · rw [← hsum_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [M, kummerMatrix, Matrix.of_apply, ev, w]
      rw [ite_eq_left hk0, Polynomial.coe_evalRingHom]
    · rw [← Equiv.sum_comp (Equiv.addRight k) (fun m : Fin d ↦ ev (M m k) * w m)]
      have hterm : ∀ j : Fin d, ev (M (Equiv.addRight k j) k) * w (Equiv.addRight k j) =
          f ^ ((k : ℕ) * E + 1) * ((U j).eval (X ^ Q) * f ^ ((j : ℕ) * E)) := fun j ↦ by
        change ev (M (j + k) k) * w (j + k) = _
        rcases fin_val_add_lt_or_sub j k with ⟨hjk, hval⟩ | ⟨hjk, hval⟩
        · have hkm : (k : ℕ) ≤ ((j + k : Fin d) : ℕ) := by omega
          dsimp only [M, kummerMatrix, Matrix.of_apply, ev, w]
          rw [ite_eq_right hk0, ite_eq_left hkm, add_sub_cancel_right,
            Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hval,
            Nat.add_mul, pow_add]
          ring
        · have hkm : ¬ (k : ℕ) ≤ ((j + k : Fin d) : ℕ) := by omega
          have hevfY : ev (f.map Polynomial.C) = f ^ Q := eval_map_C_X_pow_card f
          have hmE := congrArg (· * E)
            (show d + ((j : ℕ) + (k : ℕ) - d) = (j : ℕ) + (k : ℕ) by omega)
          rw [Nat.add_mul, Nat.add_mul] at hmE
          have hexp : Q + ((j : ℕ) + (k : ℕ) - d) * E = (k : ℕ) * E + 1 + (j : ℕ) * E := by omega
          dsimp only [M, kummerMatrix, Matrix.of_apply, w]
          rw [ite_eq_right hk0, ite_eq_right hkm, add_sub_cancel_right, hval, map_mul, hevfY]
          change f ^ Q * (U j).eval (X ^ Q) * f ^ (((j : ℕ) + (k : ℕ) - d) * E) = _
          rw [mul_right_comm, ← pow_add, hexp, pow_add]
          ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_zero, mul_zero]
  have hdet_eval_zero : (M.det).eval (X ^ Q) = 0 := by
    have hw0 : w ⟨0, by omega⟩ ∈ nonZeroDivisors (Polynomial F) := by simp [w]
    have h1 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmulVec hw0
    rwa [Matrix.det_transpose, ← RingHom.map_det] at h1
  let Bcol : Fin d → ℕ := fun k ↦ if (k : ℕ) = 0 then K' else K' + f.natDegree
  have hM_deg : ∀ (m k : Fin d) (n : ℕ), ((M m k).coeff n).natDegree ≤ Bcol k := fun m k n ↦ by
    dsimp only [M, kummerMatrix, Matrix.of_apply, Bcol]
    split_ifs with hk0 hkm
    · exact hU_deg m n
    · refine (natDegree_coeff_mul_le (B₁ := f.natDegree) (fun a ↦ ?_)
        (hU_deg (m - k)) n).trans (by omega)
      rw [Polynomial.coeff_C]
      split_ifs
      · exact le_rfl
      · exact Polynomial.natDegree_zero.le.trans (Nat.zero_le _)
    · refine (natDegree_coeff_mul_le (B₁ := 0) (fun a ↦ ?_) (hU_deg (m - k)) n).trans (by omega)
      rw [Polynomial.coeff_map, Polynomial.natDegree_C]
  have hBcol_sum : ∑ k : Fin d, Bcol k = d * K' + (d - 1) * f.natDegree := by
    let k₀ : Fin d := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ Bcol (Finset.mem_univ k₀)]
    have hrest : ∀ k ∈ Finset.univ.erase k₀, Bcol k = K' + f.natDegree := fun k hk ↦
      ite_eq_right fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
    rw [show Bcol k₀ = K' from ite_eq_left rfl, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact (by ring : K' + (d - 1) * (K' + f.natDegree) = (1 + (d - 1)) * K' +
      (d - 1) * f.natDegree).trans (by rw [show 1 + (d - 1) = d by omega])
  have hdet_deg : ∀ n : ℕ, ((M.det).coeff n).natDegree < Q := fun n ↦ by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine (natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_).trans_lt hK'
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
    have hz : (((Equiv.Perm.sign σ : ℤ) : Polynomial F)).natDegree = 0 := by
      rw [← Polynomial.C_eq_intCast, Polynomial.natDegree_C]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [hz, zero_add, ← hBcol_sum]
    exact natDegree_coeff_prod_le Finset.univ (fun k ↦ M (σ k) k) Bcol
      (fun k _ t ↦ hM_deg (σ k) k t) n
  refine kummer_cramer_det_ne_zero hd ⟨E, hdE.symm⟩ hf_monic hf_npow hU_ne
    (eq_of_eval_X_pow_eq hdet_deg (fun n ↦ ?_) (by rw [hdet_eval_zero, Polynomial.eval_zero]))
  rw [Polynomial.coeff_zero, Polynomial.natDegree_zero]
  exact Fintype.card_pos

/-! ### 4. Hasse Derivatives, Pigeonhole Construction, and Coset Equidistribution -/

private lemma hasseDeriv_mul_X_pow_card_mul {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k < Fintype.card F) (l : ℕ) (G : Polynomial F) :
    Polynomial.hasseDeriv k (G * X ^ (Fintype.card F * l)) =
      Polynomial.hasseDeriv k G * X ^ (Fintype.card F * l) := by
  set Q : ℕ := Fintype.card F
  rw [Polynomial.hasseDeriv_mul, Finset.sum_eq_single (k, 0)]
  · rw [Polynomial.hasseDeriv_zero']
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hm_pos : 0 < ij.2 := by
      rcases ij with ⟨a, b⟩
      by_contra hb
      exact hne (Prod.ext (by omega) (by omega))
    have hpowQ : (X + 1 : Polynomial F) ^ Q = X ^ Q + 1 := by
      change FiniteField.frobeniusAlgHom F (Polynomial F) (X + 1) = X ^ Q + 1
      rw [map_add, map_one]
      rfl
    have htaylor : Polynomial.taylor (1 : F) ((X : Polynomial F) ^ (Q * l)) = (X ^ Q + 1) ^ l := by
      rw [Polynomial.taylor_apply, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_1,
        pow_mul, hpowQ]
    have hcoeff_rhs : ((X ^ Q + 1 : Polynomial F) ^ l).coeff ij.2 = 0 := by
      rw [(Commute.one_right (X ^ Q : Polynomial F)).add_pow, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.coeff_C_mul,
        ← pow_mul, Polynomial.coeff_X_pow]
      have hne_i : ij.2 ≠ Q * i := fun h ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · omega
        · have h1 := Nat.mul_le_mul_left Q hi
          omega
      rw [ite_eq_right hne_i, mul_zero]
    have htc := Polynomial.taylor_coeff (R := F) (1 : F) ((X : Polynomial F) ^ (Q * l)) ij.2
    rw [htaylor, hcoeff_rhs, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.hasseDeriv_monomial, mul_one, Polynomial.eval_monomial, one_pow, mul_one] at htc
    rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.hasseDeriv_monomial,
      htc.symm, zero_mul, Polynomial.monomial_zero_right, mul_zero]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (Nat.add_zero k))).elim

private lemma exists_pow_mul_hasseDeriv_pow_eq {R : Type*} [CommRing R] (f : Polynomial R) :
    ∀ (a k : ℕ), ∃ A : Polynomial R,
      f ^ k * Polynomial.hasseDeriv k (f ^ a) = A * f ^ a ∧ A.natDegree ≤ k * f.natDegree := by
  intro a
  induction a with
  | zero =>
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, by rw [pow_zero, Polynomial.hasseDeriv_zero'], by simp⟩
    · exact ⟨0, by rw [pow_zero, Polynomial.hasseDeriv_apply_one k hk, mul_zero, zero_mul], by simp⟩
  | succ a ih =>
    choose A_prev hA_eq hA_deg using ih
    intro k
    let term : ℕ × ℕ → Polynomial R := fun ij ↦
      if ij.2 = 0 then A_prev ij.1 else A_prev ij.1 * f ^ (ij.2 - 1) * Polynomial.hasseDeriv ij.2 f
    refine ⟨∑ ij ∈ Finset.antidiagonal k, term ij, ?_, ?_⟩
    · rw [pow_succ, Polynomial.hasseDeriv_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      have hfk : f ^ k = f ^ ij.1 * f ^ ij.2 := by rw [← hij, pow_add]
      dsimp only [term]
      by_cases hij2 : ij.2 = 0
      · rw [ite_eq_left hij2, hfk, hij2, pow_zero, mul_one,
          Polynomial.hasseDeriv_zero', ← mul_assoc, hA_eq ij.1, mul_assoc]
      · have hf_ij2 : f ^ ij.2 = f ^ (ij.2 - 1) * f := by
          conv_lhs => rw [show ij.2 = (ij.2 - 1) + 1 by omega]
          rw [pow_succ]
        rw [ite_eq_right hij2, hfk, mul_mul_mul_comm, hA_eq ij.1, hf_ij2]
        ring
    · refine natDegree_sum_le_of_forall_le _ _ fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      dsimp only [term]
      by_cases hij2 : ij.2 = 0
      · rw [ite_eq_left hij2]
        exact (hA_deg ij.1).trans_eq (by rw [show ij.1 = k by omega])
      · rw [ite_eq_right hij2]
        have hd1 : (A_prev ij.1 * f ^ (ij.2 - 1)).natDegree ≤
            ij.1 * f.natDegree + (ij.2 - 1) * f.natDegree :=
          Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add (hA_deg ij.1) Polynomial.natDegree_pow_le)
        have hd2 : (Polynomial.hasseDeriv ij.2 f).natDegree ≤ f.natDegree :=
          (Polynomial.natDegree_hasseDeriv_le f ij.2).trans (Nat.sub_le _ _)
        exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd1 hd2)).trans_eq
          ((by ring : ij.1 * f.natDegree + (ij.2 - 1) * f.natDegree + f.natDegree =
            (ij.1 + (ij.2 - 1) + 1) * f.natDegree).trans
            (by rw [show ij.1 + (ij.2 - 1) + 1 = k by omega]))

private lemma exists_pow_mul_hasseDeriv_pow_mul_X_pow {R : Type*} [CommRing R]
    (f : Polynomial R) (a k r : ℕ) :
    ∃ B : Polynomial R, f ^ k * Polynomial.hasseDeriv k (f ^ a * X ^ r) = B * f ^ a ∧
      B.natDegree ≤ k * f.natDegree + r := by
  choose A hA_eq hA_deg using exists_pow_mul_hasseDeriv_pow_eq f a
  refine ⟨∑ ij ∈ Finset.antidiagonal k, A ij.1 * f ^ ij.2 * Polynomial.hasseDeriv ij.2 (X ^ r),
    ?_, ?_⟩
  · rw [Polynomial.hasseDeriv_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [show f ^ k = f ^ ij.1 * f ^ ij.2 by rw [← Finset.mem_antidiagonal.mp hij, pow_add],
      mul_mul_mul_comm, hA_eq ij.1]
    ring
  · refine natDegree_sum_le_of_forall_le _ _ fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    have hd1 : (A ij.1 * f ^ ij.2).natDegree ≤ ij.1 * f.natDegree + ij.2 * f.natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA_deg ij.1) Polynomial.natDegree_pow_le)
    have hd2 : (Polynomial.hasseDeriv ij.2 ((X : Polynomial R) ^ r)).natDegree ≤ r :=
      ((Polynomial.natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)).trans
        (Polynomial.natDegree_X_pow_le r)
    refine (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd1 hd2)).trans_eq ?_
    rw [← hij]
    ring

private lemma card_mul_le_natDegree_of_forall_hasseDeriv_eval_eq_zero
    {F : Type*} [Field F] {S : Finset F} {M : ℕ} {P : Polynomial F} (hP : P ≠ 0)
    (hvan : ∀ x ∈ S, ∀ k < M, (Polynomial.hasseDeriv k P).eval x = 0) :
    S.card * M ≤ P.natDegree := by
  have hdvd_single : ∀ x ∈ S, (X - Polynomial.C x) ^ M ∣ P := fun x hx ↦
    Polynomial.X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero.mpr (hvan x hx)
  have hcop : Set.Pairwise (S : Set F)
      (fun x y ↦ IsCoprime ((X - Polynomial.C x) ^ M) ((X - Polynomial.C y) ^ M)) := by
    intro x _ y _ hxy
    apply IsCoprime.pow
    have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    refine ⟨Polynomial.C (y - x)⁻¹, -Polynomial.C (y - x)⁻¹, ?_⟩
    have hlin : Polynomial.C (y - x)⁻¹ * (X - Polynomial.C x) +
        -Polynomial.C (y - x)⁻¹ * (X - Polynomial.C y) =
        Polynomial.C (y - x)⁻¹ * Polynomial.C (y - x) := by
      rw [Polynomial.C_sub]
      ring
    rw [hlin, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one]
  have hdvd_prod : (∏ x ∈ S, (X - Polynomial.C x) ^ M) ∣ P :=
    Finset.prod_dvd_of_coprime hcop hdvd_single
  have hdeg_prod : (∏ x ∈ S, (X - Polynomial.C x) ^ M).natDegree = S.card * M := by
    rw [Polynomial.natDegree_prod_of_monic S _ (fun x _ ↦ (Polynomial.monic_X_sub_C x).pow M)]
    have heach : ∀ x : F, ((X - Polynomial.C x) ^ M).natDegree = M := fun x ↦ by
      rw [(Polynomial.monic_X_sub_C x).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [heach, Finset.sum_const, smul_eq_mul]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hdvd_prod hP

private lemma stepanov_param_bounds {d E D Q : ℕ} (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdE : d * E = Q - 1) (hQ_gt : stepanovThreshold d D < Q) :
    1 ≤ Nat.sqrt Q ∧ 2 ≤ E - D ∧ d * Nat.sqrt Q ≤ Q ∧ d * (E - D - 1) + (d - 1) * D < Q ∧
      (d * Nat.sqrt Q) * (d * Nat.sqrt Q * D + (E - D) + (Nat.sqrt Q + 2 * d * (d * D + 1))) <
        d * (Nat.sqrt Q + 2 * d * (d * D + 1)) * (E - D) := by
  set R₀ : ℕ := 4 * (d + 1) * (D + 2) with hR₀_def
  have hR₀_sq : R₀ ^ 2 < Q := by rwa [stepanovThreshold_def] at hQ_gt
  set t : ℕ := Nat.sqrt Q
  have ht_sq_le : t ^ 2 ≤ Q := (sq t).symm ▸ Nat.sqrt_le Q
  have hR₀_le_t : R₀ ≤ t := Nat.le_sqrt.mpr ((sq R₀).symm ▸ hR₀_sq.le)
  have ht_pos : 1 ≤ t := (show 1 ≤ R₀ by nlinarith [hR₀_def]).trans hR₀_le_t
  have hQ_eq : Q = d * E + 1 := by omega
  have hE_gt : D + 2 < E := by
    have h1 : d * (D + 2) + 1 ≤ R₀ ^ 2 := by nlinarith [hR₀_def]
    have h2 : d * (D + 2) + 1 < d * E + 1 := h1.trans_lt (hQ_eq ▸ hR₀_sq)
    nlinarith
  have hRt : R₀ * t ≤ Q := (Nat.mul_le_mul_right t hR₀_le_t).trans ((sq t).symm ▸ ht_sq_le)
  have hM_le_Q : d * t ≤ Q :=
    (Nat.mul_le_mul_right t (show d ≤ R₀ by nlinarith [hR₀_def])).trans hRt
  have hK'_bound : d * (E - D - 1) + (d - 1) * D < Q := by
    have h1 : d * (E - D - 1) + (d - 1) * D ≤ d * (E - 1) := by
      rw [← show (E - D - 1) + D = E - 1 by omega, Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.sub_le d 1)) _
    exact h1.trans_lt
      ((Nat.mul_lt_mul_of_pos_left (show E - 1 < E by omega) (by omega)).trans_le (by omega))
  have hMN_lt :
      (d * t) * (d * t * D + (E - D) + (t + 2 * d * (d * D + 1))) <
        d * (t + 2 * d * (d * D + 1)) * (E - D) := by
    have hED : (E - D) + D = E := Nat.sub_add_cancel (by omega)
    have hQE : Q = d * (E - D) + d * D + 1 := by
      calc
        Q = d * ((E - D) + D) + 1 := by rw [hED, hQ_eq]
        _ = d * (E - D) + d * D + 1 := by ring
    have hlin : 2 * d * t + 2 * (d * D) + 2 < R₀ * t := by
      have h1 : 2 * (d * D) + 2 < (2 * (d * D) + 8) * t :=
        (show 2 * (d * D) + 2 < (2 * (d * D) + 8) * 1 by omega).trans_le
          (Nat.mul_le_mul_left _ ht_pos)
      have h2 : (2 * d + (2 * (d * D) + 8)) * t ≤ R₀ * t :=
        Nat.mul_le_mul_right t (by nlinarith [hR₀_def])
      exact (Nat.add_lt_add_left h1 (2 * d * t)).trans_le (((Nat.add_mul _ _ t).symm).le.trans h2)
    have hquad : t ^ 2 + 2 * d * t < 2 * (d * (E - D)) := by
      have hsum := Nat.add_lt_add_of_le_of_lt ht_sq_le (hlin.trans_le hRt)
      have hQQ : Q + Q = 2 * (d * (E - D)) + 2 * (d * D) + 2 := by
        rw [hQE]
        ring
      rw [hQQ] at hsum
      omega
    rw [show (d * t) * (d * t * D + (E - D) + (t + 2 * d * (d * D + 1))) =
        d * t * (E - D) + d * (d * D + 1) * (t ^ 2 + 2 * d * t) by ring,
      show d * (t + 2 * d * (d * D + 1)) * (E - D) =
        d * t * (E - D) + d * (d * D + 1) * (2 * (d * (E - D))) by ring]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hquad (by positivity)) _
  exact ⟨ht_pos, by omega, hM_le_Q, hK'_bound, hMN_lt⟩

private lemma exists_stepanov_aux_poly {F : Type*} [Field F] [Fintype F]
    {d E K L M : ℕ} (hd : 2 ≤ d) (hdE : d * E = Fintype.card F - 1)
    (hK : 2 ≤ K) (hKL : K ≤ Fintype.card F) (hL : 1 ≤ L) (hM : 1 ≤ M) (hMQ : M ≤ Fintype.card F)
    {f : Polynomial F} (hf_monic : f.Monic)
    (hK' : d * (K - 1) + (d - 1) * f.natDegree < Fintype.card F)
    (hMN_lt : M * (M * f.natDegree + K + L) < d * L * K)
    (hf_npow : ∀ q : ℕ, q.Prime → q ∣ d → ¬ ∃ g : Polynomial F, f = g ^ q) (ζ : F) :
    ∃ P : Polynomial F, P ≠ 0 ∧ P.natDegree ≤ (L + f.natDegree) * Fintype.card F ∧
      ∀ x ∈ stepanovCosetSet f E ζ, ∀ k < M, (Polynomial.hasseDeriv k P).eval x = 0 := by
  set Q : ℕ := Fintype.card F
  set D : ℕ := f.natDegree
  set N : ℕ := M * D + K + L
  choose B_poly hB_eq hB_deg using fun (j : Fin d) (k : Fin M) (r : Fin K) ↦
    exists_pow_mul_hasseDeriv_pow_mul_X_pow f ((j : ℕ) * E) k r
  let U_of : (Fin d × Fin L × Fin K → F) → Fin d → Polynomial (Polynomial F) := fun c j ↦
    ∑ l : Fin L,
      Polynomial.monomial (l : ℕ) (∑ r : Fin K, Polynomial.monomial (r : ℕ) (c (j, l, r)))
  let W_of : (Fin d × Fin L × Fin K → F) → Fin M → Polynomial F := fun c k ↦
    ∑ j : Fin d, ∑ l : Fin L, ∑ r : Fin K,
      Polynomial.C (c (j, l, r) * ζ ^ (j : ℕ)) * B_poly j k r * X ^ (l : ℕ)
  have hcard_lt :
      Fintype.card (Fin M × Fin N → F) < Fintype.card (Fin d × Fin L × Fin K → F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_assoc]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hMN_lt
  obtain ⟨c₁, c₂, hc_ne, hΨ_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun c (kn : Fin M × Fin N) ↦ (W_of c kn.1).coeff kn.2)
      hcard_lt
  let c : Fin d × Fin L × Fin K → F := c₁ - c₂
  have hc_nz : c ≠ 0 := sub_ne_zero.mpr hc_ne
  have hU_ne : ∃ j : Fin d, U_of c j ≠ 0 := by
    obtain ⟨⟨j₀, l₀, r₀⟩, hjlr⟩ := Function.ne_iff.mp hc_nz
    rw [Pi.zero_apply] at hjlr
    refine ⟨j₀, fun h0 ↦ hjlr ?_⟩
    have hc_eq : ((U_of c j₀).coeff (l₀ : ℕ)).coeff (r₀ : ℕ) = c (j₀, l₀, r₀) := by
      dsimp only [U_of]
      rw [coeff_sum_monomial_fin _ l₀, coeff_sum_monomial_fin _ r₀]
    rw [← hc_eq, h0, Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hU_deg : ∀ (j : Fin d) (m : ℕ), ((U_of c j).coeff m).natDegree ≤ K - 1 := fun j m ↦ by
    dsimp only [U_of]
    rw [Polynomial.finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact natDegree_sum_le_of_forall_le _ _ fun r _ ↦
        (Polynomial.natDegree_monomial_le _).trans (by omega)
    · exact Polynomial.natDegree_zero.le.trans (Nat.zero_le _)
  set P : Polynomial F := ∑ j : Fin d, (U_of c j).eval (X ^ Q) * f ^ ((j : ℕ) * E)
  have hP_ne : P ≠ 0 := sum_eval_X_pow_mul_pow_ne_zero hd hdE hf_monic hf_npow hU_ne hU_deg hK'
  have hW_zero : ∀ k : Fin M, W_of c k = 0 := fun k ↦ by
    have hW_sub : W_of c k = W_of c₁ k - W_of c₂ k := by
      dsimp only [W_of, c]
      simp_rw [Pi.sub_apply, sub_mul, Polynomial.C_sub, sub_mul, Finset.sum_sub_distrib]
    have hW_deg : (W_of c k).natDegree < N := by
      have hle : (W_of c k).natDegree ≤ (M - 1) * D + (K - 1) + (L - 1) := by
        dsimp only [W_of]
        refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          natDegree_sum_le_of_forall_le _ _ fun l _ ↦
            natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
        have hd1 : (Polynomial.C (c (j, l, r) * ζ ^ (j : ℕ)) * B_poly j k r).natDegree ≤
            (k : ℕ) * D + (r : ℕ) := by
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact hB_deg j k r
        have hkD : (k : ℕ) * D ≤ (M - 1) * D := Nat.mul_le_mul_right D (by omega)
        exact (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add hd1 (Polynomial.natDegree_X_pow_le _))).trans (by omega)
      have hMD : (M - 1) * D ≤ M * D := Nat.mul_le_mul_right D (Nat.sub_le M 1)
      exact hle.trans_lt (by omega)
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < N
    · rw [hW_sub, Polynomial.coeff_sub, congrFun hΨ_eq (k, ⟨n, hn⟩), sub_self]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hW_deg.trans_le (Nat.le_of_not_lt hn))
  have hP_expand : P = ∑ j : Fin d, ∑ l : Fin L, ∑ r : Fin K,
      Polynomial.C (c (j, l, r)) * (f ^ ((j : ℕ) * E) * X ^ (r : ℕ) * X ^ (Q * (l : ℕ))) := by
    dsimp only [P, U_of]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, ← pow_mul,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  have hP_deg : P.natDegree ≤ (L + D) * Q := by
    rw [hP_expand]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      natDegree_sum_le_of_forall_le _ _ fun l _ ↦
        natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
    have hjE : (j : ℕ) * E ≤ d * E := Nat.mul_le_mul_right E j.isLt.le
    have hd_f : (f ^ ((j : ℕ) * E)).natDegree ≤ Q * D :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_right D (by omega))
    have hd_r : ((X : Polynomial F) ^ (r : ℕ)).natDegree ≤ Q :=
      (Polynomial.natDegree_X_pow_le _).trans (r.isLt.le.trans hKL)
    have hd_l : ((X : Polynomial F) ^ (Q * (l : ℕ))).natDegree ≤ Q * (L - 1) :=
      (Polynomial.natDegree_X_pow_le _).trans (Nat.mul_le_mul_left Q (by omega))
    have h1 : (Polynomial.C (c (j, l, r)) *
        (f ^ ((j : ℕ) * E) * X ^ (r : ℕ) * X ^ (Q * (l : ℕ)))).natDegree ≤
        0 + (Q * D + Q + Q * (L - 1)) :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (Polynomial.natDegree_C _).le
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd_f hd_r)) hd_l)))
    exact h1.trans_eq ((by ring : 0 + (Q * D + Q + Q * (L - 1)) = (1 + (L - 1) + D) * Q).trans
      (by rw [show 1 + (L - 1) = L by omega]))
  refine ⟨P, hP_ne, hP_deg, fun x hx k hk ↦ ?_⟩
  rcases mem_stepanovCosetSet.mp hx with ⟨hfx_ne, hfx_pow⟩
  let k' : Fin M := ⟨k, hk⟩
  have hfk_mul : f ^ k * Polynomial.hasseDeriv k P = ∑ j : Fin d, ∑ l : Fin L, ∑ r : Fin K,
      Polynomial.C (c (j, l, r)) * B_poly j k' r * f ^ ((j : ℕ) * E) * X ^ (Q * (l : ℕ)) := by
    simp only [hP_expand, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    have hsmul : Polynomial.hasseDeriv k
        (Polynomial.C (c (j, l, r)) * (f ^ ((j : ℕ) * E) * X ^ (r : ℕ) * X ^ (Q * (l : ℕ)))) =
        Polynomial.C (c (j, l, r)) *
          Polynomial.hasseDeriv k (f ^ ((j : ℕ) * E) * X ^ (r : ℕ) * X ^ (Q * (l : ℕ))) := by
      simpa [Polynomial.smul_eq_C_mul] using
        (Polynomial.hasseDeriv k).map_smul (c (j, l, r))
          (f ^ ((j : ℕ) * E) * X ^ (r : ℕ) * X ^ (Q * (l : ℕ)))
    rw [hsmul, hasseDeriv_mul_X_pow_card_mul (hk.trans_le hMQ) (l : ℕ)]
    have hb := hB_eq j k' r
    change f ^ k * Polynomial.hasseDeriv k (f ^ ((j : ℕ) * E) * X ^ (r : ℕ)) =
      B_poly j k' r * f ^ ((j : ℕ) * E) at hb
    linear_combination Polynomial.C (c (j, l, r)) * X ^ (Q * (l : ℕ)) * hb
  have eval_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Polynomial F),
      (s.sum g).eval x = s.sum (fun i ↦ (g i).eval x) := fun s g ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum]
  have heval_eq : (f.eval x) ^ k * (Polynomial.hasseDeriv k P).eval x = (W_of c k').eval x := by
    rw [← Polynomial.eval_pow, ← Polynomial.eval_mul, hfk_mul]
    dsimp only [W_of]
    simp only [eval_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    have hxQ : x ^ (Q * (l : ℕ)) = x ^ (l : ℕ) := by rw [pow_mul, FiniteField.pow_card]
    have hf_je : (f.eval x) ^ ((j : ℕ) * E) = ζ ^ (j : ℕ) := by rw [mul_comm, pow_mul, hfx_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, hxQ, hf_je]
    ring
  rw [hW_zero k', Polynomial.eval_zero] at heval_eq
  exact (mul_eq_zero.mp heval_eq).resolve_left (pow_ne_zero k hfx_ne)

private lemma coset_partition_props {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d E : ℕ} (hd : 1 ≤ d) (hdE : d * E = Fintype.card F - 1)
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ d) (f : Polynomial F) :
    (Pairwise fun i j : Fin d ↦
        Disjoint (stepanovCosetSet f E (ζ₀ ^ (i : ℕ))) (stepanovCosetSet f E (ζ₀ ^ (j : ℕ)))) ∧
      Disjoint (Finset.univ.filter (fun x : F ↦ f.eval x = 0))
        (Finset.univ.biUnion (fun i : Fin d ↦ stepanovCosetSet f E (ζ₀ ^ (i : ℕ)))) ∧
      (Finset.univ.filter (fun x : F ↦ f.eval x = 0)) ∪
        Finset.univ.biUnion (fun i : Fin d ↦ stepanovCosetSet f E (ζ₀ ^ (i : ℕ))) =
        Finset.univ := by
  have hd_ne : NeZero d := ⟨by omega⟩
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
    hij (Fin.ext (hζ₀.pow_inj i.isLt j.isLt
      ((mem_stepanovCosetSet.mp hxi).2.symm.trans (mem_stepanovCosetSet.mp hxj).2))),
    Finset.disjoint_left.mpr fun x hxZ hxU ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
    exact (mem_stepanovCosetSet.mp hxi).1 (Finset.mem_filter.mp hxZ).2
  · ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hfx : f.eval x = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
    · right
      rw [Finset.mem_biUnion]
      have hy_pow : ((f.eval x) ^ E) ^ d = 1 := by
        rw [← pow_mul, mul_comm E d, hdE]
        exact FiniteField.pow_card_sub_one_eq_one (f.eval x) hfx
      obtain ⟨i, hi_lt, hi_eq⟩ := hζ₀.eq_pow_of_pow_eq_one hy_pow
      exact ⟨⟨i, hi_lt⟩, Finset.mem_univ _, mem_stepanovCosetSet.mpr ⟨hfx, hi_eq.symm⟩⟩

/-- **Two-sided Stepanov coset equidistribution**: for `2 ≤ d ∣ Fintype.card F - 1` with
`E = (Fintype.card F - 1) / d`, `ζ ^ d = 1`, and monic `q`-th-power-free `f : Polynomial F` of
positive degree, `|(stepanovCosetSet f E ζ).card - Q / d| ≤ stepanovCosetConst d f.natDegree * √Q`.
-/
theorem abs_card_stepanovCosetSet_sub_div_le {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ Fintype.card F - 1)
    {f : Polynomial F} (hf_monic : f.Monic) (hf_deg : 1 ≤ f.natDegree)
    (hf_npow : ∀ q : ℕ, q.Prime → q ∣ d → ¬ ∃ g : Polynomial F, f = g ^ q)
    {ζ : F} (hζ : ζ ^ d = 1) :
    |((stepanovCosetSet f ((Fintype.card F - 1) / d) ζ).card : ℝ) -
        (Fintype.card F : ℝ) / (d : ℝ)| ≤
      stepanovCosetConst d f.natDegree * Real.sqrt (Fintype.card F) := by
  classical
  set Q : ℕ := Fintype.card F
  set D : ℕ := f.natDegree
  set E : ℕ := (Q - 1) / d
  have hdE : d * E = Q - 1 := Nat.mul_div_cancel' hdvd
  by_cases hQ : Q ≤ stepanovThreshold d D
  · have hcard_le : ((stepanovCosetSet f E ζ).card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (stepanovCosetSet f E ζ))
    have hdiv_le : (Q : ℝ) / (d : ℝ) ≤ (Q : ℝ) :=
      div_le_self (Nat.cast_nonneg Q) (by exact_mod_cast (show 1 ≤ d by omega))
    have habs_le : |((stepanovCosetSet f E ζ).card : ℝ) - (Q : ℝ) / (d : ℝ)| ≤ (Q : ℝ) :=
      abs_le.mpr ⟨by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((stepanovCosetSet f E ζ).card : ℝ))],
        by linarith [show (0 : ℝ) ≤ (Q : ℝ) / (d : ℝ) by positivity]⟩
    have hR₀_le : ((4 * (d + 1) * (D + 2) : ℕ) : ℝ) ≤ stepanovCosetConst d D := by
      rw [stepanovCosetConst_def]
      exact_mod_cast (show 4 * (d + 1) * (D + 2) ≤ (d + 1) * (6 * (d + 1) * (D + 1) + 4) + (D + 1)
        by nlinarith [Nat.zero_le (d * D), Nat.zero_le (d * d)])
    exact habs_le.trans ((cast_le_mul_sqrt_of_le_threshold hQ).trans
      (mul_le_mul_of_nonneg_right hR₀_le (Real.sqrt_nonneg _)))
  · push Not at hQ
    set C₁ : ℝ := 6 * ((d + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) + 4
    have hd_pos_R : (0 : ℝ) < (d : ℝ) := by positivity
    have hupper : ∀ ξ : F, ((stepanovCosetSet f E ξ).card : ℝ) ≤
        (Q : ℝ) / (d : ℝ) + C₁ * Real.sqrt (Q : ℝ) := fun ξ ↦ by
      set t : ℕ := Nat.sqrt Q
      set B_par : ℕ := 2 * d * (d * D + 1)
      obtain ⟨ht_pos, hK_ge2, hM_le_Q, hK'_bound, hMN_lt⟩ :=
        stepanov_param_bounds hd hf_deg hdE hQ
      have hKQ : E - D ≤ Q := by
        have hEQ : E ≤ d * E := Nat.le_mul_of_pos_left E (by omega)
        omega
      obtain ⟨P, hP_ne, hP_deg, hvan⟩ := exists_stepanov_aux_poly hd hdE hK_ge2 hKQ
        (Nat.le_trans ht_pos (Nat.le_add_right t B_par)) (Nat.mul_pos (by omega) ht_pos)
        hM_le_Q hf_monic hK'_bound hMN_lt hf_npow ξ
      have hcard_mul := card_mul_le_natDegree_of_forall_hasseDeriv_eval_eq_zero hP_ne hvan
      have hcard_R : ((stepanovCosetSet f E ξ).card : ℝ) * ((d : ℝ) * (t : ℝ)) ≤
          ((t : ℝ) + (B_par : ℝ) + (D : ℝ)) * (Q : ℝ) := by
        exact_mod_cast hcard_mul.trans ((show t + B_par + D = (t + B_par) + D by ring) ▸ hP_deg)
      have ht_pos_R : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
      have hsqrt_lt : Real.sqrt (Q : ℝ) ≤ 2 * (t : ℝ) := by
        have hQ_lt : Q < (t + 1) ^ 2 := (sq (t + 1)).symm ▸ Nat.lt_succ_sqrt Q
        have hs1 : Real.sqrt (Q : ℝ) ≤ (t : ℝ) + 1 :=
          (Real.sqrt_le_left (by positivity)).mpr (by exact_mod_cast hQ_lt.le)
        linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht_pos]
      have hQ_le : (Q : ℝ) ≤ 2 * Real.sqrt (Q : ℝ) * (t : ℝ) := by
        nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg Q), Real.sqrt_nonneg (Q : ℝ)]
      have hBD_le : 2 * ((B_par : ℝ) + (D : ℝ)) ≤ C₁ * (d : ℝ) := by
        dsimp only [C₁]
        exact_mod_cast (show 2 * (B_par + D) ≤ (6 * (d + 1) * (D + 1) + 4) * d by
          dsimp only [B_par]
          nlinarith [Nat.zero_le (d * D), Nat.zero_le (d * d), Nat.mul_le_mul_right D hd])
      rw [← mul_le_mul_iff_left₀ (mul_pos hd_pos_R ht_pos_R)]
      have hrhs : ((Q : ℝ) / (d : ℝ) + C₁ * Real.sqrt (Q : ℝ)) * ((d : ℝ) * (t : ℝ)) =
          (Q : ℝ) * (t : ℝ) + (C₁ * (d : ℝ)) * (Real.sqrt (Q : ℝ) * (t : ℝ)) := by
        linear_combination (t : ℝ) * (div_mul_cancel₀ (Q : ℝ) hd_pos_R.ne')
      rw [hrhs]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q : ℝ)) ht_pos_R.le,
        show (0 : ℝ) ≤ (B_par : ℝ) + (D : ℝ) by positivity]
    obtain ⟨ζ₀, hζ₀⟩ := exists_primitiveRoot_of_dvd_card_sub_one hdvd
    have hd_ne : NeZero d := ⟨by omega⟩
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := hζ₀.eq_pow_of_pow_eq_one hζ
    let idx₀ : Fin d := ⟨i₀, hi₀_lt⟩
    obtain ⟨hdisj_c, hdisj_Z, hunion⟩ := coset_partition_props (by omega) hdE hζ₀ f
    have hpart_R : ((Finset.univ.filter (fun x : F ↦ f.eval x = 0)).card : ℝ) +
        ∑ i : Fin d, ((stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card : ℝ) = (Q : ℝ) := by
      exact_mod_cast (show (Finset.univ.filter (fun x : F ↦ f.eval x = 0)).card +
          ∑ i : Fin d, (stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card = Q by
        rw [← Finset.card_biUnion fun i _ j _ hij ↦ hdisj_c hij,
          ← Finset.card_union_of_disjoint hdisj_Z, hunion, Finset.card_univ])
    have hZ₀_le : ((Finset.univ.filter (fun x : F ↦ f.eval x = 0)).card : ℝ) ≤ (D : ℝ) := by
      have hsub : Finset.univ.filter (fun x : F ↦ f.eval x = 0) ⊆ f.roots.toFinset :=
        fun x hx ↦ Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hf_monic.ne_zero).mpr (Finset.mem_filter.mp hx).2)
      exact_mod_cast (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f))
    have hsum_diff :
        ∑ i : Fin d, (((stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card : ℝ) - (Q : ℝ) / (d : ℝ)) =
          -((Finset.univ.filter (fun x : F ↦ f.eval x = 0)).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hd_pos_R.ne']
      linarith
    have hsplit_idx := Finset.add_sum_erase Finset.univ
      (fun i : Fin d ↦ ((stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card : ℝ) - (Q : ℝ) / (d : ℝ))
      (Finset.mem_univ idx₀)
    have herase_le : ∑ i ∈ Finset.univ.erase idx₀,
        (((stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card : ℝ) - (Q : ℝ) / (d : ℝ)) ≤
        ((d - 1 : ℕ) : ℝ) * (C₁ * Real.sqrt (Q : ℝ)) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ C₁ * Real.sqrt (Q : ℝ)) fun i _ ↦ ?_).trans_eq ?_
      · linarith [hupper (ζ₀ ^ (i : ℕ))]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idx₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ζ₀ ^ (idx₀ : ℕ) = ζ from hi₀_eq] at hsplit_idx
    have hD_le : (D : ℝ) ≤ ((D + 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by
      nlinarith [show (D : ℝ) ≤ ((D + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ D,
        Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast Fintype.card_pos)]
    have hd_le : ((d - 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show d - 1 ≤ d + 1 by omega)
    have hC₁_nonneg : 0 ≤ C₁ * Real.sqrt (Q : ℝ) := by positivity
    have hlower : (Q : ℝ) / (d : ℝ) - ((stepanovCosetSet f E ζ).card : ℝ) ≤
        stepanovCosetConst d D * Real.sqrt (Q : ℝ) := by
      rw [stepanovCosetConst_def]
      have hmul := mul_le_mul_of_nonneg_right hd_le hC₁_nonneg
      dsimp only [C₁] at hmul herase_le
      linarith
    have hupper_const : ((stepanovCosetSet f E ζ).card : ℝ) - (Q : ℝ) / (d : ℝ) ≤
        stepanovCosetConst d D * Real.sqrt (Q : ℝ) := by
      rw [stepanovCosetConst_def]
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have hup := hupper ζ
      dsimp only [C₁] at hup hC₁_nonneg
      nlinarith
    exact abs_le.mpr ⟨by linarith, hupper_const⟩

/-! ### 5. Main Order-`d` Stepanov Character Sum Bound and Coprime-Degree Corollary -/

/-- **General order-`d` Stepanov multiplicative character sum bound** (Stepanov 1969, Schmidt 1976,
Theorem 2C): for every finite field `F`, every multiplicative character `ψ : MulChar F ℂ` of order
`d = orderOf ψ ≥ 2`, and every monic polynomial `f : Polynomial F` of positive degree that is not a
`q`-th power in `Polynomial F` for any prime `q ∣ orderOf ψ`,
`‖∑ x : F, ψ (f.eval x)‖ ≤ stepanovCharConst (orderOf ψ) f.natDegree * √(Fintype.card F)`. -/
theorem norm_sum_mulChar_eval_le_stepanov {F : Type*} [Field F] [Fintype F]
    {ψ : MulChar F ℂ} (hψ : 2 ≤ orderOf ψ) {f : Polynomial F}
    (hf_monic : f.Monic) (hf_deg : 1 ≤ f.natDegree)
    (hf_npow : ∀ q : ℕ, q.Prime → q ∣ orderOf ψ → ¬ ∃ g : Polynomial F, f = g ^ q) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤
      stepanovCharConst (orderOf ψ) f.natDegree * Real.sqrt (Fintype.card F) := by
  set d : ℕ := orderOf ψ
  set D : ℕ := f.natDegree
  set Q : ℕ := Fintype.card F
  by_cases hQ_small : Q ≤ stepanovThreshold d D
  · have hR₀_le : ((4 * (d + 1) * (D + 2) : ℕ) : ℝ) ≤ stepanovCharConst d D := by
      rw [stepanovCharConst_def]
      have hd_sq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
      have hd3 : d + 1 ≤ (d + 1) ^ 3 := by nlinarith
      exact_mod_cast (show 4 * (d + 1) * (D + 2) ≤ 16 * (d + 1) ^ 3 * (D + 2) by nlinarith)
    have hcard : ‖∑ x : F, ψ (f.eval x)‖ ≤ (Q : ℝ) :=
      (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun x _ ↦ norm_mulChar_apply_le_one ψ (f.eval x)).trans (by simp [Q]))
    exact hcard.trans ((cast_le_mul_sqrt_of_le_threshold hQ_small).trans
      (mul_le_mul_of_nonneg_right hR₀_le (Real.sqrt_nonneg _)))
  · push Not at hQ_small
    classical
    have hdvd : d ∣ Q - 1 := orderOf_mulChar_dvd_card_sub_one ψ
    set E : ℕ := (Q - 1) / d
    have hdE : d * E = Q - 1 := Nat.mul_div_cancel' hdvd
    obtain ⟨g, hg, hord_g⟩ := exists_cyclic_gen_units F
    have hprim_pow : IsPrimitiveRoot (g ^ E) d :=
      IsPrimitiveRoot.pow (Nat.sub_pos_of_lt Fintype.one_lt_card)
        (IsPrimitiveRoot.iff_orderOf.mpr hord_g) ((mul_comm E d).trans hdE).symm
    set ζ₀ : F := ((g ^ E : Fˣ) : F)
    have hζ₀ : IsPrimitiveRoot ζ₀ d := IsPrimitiveRoot.coe_units_iff.mpr hprim_pow
    set ω : ℂ := ψ (g : F)
    have hω_pow_d : ω ^ d = 1 := by
      rw [← ψ.pow_apply_coe d g, pow_orderOf_eq_one, MulChar.one_apply_coe]
    have hω_ne_one : ω ≠ 1 := fun hω1 ↦ by
      have hψ_one : ψ = 1 := MulChar.eq_one_iff.mpr fun u ↦ by
        rcases mem_powers_iff_mem_zpowers.mpr (hg u) with ⟨m, rfl⟩
        rw [Units.val_pow_eq_pow_val, map_pow, show ψ (g : F) = 1 from hω1, one_pow]
      have hord1 : orderOf ψ = 1 := by rw [hψ_one, orderOf_one]
      omega
    have hω_geom : ∑ i : Fin d, ω ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ω ^ i) d]
      have hmul := geom_sum_mul ω d
      rw [hω_pow_d, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne_one)
    have hψ_on_coset : ∀ (i : Fin d), ∀ x ∈ stepanovCosetSet f E (ζ₀ ^ (i : ℕ)),
        ψ (f.eval x) = ω ^ (i : ℕ) := fun i x hx ↦ by
      rcases mem_stepanovCosetSet.mp hx with ⟨hfx_ne, hfx_pow⟩
      obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 (f.eval x) hfx_ne))
      have hfu : f.eval x = (g : F) ^ m := by simpa using (congrArg Units.val hm).symm
      set q_m : ℕ := m / d
      set r_m : ℕ := m % d
      have hm_div : m = d * q_m + r_m := (Nat.div_add_mod m d).symm
      have hpow_E : (f.eval x) ^ E = ζ₀ ^ r_m := by
        have hg_dE : (g : F) ^ (d * E) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hdE, ← hord_g, pow_orderOf_eq_one, Units.val_one]
        calc
          (f.eval x) ^ E = (g : F) ^ ((d * q_m + r_m) * E) := by rw [hfu, ← pow_mul, hm_div]
          _ = ((g : F) ^ (d * E)) ^ q_m * ((g : F) ^ E) ^ r_m := by
            rw [← pow_mul, ← pow_mul, ← pow_add,
              show (d * q_m + r_m) * E = d * E * q_m + E * r_m by ring]
          _ = ζ₀ ^ r_m := by rw [hg_dE, one_pow, one_mul, ← Units.val_pow_eq_pow_val g E]
      have hrem_eq : r_m = (i : ℕ) :=
        hζ₀.pow_inj (Nat.mod_lt m (by omega)) i.isLt (hpow_E.symm.trans hfx_pow)
      rw [hfu, map_pow, hm_div, pow_add, pow_mul, hω_pow_d, one_pow, one_mul, hrem_eq]
    obtain ⟨hdisj_c, hdisj_Z, hunion⟩ := coset_partition_props (by omega) hdE hζ₀ f
    have hsum_decomp : ∑ x : F, ψ (f.eval x) = ∑ i : Fin d,
        ((((stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card : ℝ) - (Q : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ω ^ (i : ℕ) := by
      have hZ0 : ∑ x ∈ Finset.univ.filter (fun x : F ↦ f.eval x = 0), ψ (f.eval x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, ψ.map_zero]
      have hpart : ∑ x : F, ψ (f.eval x) =
          ∑ i : Fin d, (((stepanovCosetSet f E (ζ₀ ^ (i : ℕ))).card : ℂ) * ω ^ (i : ℕ)) := by
        rw [← hunion, Finset.sum_union hdisj_Z,
          Finset.sum_biUnion fun i _ j _ hij ↦ hdisj_c hij, hZ0, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_congr rfl (hψ_on_coset i), Finset.sum_const, nsmul_eq_mul]
      rw [hpart, ← sub_zero (∑ i : Fin d, _),
        ← mul_zero ((((Q : ℝ) / (d : ℝ) : ℝ) : ℂ)), ← hω_geom,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    have hnorm_bound :
        ‖∑ x : F, ψ (f.eval x)‖ ≤ (d : ℝ) * stepanovCosetConst d D * Real.sqrt (Q : ℝ) := by
      rw [hsum_decomp]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ : Fin d ↦ stepanovCosetConst d D * Real.sqrt (Q : ℝ))
          fun i _ ↦ ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hζi : (ζ₀ ^ (i : ℕ)) ^ d = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow]
        have hcos := abs_card_stepanovCosetSet_sub_div_le hψ hdvd hf_monic hf_deg hf_npow hζi
        have hωi : ‖ω ^ (i : ℕ)‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg ω) (norm_mulChar_apply_le_one ψ (g : F))
        have hpos_c : 0 ≤ stepanovCosetConst d D * Real.sqrt (Q : ℝ) :=
          mul_nonneg (stepanovCosetConst_pos d D).le (Real.sqrt_nonneg _)
        exact (mul_le_mul hcos hωi (norm_nonneg _) hpos_c).trans_eq (mul_one _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hconst_le : (d : ℝ) * stepanovCosetConst d D ≤ stepanovCharConst d D := by
      rw [stepanovCosetConst_def, stepanovCharConst_def]
      exact_mod_cast (show d * ((d + 1) * (6 * (d + 1) * (D + 1) + 4) + (D + 1)) ≤
        16 * (d + 1) ^ 3 * (D + 2) by
          nlinarith [Nat.zero_le (d * D), Nat.zero_le (d * d), Nat.zero_le (d ^ 3)])
    exact hnorm_bound.trans (mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _))

/-- **Coprime-degree Stepanov character sum corollary** (Iwaniec–Kowalski, Corollary 11.24): when
`f : Polynomial F` is monic of positive degree coprime to `orderOf ψ ≥ 2`, the Stepanov square-root
bound holds unconditionally. -/
theorem norm_sum_mulChar_eval_le_stepanov_of_coprime {F : Type*} [Field F] [Fintype F]
    {ψ : MulChar F ℂ} (hψ : 2 ≤ orderOf ψ) {f : Polynomial F}
    (hf_monic : f.Monic) (hf_deg : 1 ≤ f.natDegree)
    (hcop : Nat.Coprime f.natDegree (orderOf ψ)) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤
      stepanovCharConst (orderOf ψ) f.natDegree * Real.sqrt (Fintype.card F) := by
  refine norm_sum_mulChar_eval_le_stepanov hψ hf_monic hf_deg fun q hq hqd ⟨g, hfg⟩ ↦ ?_
  have hdeg_eq : f.natDegree = q * g.natDegree := by rw [hfg, Polynomial.natDegree_pow]
  have hq_dvd_gcd : q ∣ Nat.gcd f.natDegree (orderOf ψ) :=
    Nat.dvd_gcd ⟨g.natDegree, hdeg_eq⟩ hqd
  rw [hcop.gcd_eq_one] at hq_dvd_gcd
  exact hq.not_dvd_one hq_dvd_gcd

/-! ### 6. Character Existence, Concrete Witnesses (`ZMod 5`, `ZMod 7`), and Sharpness -/

/-- Over any finite field `F`, for every `d ≥ 1` dividing `Fintype.card F - 1`, there exists a
complex multiplicative character `ψ : MulChar F ℂ` of exact multiplicative order `d`. -/
theorem exists_mulChar_orderOf_eq {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ Fintype.card F - 1) :
    ∃ ψ : MulChar F ℂ, orderOf ψ = d := by
  classical
  have hd_ne : d ≠ 0 := by omega
  have hd_inst : NeZero d := ⟨hd_ne⟩
  obtain ⟨g, hg, hord_g⟩ := exists_cyclic_gen_units F
  have hprim_g : IsPrimitiveRoot g (Fintype.card F - 1) := IsPrimitiveRoot.iff_orderOf.mpr hord_g
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hprim_ω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd_ne
  let uω : ℂˣ := (hprim_ω.isUnit hd_ne).unit
  have huω_val : (uω : ℂ) = ω := IsUnit.unit_spec (hprim_ω.isUnit hd_ne)
  have hprim_uω : IsPrimitiveRoot uω d := IsPrimitiveRoot.coe_units_iff.mp (huω_val ▸ hprim_ω)
  have huω_mod : ∀ n : ℕ, uω ^ (n % d) = uω ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hprim_uω.pow_eq_one, one_pow, one_mul]
  let idx : Fˣ → ZMod d := fun u ↦
    ZMod.castHom hdvd (ZMod d) (hprim_g.zmodEquivZPowers.symm (Additive.ofMul ⟨u, hg u⟩))
  have hidx_mul : ∀ u v : Fˣ, idx (u * v) = idx u + idx v := fun u v ↦ by
    have hsub : (⟨u * v, hg (u * v)⟩ : Subgroup.zpowers g) = ⟨u, hg u⟩ * ⟨v, hg v⟩ :=
      Subtype.ext rfl
    dsimp only [idx]
    rw [hsub, ofMul_mul, map_add, map_add]
  let φ : Fˣ →* ℂˣ :=
    { toFun := fun u ↦ uω ^ (idx u).val
      map_one' := by
        have h0 : idx 1 = 0 := by
          change ZMod.castHom hdvd (ZMod d) (hprim_g.zmodEquivZPowers.symm 0) = 0
          rw [map_zero, map_zero]
        rw [h0, ZMod.val_zero, pow_zero]
      map_mul' := fun u v ↦ by rw [hidx_mul, ZMod.val_add, huω_mod, pow_add] }
  let ψ : MulChar F ℂ := MulChar.ofUnitHom φ
  have hψ_g : ψ (g : F) = ω := by
    have hg1 : (⟨g, hg g⟩ : Subgroup.zpowers g) = ⟨g ^ (1 : ℕ), 1, rfl⟩ :=
      Subtype.ext (pow_one g).symm
    have hidx_g : idx g = ((1 : ℕ) : ZMod d) := by
      dsimp only [idx]
      rw [hg1, hprim_g.zmodEquivZPowers_symm_apply_pow 1, map_natCast]
    change MulChar.ofUnitHom φ (g : F) = ω
    rw [MulChar.ofUnitHom_coe]
    change ((uω ^ (idx g).val : ℂˣ) : ℂ) = ω
    rw [hidx_g, ZMod.val_natCast, huω_mod 1, pow_one, huω_val]
  refine ⟨ψ, (orderOf_eq_iff (by omega)).mpr ⟨?_, ?_⟩⟩
  · ext u
    rw [ψ.pow_apply_coe, MulChar.one_apply_coe]
    change (MulChar.ofUnitHom φ (u : F)) ^ d = 1
    rw [MulChar.ofUnitHom_coe, ← Units.val_pow_eq_pow_val]
    change (((uω ^ (idx u).val) ^ d : ℂˣ) : ℂ) = 1
    rw [← pow_mul, mul_comm, pow_mul, hprim_uω.pow_eq_one, one_pow, Units.val_one]
  · intro m hm_lt hm_pos heq
    have hval := congrArg (fun χ : MulChar F ℂ ↦ χ (g : F)) heq
    rw [ψ.pow_apply_coe m g, MulChar.one_apply_coe, hψ_g] at hval
    exact hprim_ω.pow_ne_one_of_pos_of_lt hm_pos.ne' hm_lt hval

private lemma not_exists_pow_X_pow_add_C {R : Type*} [CommRing R] {r q : ℕ} (hr : 1 ≤ r)
    {a : R} (ha : ∀ y : R, a ≠ y ^ q) :
    ¬ ∃ g : Polynomial R, X ^ r + Polynomial.C a = g ^ q := fun ⟨g, hfg⟩ ↦ by
  have hev := congrArg (Polynomial.eval (0 : R)) hfg
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
    zero_add, Polynomial.eval_C, Polynomial.eval_pow] at hev
  exact ha (g.eval 0) hev

/-- **Concrete quartic Stepanov witness on `ZMod 5`** with `orderOf ψ = 4` and `f = X ^ 2 + C 2`. -/
theorem exists_quartic_stepanov_witness_zmod5 :
    ∃ (_ : Fact (Nat.Prime 5)) (ψ : MulChar (ZMod 5) ℂ),
      orderOf ψ = 4 ∧ (X ^ 2 + Polynomial.C (2 : ZMod 5)).Monic ∧
      (X ^ 2 + Polynomial.C (2 : ZMod 5)).natDegree = 2 ∧
      (∀ q : ℕ, q.Prime → q ∣ orderOf ψ →
        ¬ ∃ g : Polynomial (ZMod 5), X ^ 2 + Polynomial.C (2 : ZMod 5) = g ^ q) ∧
      ‖∑ x : ZMod 5, ψ ((X ^ 2 + Polynomial.C (2 : ZMod 5)).eval x)‖ ≤
        stepanovCharConst 4 2 * Real.sqrt 5 := by
  have hnsq : ∀ y : ZMod 5, (2 : ZMod 5) ≠ y ^ 2 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  obtain ⟨ψ, hψ_ord⟩ :=
    exists_mulChar_orderOf_eq (F := ZMod 5) (d := 4) (by decide) (by rw [hcard5])
  have hf_monic : (X ^ 2 + Polynomial.C (2 : ZMod 5)).Monic :=
    Polynomial.monic_X_pow_add_C (2 : ZMod 5) (by decide)
  have hf_deg : (X ^ 2 + Polynomial.C (2 : ZMod 5)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C
  have hf_npow : ∀ q : ℕ, q.Prime → q ∣ orderOf ψ →
      ¬ ∃ g : Polynomial (ZMod 5), X ^ 2 + Polynomial.C (2 : ZMod 5) = g ^ q := by
    rw [hψ_ord]
    intro q hq hq4
    have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hq4
    have hge : 2 ≤ q := hq.two_le
    have hq2 : q = 2 := by
      interval_cases q
      · rfl
      · exact ((by decide : ¬ 3 ∣ 4) hq4).elim
      · exact ((by decide : ¬ Nat.Prime 4) hq).elim
    subst hq2
    exact not_exists_pow_X_pow_add_C (by decide) hnsq
  have hbound := norm_sum_mulChar_eval_le_stepanov
    (by omega : 2 ≤ orderOf ψ) hf_monic (by omega) hf_npow
  rw [hψ_ord, hf_deg, hcard5, Nat.cast_ofNat] at hbound
  exact ⟨hp5, ψ, hψ_ord, hf_monic, hf_deg, hf_npow, hbound⟩

/-- **Concrete cubic Stepanov witness on `ZMod 7`** with `orderOf ψ = 3` and `f = X ^ 3 + C 2`. -/
theorem exists_cubic_stepanov_witness_zmod7 :
    ∃ (_ : Fact (Nat.Prime 7)) (ψ : MulChar (ZMod 7) ℂ),
      orderOf ψ = 3 ∧ (X ^ 3 + Polynomial.C (2 : ZMod 7)).Monic ∧
      (X ^ 3 + Polynomial.C (2 : ZMod 7)).natDegree = 3 ∧
      (∀ q : ℕ, q.Prime → q ∣ orderOf ψ →
        ¬ ∃ g : Polynomial (ZMod 7), X ^ 3 + Polynomial.C (2 : ZMod 7) = g ^ q) ∧
      ‖∑ x : ZMod 7, ψ ((X ^ 3 + Polynomial.C (2 : ZMod 7)).eval x)‖ ≤
        stepanovCharConst 3 3 * Real.sqrt 7 := by
  have hncube : ∀ y : ZMod 7, (2 : ZMod 7) ≠ y ^ 3 := by decide
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  obtain ⟨ψ, hψ_ord⟩ := exists_mulChar_orderOf_eq (F := ZMod 7) (d := 3) (by decide)
    (hcard7.symm ▸ ⟨2, rfl⟩)
  have hf_monic : (X ^ 3 + Polynomial.C (2 : ZMod 7)).Monic :=
    Polynomial.monic_X_pow_add_C (2 : ZMod 7) (by decide)
  have hf_deg : (X ^ 3 + Polynomial.C (2 : ZMod 7)).natDegree = 3 :=
    Polynomial.natDegree_X_pow_add_C
  have hf_npow : ∀ q : ℕ, q.Prime → q ∣ orderOf ψ →
      ¬ ∃ g : Polynomial (ZMod 7), X ^ 3 + Polynomial.C (2 : ZMod 7) = g ^ q := by
    rw [hψ_ord]
    intro q hq hq3
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hq3
    have hge : 2 ≤ q := hq.two_le
    have hq_eq3 : q = 3 := by
      interval_cases q
      · exact ((by decide : ¬ 2 ∣ 3) hq3).elim
      · rfl
    subst hq_eq3
    exact not_exists_pow_X_pow_add_C (by decide) hncube
  have hbound := norm_sum_mulChar_eval_le_stepanov
    (by omega : 2 ≤ orderOf ψ) hf_monic (by omega) hf_npow
  rw [hψ_ord, hf_deg, hcard7, Nat.cast_ofNat] at hbound
  exact ⟨hp7, ψ, hψ_ord, hf_monic, hf_deg, hf_npow, hbound⟩

/-- **Exact failure identity for `d`-th power polynomials**: for `f = X ^ d` with `1 ≤ d` and
`ψ ^ d = 1`, the character sum over `F` evaluates identically to `Fintype.card F - 1`. -/
theorem sum_mulChar_eval_X_pow_eq_card_sub_one {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (hψd : ψ ^ d = 1) :
    ∑ x : F, ψ (((X : Polynomial F) ^ d).eval x) = (Fintype.card F : ℂ) - 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun x : F ↦ ψ (((X : Polynomial F) ^ d).eval x))
    (Finset.mem_univ (0 : F))]
  have h0 : ψ (((X : Polynomial F) ^ d).eval (0 : F)) = 0 := by
    rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), ψ.map_zero]
  have hrest : ∀ x ∈ Finset.univ.erase (0 : F),
      ψ (((X : Polynomial F) ^ d).eval x) = 1 := fun x hx ↦ by
    let u : Fˣ := Units.mk0 x (Finset.mem_erase.mp hx).1
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    change ψ ((u : F) ^ d) = 1
    rw [map_pow, ← ψ.pow_apply_coe d u, hψd, MulChar.one_apply_coe]
  rw [h0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- **Sharpness counterexample against omitting `q`-th-power-freeness**: for every `C : ℝ`, there
exist a prime `p`, a quadratic character `ψ : MulChar (ZMod p) ℂ` of order `2`, and `f = X ^ 2`
such that `C * √(Fintype.card (ZMod p)) < ‖∑ x : ZMod p, ψ (f.eval x)‖`. -/
theorem exists_prime_norm_sum_mulChar_sq_gt (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ψ : MulChar (ZMod p) ℂ),
      orderOf ψ = 2 ∧ ((X : Polynomial (ZMod p)) ^ 2).Monic ∧
      1 ≤ ((X : Polynomial (ZMod p)) ^ 2).natDegree ∧
      C * Real.sqrt (Fintype.card (ZMod p)) <
        ‖∑ x : ZMod p, ψ (((X : Polynomial (ZMod p)) ^ 2).eval x)‖ := by
  set M₀ : ℕ := Nat.ceil (max 0 C) + 4
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M₀ ^ 2)
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt4 : 16 ≤ p := (show 16 ≤ M₀ ^ 2 by nlinarith [show 4 ≤ M₀ by omega]).trans hp_ge
  let ψ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hchar_ne2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    omega
  have hψ_sq : ψ ^ 2 = 1 :=
    ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one
  have hψ_ne1 : ψ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar_ne2)
  have hψ_ord : orderOf ψ = 2 := by
    refine (orderOf_eq_iff (by decide)).mpr ⟨hψ_sq, fun m hm_lt hm_pos ↦ ?_⟩
    rw [show m = 1 by omega, pow_one]
    exact hψ_ne1
  have hf_deg : 1 ≤ ((X : Polynomial (ZMod p)) ^ 2).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    decide
  have hsum_eq := sum_mulChar_eval_X_pow_eq_card_sub_one ψ (d := 2) (by decide) hψ_sq
  have hcard_p : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard_p] at hsum_eq
  have hnorm_eq : ‖∑ x : ZMod p, ψ (((X : Polynomial (ZMod p)) ^ 2).eval x)‖ = (p : ℝ) - 1 := by
    have hp_sub : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum_eq, hp_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    linarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (show 1 ≤ p by omega)]
  refine ⟨p, hp_fact, ψ, hψ_ord, Polynomial.monic_X_pow 2, hf_deg, ?_⟩
  rw [hcard_p, hnorm_eq]
  have hsqrt_ge : (M₀ : ℝ) ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hp_ge)
  have hC_lt_M : C + 2 ≤ (M₀ : ℝ) := by
    have h1 : C ≤ (Nat.ceil (max 0 C) : ℝ) := (le_max_right 0 C).trans (Nat.le_ceil _)
    dsimp only [M₀]
    push_cast
    linarith
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast (show 4 ^ 2 ≤ p by omega))
  nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg p)]

end MultiplicativeShiftSum
