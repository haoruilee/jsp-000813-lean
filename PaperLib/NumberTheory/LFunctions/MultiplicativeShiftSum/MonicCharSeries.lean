module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Monic Polynomial Character $L$-Series and Galois-Field Trace Identity

This module formalizes the monic polynomial character $L$-series over $\mathbb{F}_p[X]$
(`ZMod p`), Lagrange interpolation degree truncation at `S.card`, and the Galois-field
logarithmic-derivative trace identity associated with multiplicative character shift products
$\prod_{s \in S} \chi(x + s)^{e(s)}$ (A. Weil, *Proc. Nat. Acad. Sci. U.S.A.* 34, 1948,
204–207, W. M. Schmidt, *Equations over Finite Fields*, Lecture Notes in Mathematics 536,
Springer, 1976, Chapter II, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS
Colloquium Publications 53, 2004, §11.7 and §12.4).

## Mathematical overview

1. **Monic polynomials of fixed degree (`monicPolys`)**: for $p, n \in \mathbb{N}$,
   `monicPolys p n` is the finite set of monic polynomials in `(ZMod p)[X]` of `natDegree = n`.
   We establish `monicPolys p 0 = {1}`, `(monicPolys p n).card = p ^ n` for $p \ge 2$, the
   degree-$1$ equivalence `monicPolysOneEquiv : ZMod p ≃ monicPolys p 1` sending
   $x \mapsto X - C(x)$, and the filtered subset `monicIrredPolys p d` of monic irreducibles.
2. **Multiplicative shift polynomial weight (`shiftPolyWeight`)**: for a multiplicative character
   $\chi : \mathrm{MulChar}\ (\mathbb{Z}/p\mathbb{Z})\ \mathbb{C}$, a shift set
   $S \subseteq \mathbb{Z}/p\mathbb{Z}$, and exponents $e : \mathbb{Z}/p\mathbb{Z} \to \mathbb{N}$,
   $$w(g) = \prod_{s \in S} \chi\bigl((-1)^{\deg g}\, g(-s)\bigr)^{e(s)}$$
   satisfies $w(1) = 1$, $\|w(g)\| \le 1$, and complete multiplicativity
   $w(g_1 g_2) = w(g_1)\,w(g_2)$ on monic polynomials.
3. **Degree-$1$ shift sum and Lagrange truncation (`sum_monicPolys_eq_zero_of_card_le`)**: at
   degree $1$, $\sum_{g \in \mathcal{M}_1} w(g) = \sum_{x \in \mathbb{Z}/p\mathbb{Z}}
   \prod_{s \in S} \chi(x + s)^{e(s)}$. Whenever $p$ is prime and $\chi^{e(s_0)} \neq 1$ for
   some $s_0 \in S$, decomposing monic polynomials modulo $\prod_{s \in S} (X + C(s))$ via
   Lagrange interpolation shows $\sum_{g \in \mathcal{M}_k} w(g) = 0$ for every $k \ge |S|$.
4. **Polynomial $L$-function and logarithmic-derivative trace identity**: the formal series
   `monicCharSeries` truncates to the polynomial `monicCharLPoly` of degree at most $|S| - 1$,
   and grouping elements of `GaloisField p n` by minimal polynomial over `ZMod p` together with
   unique factorization in `(ZMod p)[X]` proves `monicCharLPoly_mul_trace_powerSeries` under
   standard Lean axioms:
   $$L(T) \sum_{n \ge 1} t_n T^n = T\, L'(T).$$
5. **Concrete witnesses and sharpness**: unconditional evaluations for the quadratic character
   `quadMulChar` modulo $5$ and modulo $7$, together with sharpness counterexamples when
   $S = \emptyset$, when $\chi^{e(s)} = 1$ on $S$, and at degree $k = |S| - 1$.

## Main declarations

* `MultiplicativeShiftSum.monicPolys`, `MultiplicativeShiftSum.monicPolysOneEquiv`,
  `MultiplicativeShiftSum.monicIrredPolys`: monic and monic irreducible polynomials of fixed
  degree over `ZMod p`.
* `MultiplicativeShiftSum.shiftPolyWeight`, `MultiplicativeShiftSum.shiftPolyWeight_mul`,
  `MultiplicativeShiftSum.norm_shiftPolyWeight_le_one`: completely multiplicative shift weight.
* `MultiplicativeShiftSum.sum_monicPolys_one_eq`,
  `MultiplicativeShiftSum.sum_monicPolys_eq_zero_of_card_le`: degree-$1$ character shift sum and
  Lagrange vanishing for all $k \ge |S|$.
* `MultiplicativeShiftSum.monicCharSeries`, `MultiplicativeShiftSum.monicCharLPoly`,
  `MultiplicativeShiftSum.monicCharExtTrace`,
  `MultiplicativeShiftSum.monicCharLPoly_coeff_zero`,
  `MultiplicativeShiftSum.monicCharLPoly_natDegree_le`,
  `MultiplicativeShiftSum.monicCharLPoly_coeff_one`,
  `MultiplicativeShiftSum.monicCharLPoly_mul_trace_powerSeries`: polynomial $L$-function and
  Galois-field logarithmic-derivative power-series identity.
* `MultiplicativeShiftSum.quadMulChar`,
  `MultiplicativeShiftSum.witness_monicCharLPoly_mod_five`,
  `MultiplicativeShiftSum.witness_monicCharLPoly_mod_seven`,
  `MultiplicativeShiftSum.sum_monicPolys_empty_ne_zero`,
  `MultiplicativeShiftSum.sum_monicPolys_even_exp_mod_five_ne_zero`: concrete witnesses on
  `ZMod 5` and `ZMod 7` and sharpness counterexamples.
-/

@[expose] public section

open Finset Polynomial
open scoped IntermediateField

namespace MultiplicativeShiftSum

/-! ### 1. Monic polynomials and monic irreducibles of fixed degree over `ZMod p` -/

private lemma coeff_X_pow_add_monomial_lt {p n : ℕ} (c : Fin n → ZMod p) (i : Fin n) :
    (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)).coeff (i : ℕ) = c i := by
  rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h i.isLt.ne, zero_add,
    finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]

private lemma coeff_X_pow_add_monomial_self {p n : ℕ} (c : Fin n → ZMod p) :
    (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)).coeff n = 1 := by
  rw [coeff_add, coeff_X_pow_self, finsetSum_coeff]
  have hsum : ∑ j : Fin n, (Polynomial.monomial (j : ℕ) (c j)).coeff n = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h j.isLt.ne]
  rw [hsum, add_zero]

private lemma coeff_X_pow_add_monomial_gt {p n : ℕ} (c : Fin n → ZMod p) {k : ℕ} (hk : n < k) :
    (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)).coeff k = 0 := by
  rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne', zero_add,
    finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_monomial, Finsupp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (j.isLt.trans hk).ne]

private lemma monic_and_natDegree_X_pow_add_monomial {m n : ℕ} (c : Fin n → ZMod (m + 2)) :
    (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)).Monic ∧
      (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)).natDegree = n := by
  have h_fact : Fact (1 < m + 2) := ⟨Nat.one_lt_succ_succ m⟩
  set g := Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)
  have hdeg_le : g.natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_X_pow_add_monomial_gt c hk
  have hcoeff_n : g.coeff n = 1 := coeff_X_pow_add_monomial_self c
  have hdeg : g.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (hcoeff_n ▸ one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff_n], hdeg⟩

private lemma X_pow_add_monomial_coeff_eq {m n : ℕ} {g : Polynomial (ZMod (m + 2))}
    (hg_mon : g.Monic) (hg_deg : g.natDegree = n) :
    Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (g.coeff (j : ℕ)) = g := by
  ext k
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · exact coeff_X_pow_add_monomial_lt (fun j : Fin n ↦ g.coeff (j : ℕ)) ⟨k, hlt⟩
  · rw [coeff_X_pow_add_monomial_self, ← hg_deg, ← leadingCoeff, hg_mon.leadingCoeff]
  · rw [coeff_X_pow_add_monomial_gt _ hgt, coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hgt)]

/-- Finite set of all monic polynomials in `(ZMod p)[X]` of `natDegree = n` (returning `{1}` at
`n = 0` and `∅` at `n ≥ 1` in the degenerate moduli `p = 0` and `p = 1`). -/
noncomputable def monicPolys (p n : ℕ) : Finset (Polynomial (ZMod p)) :=
  match p, n with
  | 0, 0 => {1}
  | 0, _ + 1 => ∅
  | 1, 0 => {1}
  | 1, _ + 1 => ∅
  | m + 2, n =>
    Finset.univ.image fun c : Fin n → ZMod (m + 2) ↦
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)

/-- Definitional unfolding of `monicPolys`. -/
theorem monicPolys_def (p n : ℕ) :
    monicPolys p n =
      match p, n with
      | 0, 0 => {1}
      | 0, _ + 1 => ∅
      | 1, 0 => {1}
      | 1, _ + 1 => ∅
      | m + 2, n =>
        Finset.univ.image fun c : Fin n → ZMod (m + 2) ↦
          Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j) := rfl

/-- At degree `0`, `monicPolys p 0` consists solely of the constant monic polynomial `1`. -/
@[simp]
theorem monicPolys_zero (p : ℕ) : monicPolys p 0 = {1} := by
  rcases p with _ | _ | m
  · simp [monicPolys]
  · simp [monicPolys]
  · ext g
    simp only [monicPolys, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ by simpa using hc.symm, fun hg ↦ ⟨Fin.elim0, by simpa using hg.symm⟩⟩

/-- For every nonzero modulus `p`, `monicPolys p n` consists precisely of the monic polynomials in
`(ZMod p)[X]` of `natDegree = n`. -/
theorem mem_monicPolys_iff {p n : ℕ} [inst : NeZero p] {g : Polynomial (ZMod p)} :
    g ∈ monicPolys p n ↔ g.Monic ∧ g.natDegree = n := by
  rcases p with _ | _ | m
  · exact absurd rfl inst.out
  · have hsub : Subsingleton (ZMod (0 + 1)) := inferInstanceAs (Subsingleton (ZMod 1))
    rcases n with _ | k
    · rw [show g = 1 from (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun _ ↦
      Subsingleton.elim _ _]
      simp [monic_one,
        natDegree_one]
    · rw [show g = 0 from (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun _ ↦
      Subsingleton.elim _ _]
      simp [monicPolys]
  · simp only [monicPolys, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ monic_and_natDegree_X_pow_add_monomial c,
      fun ⟨hm, hd⟩ ↦ ⟨fun j ↦ g.coeff (j : ℕ), X_pow_add_monomial_coeff_eq hm hd⟩⟩

/-- Every element of `monicPolys p n` (`p ≠ 0`) is monic. -/
theorem monic_of_mem_monicPolys {p n : ℕ} [NeZero p] {g : Polynomial (ZMod p)}
    (hg : g ∈ monicPolys p n) : g.Monic := (mem_monicPolys_iff.mp hg).1

/-- Every element of `monicPolys p n` (`p ≠ 0`) has `natDegree = n`. -/
theorem natDegree_of_mem_monicPolys {p n : ℕ} [NeZero p] {g : Polynomial (ZMod p)}
    (hg : g ∈ monicPolys p n) : g.natDegree = n := (mem_monicPolys_iff.mp hg).2

/-- For every modulus `p ≥ 2` and degree `n`, there are `p ^ n` monic polynomials of degree `n`
over `ZMod p`. -/
theorem card_monicPolys {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : (monicPolys p n).card = p ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hinj : Function.Injective (fun c : Fin n → ZMod (m + 2) ↦
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial (j : ℕ) (c j)) := fun c₁ c₂ h ↦ by
    dsimp only at h
    exact funext fun i ↦ by
      rw [← coeff_X_pow_add_monomial_lt c₁ i, h, coeff_X_pow_add_monomial_lt c₂ i]
  simp [monicPolys, Finset.card_image_of_injective _ hinj, ZMod.card]

/-- For every modulus `p ≥ 2` and degree `n`, `monicPolys p n` is nonempty. -/
theorem monicPolys_nonempty {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : (monicPolys p n).Nonempty := by
  rw [← Finset.card_pos, card_monicPolys hp n]
  exact pow_pos (by omega) n

/-- Canonical bijection `ZMod p ≃ monicPolys p 1` for `p ≥ 2`, sending `x : ZMod p` to the linear
monic polynomial `X - C x`. -/
noncomputable def monicPolysOneEquiv {p : ℕ} (hp : 2 ≤ p) : ZMod p ≃ monicPolys p 1 where
  toFun x := ⟨Polynomial.X - Polynomial.C x, by
    have hp_ne : NeZero p := ⟨by omega⟩
    have hp_fact : Fact (1 < p) := ⟨by omega⟩
    exact mem_monicPolys_iff.mpr ⟨monic_X_sub_C x, natDegree_X_sub_C x⟩⟩
  invFun g := -(g : Polynomial (ZMod p)).coeff 0
  left_inv x := by simp [coeff_X, coeff_C]
  right_inv g := by
    have hp_ne : NeZero p := ⟨by omega⟩
    obtain ⟨hf_mon, hf_deg⟩ := mem_monicPolys_iff.mp g.2
    have hcoeff1 : (g : Polynomial (ZMod p)).coeff 1 = 1 :=
      (congr_arg (g : Polynomial (ZMod p)).coeff hf_deg.symm).trans hf_mon.leadingCoeff
    ext k
    change (Polynomial.X - Polynomial.C (-(g : Polynomial (ZMod p)).coeff 0)).coeff k =
      (g : Polynomial (ZMod p)).coeff k
    simp only [coeff_sub, coeff_X, coeff_C]
    rcases k with _ | _ | k
    · simp
    · simpa using hcoeff1.symm
    · have h0 : (g : Polynomial (ZMod p)).coeff (k + 1 + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (hf_deg.trans_lt (Nat.one_lt_succ_succ k))
      simp [h0]

/-- Definitional unfolding of `monicPolysOneEquiv`. -/
theorem monicPolysOneEquiv_def {p : ℕ} (hp : 2 ≤ p) (x : ZMod p) :
    ((monicPolysOneEquiv hp x : monicPolys p 1) : Polynomial (ZMod p)) =
      Polynomial.X - Polynomial.C x := rfl

/-- Applying `monicPolysOneEquiv` sends `x` to `X - C x`. -/
theorem monicPolysOneEquiv_apply {p : ℕ} (hp : 2 ≤ p) (x : ZMod p) :
    ((monicPolysOneEquiv hp x : monicPolys p 1) : Polynomial (ZMod p)) =
      Polynomial.X - Polynomial.C x := rfl

/-- The inverse of `monicPolysOneEquiv` sends a linear monic polynomial `g` to `-g.coeff 0`. -/
theorem monicPolysOneEquiv_symm_apply {p : ℕ} (hp : 2 ≤ p) (g : monicPolys p 1) :
    (monicPolysOneEquiv hp).symm g = -(g : Polynomial (ZMod p)).coeff 0 := rfl

/-- Finite set of monic irreducible polynomials in `(ZMod p)[X]` of `natDegree = d`. -/
noncomputable def monicIrredPolys (p d : ℕ) : Finset (Polynomial (ZMod p)) :=
  @Finset.filter _ Irreducible (Classical.decPred Irreducible) (monicPolys p d)

/-- Definitional unfolding of `monicIrredPolys`. -/
theorem monicIrredPolys_def (p d : ℕ) :
    monicIrredPolys p d =
      @Finset.filter _ Irreducible (Classical.decPred Irreducible) (monicPolys p d) := rfl

/-- No constant polynomial of degree `0` is irreducible, so `monicIrredPolys p 0 = ∅`. -/
@[simp]
theorem monicIrredPolys_zero (p : ℕ) : monicIrredPolys p 0 = ∅ := by
  ext g
  simp only [monicIrredPolys, monicPolys_zero, Finset.mem_filter, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact not_irreducible_one

/-- Membership characterization for `monicIrredPolys p d` (`p ≠ 0`). -/
theorem mem_monicIrredPolys_iff {p d : ℕ} [NeZero p] {q : Polynomial (ZMod p)} :
    q ∈ monicIrredPolys p d ↔ q.Monic ∧ q.natDegree = d ∧ Irreducible q := by
  simp only [monicIrredPolys, Finset.mem_filter, mem_monicPolys_iff, and_assoc]

/-! ### 2. Multiplicative shift polynomial weight and complete multiplicativity -/

/-- Multiplicative shift polynomial weight associated with a multiplicative character
`χ : MulChar (ZMod p) ℂ`, finite shift set `S : Finset (ZMod p)`, and exponent profile
`e : ZMod p → ℕ`: `w(g) = ∏ s ∈ S, χ ((-1) ^ g.natDegree * g.eval (-s)) ^ e s`. -/
noncomputable def shiftPolyWeight {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) (g : Polynomial (ZMod p)) : ℂ :=
  ∏ s ∈ S, χ ((-1 : ZMod p) ^ g.natDegree * g.eval (-s)) ^ e s

/-- Definitional unfolding of `shiftPolyWeight`. -/
theorem shiftPolyWeight_def {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) (g : Polynomial (ZMod p)) :
    shiftPolyWeight χ S e g =
      ∏ s ∈ S, χ ((-1 : ZMod p) ^ g.natDegree * g.eval (-s)) ^ e s := rfl

/-- At `g = 1`, `shiftPolyWeight χ S e 1 = 1`. -/
@[simp]
theorem shiftPolyWeight_one {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) : shiftPolyWeight χ S e 1 = 1 := by
  simp [shiftPolyWeight, natDegree_one]

/-- Over the empty shift set `S = ∅`, `shiftPolyWeight χ ∅ e g = 1`. -/
@[simp]
theorem shiftPolyWeight_empty {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (e : ZMod p → ℕ) (g : Polynomial (ZMod p)) : shiftPolyWeight χ ∅ e g = 1 := by
  simp [shiftPolyWeight]

/-- At a linear monic polynomial `X - C x` (`p ≥ 2`), `shiftPolyWeight` recovers the shifted
multiplicative character product `∏ s ∈ S, χ (x + s) ^ e s`. -/
theorem shiftPolyWeight_X_sub_C {p : ℕ} (hp : 2 ≤ p) (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) (x : ZMod p) :
    shiftPolyWeight χ S e (Polynomial.X - Polynomial.C x) = ∏ s ∈ S, χ (x + s) ^ e s := by
  have hp_fact : Fact (1 < p) := ⟨by omega⟩
  rw [shiftPolyWeight, natDegree_X_sub_C, pow_one]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have heval : (-1 : ZMod p) * (Polynomial.X - Polynomial.C x).eval (-s) = x + s := by
    simp only [eval_sub, eval_X, eval_C]
    ring
  rw [heval]

private lemma norm_mulChar_zmod_le_one {p : ℕ} (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rcases p with _ | m
    · let x : ℤ := (u : ZMod 0)
      have hx2 : x ^ 2 = 1 := by
        rcases Int.isUnit_iff.mp (u.isUnit : IsUnit x) with h1 | h1
        · exact (congrArg (fun y : ℤ ↦ y ^ 2) h1).trans (by decide)
        · exact (congrArg (fun y : ℤ ↦ y ^ 2) h1).trans (by decide)
      have hu2 : (u : ZMod 0) ^ 2 = 1 := hx2
      have hpow : χ (u : ZMod 0) ^ 2 = 1 := by rw [← map_pow, hu2, map_one]
      exact (Complex.norm_eq_one_of_pow_eq_one hpow (by decide)).le
    · have hpow : χ (u : ZMod (m + 1)) ^ Fintype.card (ZMod (m + 1))ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero).le
  · rw [χ.map_nonunit ha, norm_zero]
    exact zero_le_one

/-- Every polynomial weight `shiftPolyWeight χ S e g` lies in the closed unit disk `‖w(g)‖ ≤ 1`. -/
theorem norm_shiftPolyWeight_le_one {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) (g : Polynomial (ZMod p)) :
    ‖shiftPolyWeight χ S e g‖ ≤ 1 := by
  classical
  rw [shiftPolyWeight]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, norm_mul, norm_pow]
    have h1 : ‖χ ((-1 : ZMod p) ^ g.natDegree * g.eval (-a))‖ ^ e a ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_mulChar_zmod_le_one χ _)
    simpa only [mul_one] using mul_le_mul h1 ih (norm_nonneg _) zero_le_one

/-- Complete multiplicativity of `shiftPolyWeight` on monic polynomials: for monic `g₁` and `g₂`,
`shiftPolyWeight χ S e (g₁ * g₂) = shiftPolyWeight χ S e g₁ * shiftPolyWeight χ S e g₂`. -/
theorem shiftPolyWeight_mul {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) {g₁ g₂ : Polynomial (ZMod p)}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) :
    shiftPolyWeight χ S e (g₁ * g₂) =
      shiftPolyWeight χ S e g₁ * shiftPolyWeight χ S e g₂ := by
  simp only [shiftPolyWeight, hg₁.natDegree_mul hg₂, pow_add, eval_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hmul :
      (-1 : ZMod p) ^ g₁.natDegree * (-1 : ZMod p) ^ g₂.natDegree *
          (g₁.eval (-s) * g₂.eval (-s)) =
        ((-1 : ZMod p) ^ g₁.natDegree * g₁.eval (-s)) *
          ((-1 : ZMod p) ^ g₂.natDegree * g₂.eval (-s)) := by ring
  rw [hmul, map_mul, mul_pow]

/-- Power multiplicativity of `shiftPolyWeight` on monic polynomials. -/
theorem shiftPolyWeight_pow {p : ℕ} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) {g : Polynomial (ZMod p)}
    (hg : g.Monic) (m : ℕ) :
    shiftPolyWeight χ S e (g ^ m) = shiftPolyWeight χ S e g ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, shiftPolyWeight_mul χ S e (hg.pow m) hg, ih, pow_succ]

/-- Finite-product multiplicativity of `shiftPolyWeight` over families of monic polynomials. -/
theorem shiftPolyWeight_prod {p : ℕ} {ι : Type*} (χ : MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (e : ZMod p → ℕ) (I : Finset ι) (f : ι → Polynomial (ZMod p))
    (hf : ∀ i ∈ I, (f i).Monic) :
    shiftPolyWeight χ S e (∏ i ∈ I, f i) = ∏ i ∈ I, shiftPolyWeight χ S e (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have ha_mon : (f a).Monic := hf a (Finset.mem_insert_self a J)
    have hJ_mon : ∀ i ∈ J, (f i).Monic := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      shiftPolyWeight_mul χ S e ha_mon (monic_prod_of_monic J f hJ_mon), ih hJ_mon]

/-! ### 3. Degree-1 trace and Lagrange interpolation vanishing for `k ≥ S.card` -/

/-- For any modulus `p ≥ 2`, summing `shiftPolyWeight` over `monicPolys p 1` recovers the linear
shift sum `∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s`. -/
theorem sum_monicPolys_one_eq_of_two_le {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    ∑ g ∈ monicPolys p 1, shiftPolyWeight χ S e g =
      ∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s := by
  rw [← Finset.sum_coe_sort (monicPolys p 1), ← Equiv.sum_comp (monicPolysOneEquiv hp)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [monicPolysOneEquiv_apply, shiftPolyWeight_X_sub_C hp]

/-- For prime `p`, summing `shiftPolyWeight` over monic linear polynomials in `monicPolys p 1`
recovers the character shift sum `∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s`. -/
theorem sum_monicPolys_one_eq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    ∑ g ∈ monicPolys p 1, shiftPolyWeight χ S e g =
      ∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s :=
  sum_monicPolys_one_eq_of_two_le (Nat.Prime.two_le Fact.out) χ S e

private lemma sum_zmod_mul_pow_eq_zero {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} {m : ℕ} (hχ : χ ^ m ≠ 1) (c : ZMod p) (hc : c ≠ 0) :
    ∑ y : ZMod p, χ (c * y) ^ m = 0 := by
  have hm : m ≠ 0 := fun h0 ↦ hχ (h0 ▸ pow_zero χ)
  have hbij : ∑ y : ZMod p, χ (c * y) ^ m = ∑ z : ZMod p, χ z ^ m :=
    Equiv.sum_comp (Equiv.mulLeft₀ c hc) fun z ↦ χ z ^ m
  have hpow : ∑ z : ZMod p, χ z ^ m = ∑ z : ZMod p, (χ ^ m) z :=
    Finset.sum_congr rfl fun z _ ↦ (MulChar.pow_apply' χ hm z).symm
  rw [hbij, hpow]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- **Lagrange interpolation vanishing above `S.card`**: for prime `p`, whenever there exists
`s₀ ∈ S` such that `χ ^ (e s₀) ≠ 1`, the degree-`k` character sum over `monicPolys p k` vanishes
identically for every `k ≥ S.card`. -/
theorem sum_monicPolys_eq_zero_of_card_le {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) {k : ℕ} (hk : S.card ≤ k) :
    ∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g = 0 := by
  classical
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := h_nontriv
  set P : Polynomial (ZMod p) := ∏ s ∈ S, (Polynomial.X + Polynomial.C s)
  have hP_mon : P.Monic := monic_prod_of_monic S _ fun s _ ↦ monic_X_add_C s
  have hP_deg : P.natDegree = S.card := by
    simpa using natDegree_prod_of_monic S _ fun s _ ↦ monic_X_add_C s
  have hP_eval : ∀ s ∈ S, P.eval (-s) = 0 := fun s hs ↦
    (eval_prod S _ (-s)).trans (Finset.prod_eq_zero hs (by simp))
  set node : ↥S → ZMod p := fun s ↦ -(s : ZMod p)
  have hnode_inj : Set.InjOn node ↑(Finset.univ : Finset ↥S) :=
    fun _ _ _ _ h ↦ Subtype.ext (neg_injective h)
  set Φ : Polynomial (ZMod p) × (↥S → ZMod p) → Polynomial (ZMod p) :=
    fun qv ↦ qv.1 * P + Lagrange.interpolate Finset.univ node qv.2
  have hΦ_eval : ∀ (q : Polynomial (ZMod p)) (v : ↥S → ZMod p) (s : ZMod p) (hs : s ∈ S),
      (Φ (q, v)).eval (-s) = v ⟨s, hs⟩ := fun q v s hs ↦ by
    simp only [Φ, eval_add, eval_mul, hP_eval s hs, mul_zero, zero_add]
    exact Lagrange.eval_interpolate_at_node v hnode_inj (Finset.mem_univ (⟨s, hs⟩ : ↥S))
  have hΦ_mem : ∀ q ∈ monicPolys p (k - S.card), ∀ v : ↥S → ZMod p,
      Φ (q, v) ∈ monicPolys p k := fun q hq v ↦ by
    obtain ⟨hq_mon, hq_deg⟩ := mem_monicPolys_iff.mp hq
    have hqP_mon : (q * P).Monic := hq_mon.mul hP_mon
    have hqP_deg : (q * P).natDegree = k := by
      rw [hq_mon.natDegree_mul hP_mon, hq_deg, hP_deg, Nat.sub_add_cancel hk]
    have hr_deg_lt : (Lagrange.interpolate Finset.univ node v).degree < (q * P).degree := by
      have hlt1 := Lagrange.degree_interpolate_lt v hnode_inj
      simp only [Finset.card_univ, Fintype.card_coe] at hlt1
      have hle : ((S.card : ℕ) : WithBot ℕ) ≤ (q * P).degree := by
        rw [degree_eq_natDegree hqP_mon.ne_zero, hqP_deg]
        exact WithBot.coe_le_coe.mpr hk
      exact lt_of_lt_of_le hlt1 hle
    exact mem_monicPolys_iff.mpr ⟨hqP_mon.add_of_left hr_deg_lt,
      (natDegree_add_eq_left_of_degree_lt hr_deg_lt).trans hqP_deg⟩
  set D : Finset (Polynomial (ZMod p) × (↥S → ZMod p)) :=
    monicPolys p (k - S.card) ×ˢ (Finset.univ : Finset (↥S → ZMod p))
  have hΦ_inj : Set.InjOn Φ ↑D := fun ⟨q₁, v₁⟩ _ ⟨q₂, v₂⟩ _ heq ↦ by
    have hv : v₁ = v₂ := funext fun ⟨s, hs⟩ ↦ by
      rw [← hΦ_eval q₁ v₁ s hs, heq, hΦ_eval q₂ v₂ s hs]
    subst hv
    exact Prod.ext (mul_right_cancel₀ hP_mon.ne_zero (add_right_cancel heq)) rfl
  have hΦ_sub : D.image Φ ⊆ monicPolys p k := fun g hg ↦ by
    obtain ⟨⟨q, v⟩, hqv, rfl⟩ := Finset.mem_image.mp hg
    exact hΦ_mem q (Finset.mem_product.mp hqv).1 v
  have hD_card : D.card = (monicPolys p k).card := by
    rw [Finset.card_product, card_monicPolys hp2, card_monicPolys hp2, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel hk]
  have hΦ_img : D.image Φ = monicPolys p k :=
    Finset.eq_of_subset_of_card_le hΦ_sub (by rw [Finset.card_image_of_injOn hΦ_inj, hD_card])
  rw [← hΦ_img, Finset.sum_image hΦ_inj, Finset.sum_product]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hrewrite : ∀ v : ↥S → ZMod p, shiftPolyWeight χ S e (Φ (q, v)) =
      ∏ s : ↥S, χ ((-1 : ZMod p) ^ k * v s) ^ e s.1 := fun v ↦ by
    rw [shiftPolyWeight, natDegree_of_mem_monicPolys (hΦ_mem q hq v), ← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [hΦ_eval q v s.1 s.2]
  simp_rw [hrewrite]
  rw [← Fintype.prod_sum (fun (s : ↥S) (y : ZMod p) ↦ χ ((-1 : ZMod p) ^ k * y) ^ e s.1)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨s₀, hs₀_mem⟩ : ↥S))
    (sum_zmod_mul_pow_eq_zero hs₀_ne ((-1 : ZMod p) ^ k)
      (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)))

/-! ### 4. Polynomial $L$-function and Galois-field logarithmic-derivative trace identity -/

/-- Formal monic polynomial character $L$-series over `(ZMod p)[X]`:
`monicCharSeries χ S e = ∑_{k ≥ 0} (∑_{g ∈ monicPolys p k} shiftPolyWeight χ S e g) T^k`. -/
noncomputable def monicCharSeries {p : ℕ} [_hp : Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ ∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g

/-- Definitional unfolding of `monicCharSeries`. -/
theorem monicCharSeries_def {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    monicCharSeries χ S e =
      PowerSeries.mk fun k ↦ ∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g := rfl

/-- The `k`-th coefficient of `monicCharSeries χ S e` is the degree-`k` monic weight sum. -/
theorem coeff_monicCharSeries {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) (k : ℕ) :
    PowerSeries.coeff k (monicCharSeries χ S e) =
      ∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g := by simp [monicCharSeries]

/-- The constant term of `monicCharSeries χ S e` is `1`. -/
theorem constantCoeff_monicCharSeries {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    PowerSeries.constantCoeff (monicCharSeries χ S e) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_monicCharSeries, monicPolys_zero]
  simp

/-- Truncated monic polynomial character $L$-function of degree `< S.card` over `ℂ[X]`:
`monicCharLPoly χ S e = ∑ k ∈ range S.card, monomial k (∑ g ∈ monicPolys p k, w(g))`. -/
noncomputable def monicCharLPoly {p : ℕ} [_hp : Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range S.card,
    Polynomial.monomial k (∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g)

/-- Definitional unfolding of `monicCharLPoly`. -/
theorem monicCharLPoly_def {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    monicCharLPoly χ S e =
      ∑ k ∈ Finset.range S.card,
        Polynomial.monomial k (∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g) := rfl

/-- Over the empty shift set `S = ∅`, `monicCharLPoly χ ∅ e = 0`. -/
@[simp]
theorem monicCharLPoly_empty {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) : monicCharLPoly χ ∅ e = 0 := by
  simp [monicCharLPoly]

/-- Below `S.card`, the `k`-th coefficient of `monicCharLPoly χ S e` equals the degree-`k` monic
polynomial weight sum. -/
theorem coeff_monicCharLPoly_of_lt {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) {k : ℕ} (hk : k < S.card) :
    (monicCharLPoly χ S e).coeff k = ∑ g ∈ monicPolys p k, shiftPolyWeight χ S e g := by
  rw [monicCharLPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk) h]

/-- For `k ≥ S.card`, the `k`-th coefficient of `monicCharLPoly χ S e` vanishes. -/
theorem coeff_monicCharLPoly_of_le {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) {k : ℕ} (hk : S.card ≤ k) :
    (monicCharLPoly χ S e).coeff k = 0 := by
  rw [monicCharLPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j ≠ k := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
  rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- For nonempty `S`, the constant coefficient of `monicCharLPoly χ S e` equals `1`. -/
theorem monicCharLPoly_coeff_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} (hS : S.Nonempty) (e : ZMod p → ℕ) :
    (monicCharLPoly χ S e).coeff 0 = 1 := by
  rw [coeff_monicCharLPoly_of_lt χ S e hS.card_pos, monicPolys_zero]
  simp

/-- For nonempty `S`, `monicCharLPoly χ S e` has `natDegree ≤ S.card - 1`. -/
theorem monicCharLPoly_natDegree_le {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} (hS : S.Nonempty) (e : ZMod p → ℕ) :
    (monicCharLPoly χ S e).natDegree ≤ S.card - 1 := by
  have hpos : 0 < S.card := hS.card_pos
  exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_monicCharLPoly_of_le χ S e (by omega)

/-- Whenever there exists `s₀ ∈ S` with `χ ^ (e s₀) ≠ 1`, the linear coefficient of
`monicCharLPoly χ S e` equals the character shift sum `∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s`
(including the singleton case `S.card = 1`, where both sides equal `0`). -/
theorem monicCharLPoly_coeff_one {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (hS : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) :
    (monicCharLPoly χ S e).coeff 1 = ∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s := by
  by_cases hlt : 1 < S.card
  · rw [coeff_monicCharLPoly_of_lt χ S e hlt, sum_monicPolys_one_eq]
  · have hle : S.card ≤ 1 := Nat.not_lt.mp hlt
    rw [coeff_monicCharLPoly_of_le χ S e hle, ← sum_monicPolys_one_eq]
    exact (sum_monicPolys_eq_zero_of_card_le χ hS hle).symm

/-- Whenever `∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1`, the full monic character $L$-series `monicCharSeries`
coincides with the polynomial `monicCharLPoly` coerced into `PowerSeries ℂ`. -/
theorem monicCharSeries_eq_coe_monicCharLPoly {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) :
    monicCharSeries χ S e = ((monicCharLPoly χ S e : Polynomial ℂ) : PowerSeries ℂ) := by
  ext k
  rw [coeff_monicCharSeries, Polynomial.coeff_coe]
  by_cases hk : k < S.card
  · exact (coeff_monicCharLPoly_of_lt χ S e hk).symm
  · rw [coeff_monicCharLPoly_of_le χ S e (Nat.not_lt.mp hk)]
    exact sum_monicPolys_eq_zero_of_card_le χ h_nontriv (Nat.not_lt.mp hk)

/-- Galois-field extension trace sequence associated with `(χ, S, e)`: vanishes at `n = 0`, and at
`n = m + 1 ≥ 1` sums `χ (Algebra.norm (ZMod p) (∏ s ∈ S, (x + s) ^ e s))` over
`x : GaloisField p (m + 1)`. -/
noncomputable def monicCharExtTrace {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) (n : ℕ) : ℂ :=
  match n with
  | 0 => 0
  | m + 1 =>
    (Fintype.ofFinite (GaloisField p (m + 1))).elems.sum fun x ↦
      χ (Algebra.norm (ZMod p)
        (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p (m + 1)) s) ^ e s))

/-- Definitional unfolding of `monicCharExtTrace`. -/
theorem monicCharExtTrace_def {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) (n : ℕ) :
    monicCharExtTrace χ S e n =
      match n with
      | 0 => 0
      | m + 1 =>
        (Fintype.ofFinite (GaloisField p (m + 1))).elems.sum fun x ↦
          χ (Algebra.norm (ZMod p)
            (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p (m + 1)) s) ^ e s)) := rfl

/-- At `n = 0`, `monicCharExtTrace χ S e 0 = 0`. -/
@[simp]
theorem monicCharExtTrace_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    monicCharExtTrace χ S e 0 = 0 := rfl

/-- For any `n ≠ 0` and any `Fintype (GaloisField p n)` instance, `monicCharExtTrace χ S e n`
equals the finite-field sum over `GaloisField p n`. -/
theorem monicCharExtTrace_pos {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ)
    {n : ℕ} (hn : n ≠ 0) [inst : Fintype (GaloisField p n)] :
    monicCharExtTrace χ S e n =
      ∑ x : GaloisField p n,
        χ (Algebra.norm (ZMod p)
          (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p n) s) ^ e s)) := by
  rcases n with _ | m
  · exact absurd rfl hn
  · simp only [monicCharExtTrace]
    exact congr_arg (fun t : Fintype (GaloisField p (m + 1)) ↦
      t.elems.sum fun x ↦ χ (Algebra.norm (ZMod p)
        (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p (m + 1)) s) ^ e s)))
      (Subsingleton.elim _ inst)

/-- At `n = 1`, `monicCharExtTrace χ S e 1` coincides with the base-field shift sum over
`ZMod p`. -/
theorem monicCharExtTrace_one {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    monicCharExtTrace χ S e 1 = ∑ x : ZMod p, ∏ s ∈ S, χ (x + s) ^ e s := by
  let ft : Fintype (GaloisField p 1) := Fintype.ofFinite (GaloisField p 1)
  rw [monicCharExtTrace_pos χ S e one_ne_zero]
  set φ : GaloisField p 1 ≃ₐ[ZMod p] ZMod p := GaloisField.equivZmodP p
  rw [← Equiv.sum_comp φ.symm.toEquiv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod :
      ∏ s ∈ S, (φ.symm.toEquiv x + algebraMap (ZMod p) (GaloisField p 1) s) ^ e s =
        algebraMap (ZMod p) (GaloisField p 1) (∏ s ∈ S, (x + s) ^ e s) := by
    have hsymm : φ.symm.toEquiv x = algebraMap (ZMod p) (GaloisField p 1) x :=
      AlgEquiv.commutes φ.symm x
    rw [hsymm, map_prod]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [map_pow, map_add]
  rw [hprod, Algebra.norm_algebraMap, GaloisField.finrank p one_ne_zero, pow_one, map_prod]
  exact Finset.prod_congr rfl fun s _ ↦ map_pow χ (x + s) (e s)

/-! #### 4a. Galois-field norm, minimal polynomial fibers, and UFD degree convolution -/

private noncomputable def polyShiftEquiv {R : Type*} [CommRing R] (s : R) : R[X] ≃+* R[X] where
  toFun f := f.comp (Polynomial.X - Polynomial.C s)
  invFun f := f.comp (Polynomial.X + Polynomial.C s)
  left_inv f := by simp [comp_assoc]
  right_inv f := by simp [comp_assoc]
  map_mul' f g := mul_comp f g (Polynomial.X - Polynomial.C s)
  map_add' _ _ := add_comp

private lemma minpoly_add_algebraMap {p : ℕ} [Fact p.Prime] {n : ℕ}
    (x : GaloisField p n) (s : ZMod p) :
    minpoly (ZMod p) (x + algebraMap (ZMod p) (GaloisField p n) s) =
      (minpoly (ZMod p) x).comp (Polynomial.X - Polynomial.C s) := by
  have hx : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  have hcomp_irr : Irreducible ((minpoly (ZMod p) x).comp (Polynomial.X - Polynomial.C s)) :=
    (MulEquiv.irreducible_iff (polyShiftEquiv s).toMulEquiv).mpr (minpoly.irreducible hx)
  have hcomp_mon : ((minpoly (ZMod p) x).comp (Polynomial.X - Polynomial.C s)).Monic :=
    (minpoly.monic hx).comp (monic_X_sub_C s) (by simp)
  have hroot : aeval (x + algebraMap (ZMod p) (GaloisField p n) s)
      ((minpoly (ZMod p) x).comp (Polynomial.X - Polynomial.C s)) = 0 := by
    rw [aeval_comp]
    simp [minpoly.aeval (ZMod p) x]
  exact (minpoly.eq_of_irreducible_of_monic hcomp_irr hroot hcomp_mon).symm

private lemma norm_add_algebraMap_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (x : GaloisField p n) (s : ZMod p) :
    Algebra.norm (ZMod p) (x + algebraMap (ZMod p) (GaloisField p n) s) =
      ((-1 : ZMod p) ^ (minpoly (ZMod p) x).natDegree *
        (minpoly (ZMod p) x).eval (-s)) ^ (n / (minpoly (ZMod p) x).natDegree) := by
  set y : GaloisField p n := x + algebraMap (ZMod p) (GaloisField p n) s
  have hy_int : IsIntegral (ZMod p) y := Algebra.IsIntegral.isIntegral y
  have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hy_int
  have hgen : algebraMap ↥((ZMod p)⟮y⟯) (GaloisField p n) pb.gen = y := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hmin_y : minpoly (ZMod p) y = (minpoly (ZMod p) x).comp (Polynomial.X - Polynomial.C s) :=
    minpoly_add_algebraMap x s
  have hdeg_y : (minpoly (ZMod p) y).natDegree = (minpoly (ZMod p) x).natDegree := by
    rw [hmin_y, natDegree_comp, natDegree_X_sub_C, mul_one]
  have hpb_min : minpoly (ZMod p) pb.gen = minpoly (ZMod p) y := by
    rw [← minpoly.algebraMap_eq (algebraMap ↥((ZMod p)⟮y⟯) (GaloisField p n)).injective, hgen]
  have hpb_dim : pb.dim = (minpoly (ZMod p) x).natDegree := by
    rw [IntermediateField.adjoin.powerBasis_dim hy_int, hdeg_y]
  have hmul : (minpoly (ZMod p) x).natDegree * Module.finrank ↥((ZMod p)⟮y⟯) (GaloisField p n) =
      n := by
    rw [← hdeg_y, ← IntermediateField.adjoin.finrank hy_int, Module.finrank_mul_finrank,
      GaloisField.finrank p hn]
  have hfin_top : Module.finrank ↥((ZMod p)⟮y⟯) (GaloisField p n) =
      n / (minpoly (ZMod p) x).natDegree :=
    Nat.eq_div_of_mul_eq_right (minpoly.natDegree_pos hx_int).ne' hmul
  have hcoeff0 : ((minpoly (ZMod p) x).comp (Polynomial.X - Polynomial.C s)).coeff 0 =
      (minpoly (ZMod p) x).eval (-s) := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_X, eval_C, zero_sub]
  calc
    Algebra.norm (ZMod p) y
        = Algebra.norm (ZMod p) (Algebra.norm ↥((ZMod p)⟮y⟯)
            (algebraMap ↥((ZMod p)⟮y⟯) (GaloisField p n) pb.gen)) := by rw [Algebra.norm_norm, hgen]
    _ = (Algebra.norm (ZMod p) pb.gen) ^ (n / (minpoly (ZMod p) x).natDegree) := by
          rw [Algebra.norm_algebraMap, map_pow, hfin_top]
    _ = ((-1 : ZMod p) ^ (minpoly (ZMod p) x).natDegree *
          (minpoly (ZMod p) x).eval (-s)) ^ (n / (minpoly (ZMod p) x).natDegree) := by
          rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hpb_dim, hpb_min, hmin_y, hcoeff0]

private lemma minpoly_natDegree_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (x : GaloisField p n) : (minpoly (ZMod p) x).natDegree ∣ n := by
  have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  have hmul : Module.finrank (ZMod p) ↥((ZMod p)⟮x⟯) *
      Module.finrank ↥((ZMod p)⟮x⟯) (GaloisField p n) = n := by
    rw [Module.finrank_mul_finrank, GaloisField.finrank p hn]
  rw [IntermediateField.adjoin.finrank hx_int] at hmul
  exact ⟨Module.finrank ↥((ZMod p)⟮x⟯) (GaloisField p n), hmul.symm⟩

private lemma natCard_minpoly_fiber {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    {q : Polynomial (ZMod p)} (hq_mon : q.Monic) (hq_irr : Irreducible q)
    (hdvd : q.natDegree ∣ n) :
    Nat.card {x : GaloisField p n // minpoly (ZMod p) x = q} = q.natDegree := by
  have h_fact : Fact (Irreducible q) := ⟨hq_irr⟩
  have hfin_adj : Module.finrank (ZMod p) (AdjoinRoot q) = q.natDegree :=
    PowerBasis.finrank (AdjoinRoot.powerBasis hq_irr.ne_zero)
  have hdvd' : Module.finrank (ZMod p) (AdjoinRoot q) ∣
      Module.finrank (ZMod p) (GaloisField p n) := by rwa [hfin_adj, GaloisField.finrank p hn]
  let equivHom : (AdjoinRoot q →ₐ[ZMod p] GaloisField p n) ≃
      {x : GaloisField p n // minpoly (ZMod p) x = q} :=
    { toFun := fun φ ↦ ⟨φ (AdjoinRoot.root q), by
        have hroot : aeval (φ (AdjoinRoot.root q)) q = 0 := by
          rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
        exact (minpoly.eq_of_irreducible_of_monic hq_irr hroot hq_mon).symm⟩
      invFun := fun x ↦ AdjoinRoot.liftAlgHom q (Algebra.ofId (ZMod p) (GaloisField p n)) x.1 (by
        have h0 : aeval x.1 (minpoly (ZMod p) x.1) = 0 := minpoly.aeval (ZMod p) x.1
        simpa [aeval_def, h0] using congr_arg (aeval x.1) x.2.symm)
      left_inv := fun _ ↦ AdjoinRoot.algHom_ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  rw [← Nat.card_congr equivHom, FiniteField.natCard_algHom_of_finrank_dvd hdvd', hfin_adj]

/-- Decomposition of `monicCharExtTrace χ S e n` (`n ≠ 0`) over monic irreducible polynomials of
degree `d ∣ n` in `(ZMod p)[X]`. -/
theorem monicCharExtTrace_eq_sum_monicIrredPolys {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) {n : ℕ} (hn : n ≠ 0) :
    monicCharExtTrace χ S e n =
      ∑ d ∈ n.divisors, ∑ q ∈ monicIrredPolys p d,
        (d : ℂ) * shiftPolyWeight χ S e q ^ (n / d) := by
  classical
  let ft : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  rw [monicCharExtTrace_pos χ S e hn]
  set term : GaloisField p n → ℂ := fun x ↦
    χ (Algebra.norm (ZMod p) (∏ s ∈ S, (x + algebraMap (ZMod p) (GaloisField p n) s) ^ e s))
  have hterm_eq : ∀ x : GaloisField p n, term x =
      shiftPolyWeight χ S e (minpoly (ZMod p) x) ^ (n / (minpoly (ZMod p) x).natDegree) := by
    intro x
    simp only [term, map_prod, map_pow, shiftPolyWeight, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun s _ ↦ by
      rw [norm_add_algebraMap_eq hn x s, map_pow, pow_right_comm]
  set I : Finset (Σ _ : ℕ, Polynomial (ZMod p)) := n.divisors.sigma fun d ↦ monicIrredPolys p d
  set μ : GaloisField p n → Σ _ : ℕ, Polynomial (ZMod p) :=
    fun x ↦ ⟨(minpoly (ZMod p) x).natDegree, minpoly (ZMod p) x⟩
  have hμ_mem : ∀ x ∈ (Finset.univ : Finset (GaloisField p n)), μ x ∈ I := fun x _ ↦ by
    have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
    rw [Finset.mem_sigma, Nat.mem_divisors, mem_monicIrredPolys_iff]
    exact ⟨⟨minpoly_natDegree_dvd hn x, hn⟩, minpoly.monic hx_int, rfl, minpoly.irreducible hx_int⟩
  rw [← Finset.sum_fiberwise_of_maps_to hμ_mem term, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq_mon, hq_deg, hq_irr⟩ := mem_monicIrredPolys_iff.mp hq
  have hfiber_val : ∀ x ∈ Finset.univ.filter (fun x : GaloisField p n ↦ μ x = ⟨d, q⟩),
      term x = shiftPolyWeight χ S e q ^ (n / d) := fun x hx ↦ by
    have hmin_eq : minpoly (ZMod p) x = q := congr_arg Sigma.snd (Finset.mem_filter.mp hx).2
    rw [hterm_eq x, hmin_eq, hq_deg]
  rw [Finset.sum_congr rfl hfiber_val, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilter_eq : Finset.univ.filter (fun x : GaloisField p n ↦ μ x = ⟨d, q⟩) =
      Finset.univ.filter (fun x : GaloisField p n ↦ minpoly (ZMod p) x = q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ, Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hq_deg, h⟩⟩
  rw [hfilter_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    natCard_minpoly_fiber hn hq_mon hq_irr (hq_deg ▸ (Nat.mem_divisors.mp hd).1), hq_deg]

private lemma normalize_eq_self_of_monic_zmod {p : ℕ} [Fact p.Prime]
    {q : Polynomial (ZMod p)} (hq : q.Monic) : normalize q = q :=
  eq_of_monic_of_associated (monic_normalize hq.ne_zero) hq (associated_normalize q).symm

private lemma monic_of_mem_normalizedFactors_zmod {p : ℕ} [Fact p.Prime]
    {g q : Polynomial (ZMod p)}
    (hq : q ∈ UniqueFactorizationMonoid.normalizedFactors g) : q.Monic := by
  rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
  exact monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero

private lemma prod_normalizedFactors_eq_of_monic_zmod {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : g.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors g).prod = g := by
  have hmon : (UniqueFactorizationMonoid.normalizedFactors g).prod.Monic := by
    simpa using monic_multiset_prod_of_monic (UniqueFactorizationMonoid.normalizedFactors g) id
      fun _ hq ↦ monic_of_mem_normalizedFactors_zmod hq
  exact eq_of_monic_of_associated hmon hg
    (UniqueFactorizationMonoid.prod_normalizedFactors hg.ne_zero)

private lemma pow_dvd_iff_le_count_normalizedFactors_zmod {p : ℕ} [Fact p.Prime]
    {q g : Polynomial (ZMod p)} (hq_mon : q.Monic) (hq_irr : Irreducible q)
    (hg_ne : g ≠ 0) (r : ℕ) :
    q ^ r ∣ g ↔ r ≤ (UniqueFactorizationMonoid.normalizedFactors g).count q := by
  rw [pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.le_emultiplicity_iff_replicate_le_normalizedFactors hq_irr hg_ne,
    normalize_eq_self_of_monic_zmod hq_mon, ← Multiset.le_count_iff_replicate_le]

private lemma card_filter_pow_dvd_eq_count {p n d : ℕ} [Fact p.Prime]
    {q g : Polynomial (ZMod p)} [DecidablePred fun r : ℕ ↦ q ^ r ∣ g]
    (hq_mon : q.Monic) (hq_deg : q.natDegree = d) (hq_irr : Irreducible q)
    (hg_mon : g.Monic) (hg_deg : g.natDegree = n) :
    ((Finset.Icc 1 (n / d)).filter fun r ↦ q ^ r ∣ g).card =
      (UniqueFactorizationMonoid.normalizedFactors g).count q := by
  set m : ℕ := (UniqueFactorizationMonoid.normalizedFactors g).count q
  have hm_le : m ≤ n / d := by
    have hdvd_m : q ^ m ∣ g :=
      (pow_dvd_iff_le_count_normalizedFactors_zmod hq_mon hq_irr hg_mon.ne_zero m).mpr le_rfl
    have hdeg_le : (q ^ m).natDegree ≤ g.natDegree := natDegree_le_of_dvd hdvd_m hg_mon.ne_zero
    rw [hq_mon.natDegree_pow, hq_deg, hg_deg] at hdeg_le
    exact (Nat.le_div_iff_mul_le (hq_deg ▸ hq_irr.natDegree_pos)).mpr hdeg_le
  have hset : ((Finset.Icc 1 (n / d)).filter fun r ↦ q ^ r ∣ g) = Finset.Icc 1 m := by
    ext r
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc,
      pow_dvd_iff_le_count_normalizedFactors_zmod hq_mon hq_irr hg_mon.ne_zero]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hm_le⟩, h.2⟩⟩
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

private lemma multiset_sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (s : Multiset α) (f : α → ℕ) :
    (s.map f).sum = ∑ a ∈ s.toFinset, s.count a * f a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp [or_iff_right_of_imp fun h : x = a ↦ h ▸ ha]
      rw [Multiset.map_cons, Multiset.sum_cons, ih, htf,
        ← Finset.sum_erase_add _ _ (Multiset.mem_toFinset.mpr ha),
        ← Finset.sum_erase_add s.toFinset (fun x ↦ (a ::ₘ s).count x * f x)
          (Multiset.mem_toFinset.mpr ha)]
      have hsame : ∀ x ∈ s.toFinset.erase a,
          (a ::ₘ s).count x * f x = s.count x * f x := fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [Finset.sum_congr rfl hsame, Multiset.count_cons_self]
      ring
    · rw [Multiset.toFinset_cons, Finset.sum_insert (Multiset.mem_toFinset.not.mpr ha),
        Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem ha, zero_add, one_mul]
      exact congr_arg (f a + ·) (Finset.sum_congr rfl fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne])

private lemma sum_natDegree_count_normalizedFactors {p n : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg_mon : g.Monic) (hg_deg : g.natDegree = n) :
    ∑ d ∈ Finset.Icc 1 n, ∑ q ∈ monicIrredPolys p d,
        d * (UniqueFactorizationMonoid.normalizedFactors g).count q = n := by
  set nf := UniqueFactorizationMonoid.normalizedFactors g
  have hsum_nf : (nf.map Polynomial.natDegree).sum = n := by
    rw [← natDegree_multiset_prod_of_monic nf fun _ hq ↦ monic_of_mem_normalizedFactors_zmod hq,
      prod_normalizedFactors_eq_of_monic_zmod hg_mon, hg_deg]
  refine Eq.trans ?_ hsum_nf
  rw [multiset_sum_map_eq_sum_toFinset nf Polynomial.natDegree]
  have hmaps : ∀ q ∈ nf.toFinset, q.natDegree ∈ Finset.Icc 1 n := fun q hq ↦ by
    have hq_mem : q ∈ nf := Multiset.mem_toFinset.mp hq
    exact Finset.mem_Icc.mpr
      ⟨(UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem).natDegree_pos,
        hg_deg ▸ natDegree_le_of_dvd
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq_mem) hg_mon.ne_zero⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun q ↦ nf.count q * q.natDegree]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsub : nf.toFinset.filter (fun q ↦ q.natDegree = d) ⊆ monicIrredPolys p d := fun q hq ↦ by
    obtain ⟨hq_snf, hq_d⟩ := Finset.mem_filter.mp hq
    have hq_mem : q ∈ nf := Multiset.mem_toFinset.mp hq_snf
    exact mem_monicIrredPolys_iff.mpr ⟨monic_of_mem_normalizedFactors_zmod hq_mem, hq_d,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem⟩
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun q hq ↦ by
      rw [(mem_monicIrredPolys_iff.mp (hsub hq)).2.1, mul_comm]
  · intro q hq hnot
    have hnot_mem : q ∉ nf := fun hmem ↦ hnot (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hmem, (mem_monicIrredPolys_iff.mp hq).2.1⟩)
    rw [Multiset.count_eq_zero_of_notMem hnot_mem, mul_zero]

private lemma sum_mul_pow_eq_sum_filter_dvd {p n d r : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ)
    {q : Polynomial (ZMod p)} [DecidablePred fun g : Polynomial (ZMod p) ↦ q ^ r ∣ g]
    (hq_mon : q.Monic) (hq_deg : q.natDegree = d) (hrd : r * d ≤ n) :
    ∑ h ∈ monicPolys p (n - r * d),
        shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ r =
      ∑ g ∈ (monicPolys p n).filter (fun g ↦ q ^ r ∣ g), shiftPolyWeight χ S e g := by
  have hqr_mon : (q ^ r).Monic := hq_mon.pow r
  have hqr_deg : (q ^ r).natDegree = r * d := by rw [hq_mon.natDegree_pow, hq_deg]
  have hinj : Function.Injective (fun h : Polynomial (ZMod p) ↦ h * q ^ r) :=
    fun _ _ heq ↦ mul_right_cancel₀ hqr_mon.ne_zero heq
  have himg : (monicPolys p (n - r * d)).image (fun h ↦ h * q ^ r) =
      (monicPolys p n).filter (fun g ↦ q ^ r ∣ g) := by
    ext g
    rw [Finset.mem_image, Finset.mem_filter, mem_monicPolys_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨hh_mon, hh_deg⟩ := mem_monicPolys_iff.mp hh
      refine ⟨⟨hh_mon.mul hqr_mon, ?_⟩, dvd_mul_left (q ^ r) h⟩
      rw [hh_mon.natDegree_mul hqr_mon, hh_deg, hqr_deg, Nat.sub_add_cancel hrd]
    · rintro ⟨⟨hg_mon, hg_deg⟩, ⟨h, rfl⟩⟩
      have hh_mon : h.Monic := by
        have hlead : (q ^ r * h).leadingCoeff = 1 := hg_mon.leadingCoeff
        rwa [leadingCoeff_mul (q ^ r) h, hqr_mon.leadingCoeff, one_mul] at hlead
      have hdeg_mul : (q ^ r * h).natDegree = (q ^ r).natDegree + h.natDegree :=
        hqr_mon.natDegree_mul hh_mon
      rw [hg_deg, hqr_deg] at hdeg_mul
      exact ⟨h, mem_monicPolys_iff.mpr ⟨hh_mon, by omega⟩, mul_comm h (q ^ r)⟩
  rw [← himg, Finset.sum_image fun _ _ _ _ heq ↦ hinj heq]
  exact Finset.sum_congr rfl fun h hh ↦ by
    rw [shiftPolyWeight_mul χ S e (monic_of_mem_monicPolys hh) hqr_mon,
      shiftPolyWeight_pow χ S e hq_mon r]

private lemma sum_irred_pow_convolution_eq {p n : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 (n / d), ∑ q ∈ monicIrredPolys p d,
        (d : ℂ) * ∑ h ∈ monicPolys p (n - r * d),
          shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ r =
      (∑ g ∈ monicPolys p n, shiftPolyWeight χ S e g) * (n : ℂ) := by
  classical
  have hstep1 : ∀ d ∈ Finset.Icc 1 n,
      ∑ r ∈ Finset.Icc 1 (n / d), ∑ q ∈ monicIrredPolys p d,
          (d : ℂ) * ∑ h ∈ monicPolys p (n - r * d),
            shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ r =
        ∑ g ∈ monicPolys p n,
          (∑ q ∈ monicIrredPolys p d,
            (d : ℂ) * (((Finset.Icc 1 (n / d)).filter fun r ↦ q ^ r ∣ g).card : ℂ)) *
            shiftPolyWeight χ S e g := fun d hd ↦ by
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [Finset.sum_comm]
    have hstep_q : ∀ q ∈ monicIrredPolys p d,
        ∑ r ∈ Finset.Icc 1 (n / d),
            (d : ℂ) * ∑ h ∈ monicPolys p (n - r * d),
              shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ r =
          ∑ g ∈ monicPolys p n,
            ((d : ℂ) * (((Finset.Icc 1 (n / d)).filter fun r ↦ q ^ r ∣ g).card : ℂ)) *
              shiftPolyWeight χ S e g := fun q hq ↦ by
      obtain ⟨hq_mon, hq_deg, _⟩ := mem_monicIrredPolys_iff.mp hq
      have hrw : ∀ r ∈ Finset.Icc 1 (n / d),
          (d : ℂ) * ∑ h ∈ monicPolys p (n - r * d),
              shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ r =
            ∑ g ∈ monicPolys p n,
              if q ^ r ∣ g then (d : ℂ) * shiftPolyWeight χ S e g else 0 := fun r hr ↦ by
        have hrd : r * d ≤ n := (Nat.le_div_iff_mul_le hd_pos).mp (Finset.mem_Icc.mp hr).2
        rw [sum_mul_pow_eq_sum_filter_dvd χ S e hq_mon hq_deg hrd, Finset.mul_sum,
          Finset.sum_filter]
      rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hstep_q, Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [← Finset.sum_mul]
  obtain ⟨hg_mon, hg_deg⟩ := mem_monicPolys_iff.mp hg
  have h1 : ∑ d ∈ Finset.Icc 1 n, ∑ q ∈ monicIrredPolys p d,
        (d : ℂ) * (((Finset.Icc 1 (n / d)).filter fun r ↦ q ^ r ∣ g).card : ℂ) =
      ((∑ d ∈ Finset.Icc 1 n, ∑ q ∈ monicIrredPolys p d,
        d * (UniqueFactorizationMonoid.normalizedFactors g).count q : ℕ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq_mon, hq_deg, hq_irr⟩ := mem_monicIrredPolys_iff.mp hq
    rw [card_filter_pow_dvd_eq_count hq_mon hq_deg hq_irr hg_mon hg_deg]
  rw [h1, sum_natDegree_count_normalizedFactors hg_mon hg_deg, mul_comm]

/-- **Unconditional formal power-series logarithmic-derivative identity**: for every prime `p`,
multiplicative character `χ`, shift set `S`, and exponent profile `e`,
`monicCharSeries χ S e * PowerSeries.mk (monicCharExtTrace χ S e) =
  PowerSeries.X * PowerSeries.derivative (monicCharSeries χ S e)`. -/
theorem monicCharSeries_mul_trace_eq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (S : Finset (ZMod p)) (e : ZMod p → ℕ) :
    monicCharSeries χ S e * PowerSeries.mk (monicCharExtTrace χ S e) =
      PowerSeries.X * PowerSeries.derivative (monicCharSeries χ S e) := by
  classical
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_monicCharSeries]
    set n := m + 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (monicCharSeries χ S e) *
        PowerSeries.coeff j (PowerSeries.mk (monicCharExtTrace χ S e))) n]
    simp only [PowerSeries.coeff_mk, coeff_monicCharSeries]
    calc
      ∑ i ∈ Finset.range (n + 1),
          (∑ h ∈ monicPolys p i, shiftPolyWeight χ S e h) * monicCharExtTrace χ S e (n - i)
          = ∑ j ∈ Finset.Icc 1 n,
              (∑ h ∈ monicPolys p (n - j), shiftPolyWeight χ S e h) *
                monicCharExtTrace χ S e j := by
            rw [← Finset.sum_range_reflect]
            simp only [Nat.add_sub_cancel_right]
            have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
              ext j
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
              omega
            rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero, Nat.sub_self,
              monicCharExtTrace_zero, mul_zero, zero_add]
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [Nat.sub_sub_self (Finset.mem_Icc.mp hj).2]
      _ = ∑ jd ∈ (Finset.Icc 1 n).sigma (fun j ↦ j.divisors),
            ∑ q ∈ monicIrredPolys p jd.2,
              (jd.2 : ℂ) * ∑ h ∈ monicPolys p (n - jd.1),
                shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ (jd.1 / jd.2) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_ne : j ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1
            rw [monicCharExtTrace_eq_sum_monicIrredPolys χ S e hj_ne, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by
              rw [← mul_assoc, mul_comm _ (d : ℂ), mul_assoc, Finset.sum_mul]
      _ = ∑ dr ∈ (Finset.Icc 1 n).sigma (fun d ↦ Finset.Icc 1 (n / d)),
            ∑ q ∈ monicIrredPolys p dr.1,
              (dr.1 : ℂ) * ∑ h ∈ monicPolys p (n - dr.2 * dr.1),
                shiftPolyWeight χ S e h * shiftPolyWeight χ S e q ^ dr.2 := by
            symm
            refine Finset.sum_bij (fun dr _ ↦ ⟨dr.2 * dr.1, dr.1⟩) ?_ ?_ ?_ ?_
            · intro dr hdr
              obtain ⟨hd, hr⟩ := Finset.mem_sigma.mp hdr
              obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
              obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
              have hm_pos : 0 < dr.2 * dr.1 := Nat.mul_pos hr1 hd1
              rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
              exact ⟨⟨hm_pos, (Nat.le_div_iff_mul_le hd1).mp hr2⟩,
                dvd_mul_left dr.1 dr.2, hm_pos.ne'⟩
            · rintro ⟨d₁, r₁⟩ hdr₁ ⟨d₂, r₂⟩ _ heq
              have hd_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hdr₁).1).1
              have hd_eq : d₁ = d₂ := congr_arg Sigma.snd heq
              subst hd_eq
              have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right hd_pos (congr_arg Sigma.fst heq)
              subst hr_eq
              rfl
            · intro jd hjd
              obtain ⟨hj, hd⟩ := Finset.mem_sigma.mp hjd
              obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
              obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
              have hd_pos : 0 < jd.2 := Nat.pos_of_dvd_of_pos hd_dvd hj1
              refine ⟨⟨jd.2, jd.1 / jd.2⟩, ?_, Sigma.ext (Nat.div_mul_cancel hd_dvd) HEq.rfl⟩
              rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
              exact ⟨⟨hd_pos, (Nat.le_of_dvd hj1 hd_dvd).trans hj2⟩,
                Nat.div_pos (Nat.le_of_dvd hj1 hd_dvd) hd_pos, Nat.div_le_div_right hj2⟩
            · intro dr hdr
              simp only [Nat.mul_div_cancel _ (Finset.mem_Icc.mp (Finset.mem_sigma.mp hdr).1).1]
      _ = (∑ g ∈ monicPolys p (m + 1), shiftPolyWeight χ S e g) * ((m : ℂ) + 1) := by
            rw [Finset.sum_sigma, sum_irred_pow_convolution_eq]
            dsimp [n]
            push_cast
            rfl

/-- **Logarithmic-derivative power-series identity for `monicCharLPoly`**: whenever there exists
`s₀ ∈ S` with `χ ^ (e s₀) ≠ 1`, multiplying `monicCharLPoly χ S e` by
`PowerSeries.mk (monicCharExtTrace χ S e)` in `PowerSeries ℂ` equals `PowerSeries.X` times the
formal derivative of `monicCharLPoly χ S e`. -/
theorem monicCharLPoly_mul_trace_powerSeries {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1) :
    ((monicCharLPoly χ S e : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (monicCharExtTrace χ S e) =
      PowerSeries.X *
        ((Polynomial.derivative (monicCharLPoly χ S e) : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [← PowerSeries.derivative_coe, ← monicCharSeries_eq_coe_monicCharLPoly χ h_nontriv]
  exact monicCharSeries_mul_trace_eq χ S e

/-! ### 5. Concrete witnesses on `ZMod 5` and `ZMod 7` and sharpness counterexamples -/

/-- Complex-valued quadratic (Legendre) multiplicative character modulo a prime `p`, obtained by
composing `quadraticChar (ZMod p) : MulChar (ZMod p) ℤ` with `Int.castRingHom ℂ`. -/
noncomputable def quadMulChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Definitional unfolding of `quadMulChar`. -/
theorem quadMulChar_def (p : ℕ) [Fact p.Prime] :
    quadMulChar p = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := rfl

/-- Evaluation of `quadMulChar p` at `a : ZMod p` casts `quadraticChar (ZMod p) a` into `ℂ`. -/
theorem quadMulChar_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    quadMulChar p a = (quadraticChar (ZMod p) a : ℂ) := rfl

/-- At `0 : ZMod p`, `quadMulChar p 0 = 0`. -/
@[scoped simp]
theorem quadMulChar_zero (p : ℕ) [Fact p.Prime] : quadMulChar p 0 = 0 := by simp [quadMulChar]

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The quadratic character modulo `5` is nontrivial (`quadMulChar 5 ≠ 1`). -/
theorem quadMulChar_five_ne_one : quadMulChar 5 ≠ 1 := by
  intro h
  have h2 : quadMulChar 5 (2 : ZMod 5) = (1 : MulChar (ZMod 5) ℂ) (2 : ZMod 5) :=
    congr_fun (congr_arg DFunLike.coe h) 2
  have hq2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  rw [quadMulChar_apply, hq2, MulChar.one_apply (by decide : IsUnit (2 : ZMod 5))] at h2
  norm_num at h2

/-- The quadratic character modulo `7` is nontrivial (`quadMulChar 7 ≠ 1`). -/
theorem quadMulChar_seven_ne_one : quadMulChar 7 ≠ 1 := by
  intro h
  have h3 : quadMulChar 7 (3 : ZMod 7) = (1 : MulChar (ZMod 7) ℂ) (3 : ZMod 7) :=
    congr_fun (congr_arg DFunLike.coe h) 3
  have hq3 : quadraticChar (ZMod 7) (3 : ZMod 7) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  rw [quadMulChar_apply, hq3, MulChar.one_apply (by decide : IsUnit (3 : ZMod 7))] at h3
  norm_num at h3

private lemma sum_quadMulChar_five_pair :
    ∑ x : ZMod 5, quadMulChar 5 x * quadMulChar 5 (x + 1) = -1 := by
  have hZ : (∑ x : ZMod 5, quadraticChar (ZMod 5) x * quadraticChar (ZMod 5) (x + 1) : ℤ) = -1 :=
    by decide
  simpa only [quadMulChar_apply, ← Int.cast_mul, ← Int.cast_sum, Int.cast_neg, Int.cast_one]
    using congr_arg (Int.cast : ℤ → ℂ) hZ

private lemma sum_quadMulChar_seven_pair :
    ∑ x : ZMod 7, quadMulChar 7 x * quadMulChar 7 (x + 1) = -1 := by
  have hZ : (∑ x : ZMod 7, quadraticChar (ZMod 7) x * quadraticChar (ZMod 7) (x + 1) : ℤ) = -1 :=
    by decide
  simpa only [quadMulChar_apply, ← Int.cast_mul, ← Int.cast_sum, Int.cast_neg, Int.cast_one]
    using congr_arg (Int.cast : ℤ → ℂ) hZ

private lemma trace_eq_neg_one_of_LPoly_eq_one_sub_X {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} {S : Finset (ZMod p)} {e : ZMod p → ℕ}
    (h_nontriv : ∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1)
    (hL : monicCharLPoly χ S e = 1 - Polynomial.X) (m : ℕ) :
    monicCharExtTrace χ S e (m + 1) = -1 := by
  have hid := monicCharLPoly_mul_trace_powerSeries χ h_nontriv
  rw [hL, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
    zero_sub, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_neg, Polynomial.coe_one, mul_neg, mul_one] at hid
  induction m with
  | zero =>
    have hc1 := congr_arg (PowerSeries.coeff 1) hid
    have hX1 : PowerSeries.coeff 1 (-PowerSeries.X : PowerSeries ℂ) = -1 := by
      simp [PowerSeries.coeff_X]
    rwa [hX1, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, monicCharExtTrace_zero, sub_zero] at hc1
  | succ m ih =>
    have hcm := congr_arg (PowerSeries.coeff (m + 2)) hid
    have hX : PowerSeries.coeff (m + 2) (-PowerSeries.X : PowerSeries ℂ) = 0 := by
      simp [PowerSeries.coeff_X]
    rwa [hX, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ih, sub_eq_zero] at hcm

private lemma irreducible_monic_quad_of_no_root {p : ℕ} [Fact p.Prime]
    {q : Polynomial (ZMod p)} (hq_mon : q.Monic) (hq_deg : q.natDegree = 2)
    (hno_root : ∀ x : ZMod p, q.eval x ≠ 0) : Irreducible q := by
  rw [hq_mon.irreducible_iff_natDegree]
  refine ⟨fun h1 ↦ by
    have hd1 : q.natDegree = 0 := h1 ▸ natDegree_one
    omega, fun f g hf_mon hg_mon hfg ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  have hdeg_sum : f.natDegree + g.natDegree = 2 := by
    rw [← hf_mon.natDegree_mul hg_mon, hfg, hq_deg]
  have hf_mem : f ∈ monicPolys p 1 := mem_monicPolys_iff.mpr ⟨hf_mon, by omega⟩
  set r : ZMod p := -f.coeff 0
  have hf_eq : f = Polynomial.X - Polynomial.C r :=
    (congr_arg Subtype.val
      ((monicPolysOneEquiv (Nat.Prime.two_le Fact.out)).right_inv ⟨f, hf_mem⟩)).symm
  have heval0 : q.eval r = 0 := by
    rw [← hfg, eval_mul, hf_eq, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  exact hno_root r heval0

private lemma monicCharLPoly_pair_eq_one_sub_X {p : ℕ} [Fact p.Prime]
    (h01 : (0 : ZMod p) ≠ 1) (hcard : ({0, 1} : Finset (ZMod p)).card = 2)
    (hχ_ne : quadMulChar p ≠ 1)
    (hsum : ∑ x : ZMod p, quadMulChar p x * quadMulChar p (x + 1) = -1) :
    monicCharLPoly (quadMulChar p) ({0, 1} : Finset (ZMod p)) (fun _ ↦ 1) =
      1 - Polynomial.X := by
  have hS_ne : ({0, 1} : Finset (ZMod p)).Nonempty := ⟨0, by simp⟩
  have hnontriv :
      ∃ s₀ ∈ ({0, 1} : Finset (ZMod p)), quadMulChar p ^ ((fun _ : ZMod p ↦ 1) s₀) ≠ 1 :=
    ⟨0, by simp, (pow_one (quadMulChar p)).symm ▸ hχ_ne⟩
  ext k
  rcases k with _ | _ | k
  · rw [monicCharLPoly_coeff_zero _ hS_ne]
    simp
  · rw [monicCharLPoly_coeff_one _ hnontriv]
    have hprod : ∀ x : ZMod p,
        ∏ s ∈ ({0, 1} : Finset (ZMod p)), quadMulChar p (x + s) ^ 1 =
          quadMulChar p x * quadMulChar p (x + 1) := fun x ↦ by
      rw [Finset.prod_pair h01, add_zero, pow_one, pow_one]
    simp_rw [hprod]
    rw [hsum]
    simp [coeff_one, coeff_X]
  · rw [coeff_monicCharLPoly_of_le _ _ _ (by omega)]
    simp [coeff_one, coeff_X]

/-- **Concrete witness on `ZMod 5`**: for the quadratic character `quadMulChar 5` and two-point
shift set `{0, 1}`, `monicCharLPoly` equals `1 - X`, every Galois-field trace
`monicCharExtTrace` at `m + 1 ≥ 1` equals `-1`, `(monicPolys 5 2).card = 25`,
`X ^ 2 + C 2 ∈ monicIrredPolys 5 2`, and the degree-`k` monic sum vanishes for all `k ≥ 2`. -/
theorem witness_monicCharLPoly_mod_five :
    (monicPolys 5 2).card = 25 ∧
      Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 5) ∈ monicIrredPolys 5 2 ∧
      monicCharLPoly (quadMulChar 5) ({0, 1} : Finset (ZMod 5)) (fun _ ↦ 1) =
        1 - Polynomial.X ∧
      (∀ m : ℕ,
        monicCharExtTrace (quadMulChar 5) ({0, 1} : Finset (ZMod 5)) (fun _ ↦ 1) (m + 1) = -1) ∧
      (∀ k : ℕ, 2 ≤ k →
        ∑ g ∈ monicPolys 5 k,
          shiftPolyWeight (quadMulChar 5) ({0, 1} : Finset (ZMod 5)) (fun _ ↦ 1) g = 0) := by
  have hS_card : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  have hnontriv :
      ∃ s₀ ∈ ({0, 1} : Finset (ZMod 5)), quadMulChar 5 ^ ((fun _ : ZMod 5 ↦ 1) s₀) ≠ 1 :=
    ⟨0, by decide, (pow_one (quadMulChar 5)).symm ▸ quadMulChar_five_ne_one⟩
  have hL := monicCharLPoly_pair_eq_one_sub_X (by decide) hS_card
    quadMulChar_five_ne_one sum_quadMulChar_five_pair
  refine ⟨card_monicPolys (by decide) 2, ?_, hL,
    trace_eq_neg_one_of_LPoly_eq_one_sub_X hnontriv hL,
    fun k hk ↦ sum_monicPolys_eq_zero_of_card_le (quadMulChar 5) hnontriv (hS_card ▸ hk)⟩
  rw [mem_monicIrredPolys_iff]
  have hmon : (Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 5)).Monic :=
    monic_X_pow_add_C 2 two_ne_zero
  refine ⟨hmon, natDegree_X_pow_add_C,
    irreducible_monic_quad_of_no_root hmon natDegree_X_pow_add_C ?_⟩
  intro x hx
  simp only [eval_add, eval_pow, eval_X, eval_C] at hx
  revert x hx
  decide

/-- **Concrete witness on `ZMod 7`**: for the quadratic character `quadMulChar 7`, the two-point
shift set `{0, 1}` gives `monicCharLPoly = 1 - X` and `monicCharExtTrace = -1` at all `m + 1`,
`X ^ 2 + C 1 ∈ monicIrredPolys 7 2`, and the three-point elliptic shift set `{0, 1, 2}` has
`monicCharLPoly` of `natDegree ≤ 2` with vanishing monic sums for all `k ≥ 3`. -/
theorem witness_monicCharLPoly_mod_seven :
    (monicPolys 7 2).card = 49 ∧
      Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 7) ∈ monicIrredPolys 7 2 ∧
      monicCharLPoly (quadMulChar 7) ({0, 1} : Finset (ZMod 7)) (fun _ ↦ 1) =
        1 - Polynomial.X ∧
      (∀ m : ℕ,
        monicCharExtTrace (quadMulChar 7) ({0, 1} : Finset (ZMod 7)) (fun _ ↦ 1) (m + 1) = -1) ∧
      ((monicCharLPoly (quadMulChar 7) ({0, 1, 2} : Finset (ZMod 7)) (fun _ ↦ 1)).natDegree ≤ 2 ∧
        ∀ k : ℕ, 3 ≤ k →
          ∑ g ∈ monicPolys 7 k,
            shiftPolyWeight (quadMulChar 7) ({0, 1, 2} : Finset (ZMod 7)) (fun _ ↦ 1) g = 0) := by
  have hnontriv2 :
      ∃ s₀ ∈ ({0, 1} : Finset (ZMod 7)), quadMulChar 7 ^ ((fun _ : ZMod 7 ↦ 1) s₀) ≠ 1 :=
    ⟨0, by decide, (pow_one (quadMulChar 7)).symm ▸ quadMulChar_seven_ne_one⟩
  have hL2 := monicCharLPoly_pair_eq_one_sub_X (by decide) (by decide)
    quadMulChar_seven_ne_one sum_quadMulChar_seven_pair
  have hS3_card : ({0, 1, 2} : Finset (ZMod 7)).card = 3 := by decide
  have hS3_ne : ({0, 1, 2} : Finset (ZMod 7)).Nonempty := ⟨0, by decide⟩
  have hnontriv3 :
      ∃ s₀ ∈ ({0, 1, 2} : Finset (ZMod 7)), quadMulChar 7 ^ ((fun _ : ZMod 7 ↦ 1) s₀) ≠ 1 :=
    ⟨0, by decide, (pow_one (quadMulChar 7)).symm ▸ quadMulChar_seven_ne_one⟩
  refine ⟨card_monicPolys (by decide) 2, ?_, hL2,
    trace_eq_neg_one_of_LPoly_eq_one_sub_X hnontriv2 hL2, ?_,
    fun k hk ↦ sum_monicPolys_eq_zero_of_card_le (quadMulChar 7) hnontriv3 (hS3_card ▸ hk)⟩
  · rw [mem_monicIrredPolys_iff]
    have hmon : (Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 7)).Monic :=
      monic_X_pow_add_C 1 two_ne_zero
    refine ⟨hmon, natDegree_X_pow_add_C,
      irreducible_monic_quad_of_no_root hmon natDegree_X_pow_add_C ?_⟩
    intro x hx
    simp only [eval_add, eval_pow, eval_X, eval_C] at hx
    revert x hx
    decide
  · have hdeg := monicCharLPoly_natDegree_le (quadMulChar 7) hS3_ne (fun _ ↦ 1)
    omega

/-- **Sharpness counterexample 1 (`S = ∅`)**: when `S = ∅`, the degree-`k` monic weight sum equals
`p ^ k ≠ 0` for every `k ≥ 0 = (∅ : Finset (ZMod p)).card`, demonstrating that `S.Nonempty` (via
`∃ s₀ ∈ S, χ ^ (e s₀) ≠ 1`) is essential in `sum_monicPolys_eq_zero_of_card_le`. -/
theorem sum_monicPolys_empty_ne_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) (k : ℕ) :
    ∑ g ∈ monicPolys p k, shiftPolyWeight χ ∅ e g = (p : ℂ) ^ k ∧
      ∑ g ∈ monicPolys p k, shiftPolyWeight χ ∅ e g ≠ 0 := by
  have hp_pos : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  have heq : ∑ g ∈ monicPolys p k, shiftPolyWeight χ ∅ e g = (p : ℂ) ^ k := by
    simp only [shiftPolyWeight_empty, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_monicPolys (Nat.Prime.two_le Fact.out) k, Nat.cast_pow]
  exact ⟨heq, heq ▸ pow_ne_zero k hp_pos⟩

/-- **Sharpness counterexample 2 (trivialized exponent `χ ^ (e s) = 1` and sub-threshold degree
`k = S.card - 1`)**:
1. Even for the nontrivial character `quadMulChar 5 ≠ 1` and nonempty shift set `S = {0}`
   (`S.card = 1`), choosing exponent `e = 2` so that `(quadMulChar 5) ^ 2 = 1` produces the
   non-vanishing degree-`1` sum `∑ g ∈ monicPolys 5 1, shiftPolyWeight ... g = 4 ≠ 0` at
   `k = S.card = 1`.
2. For `S = {0, 1}` (`S.card = 2`) and `e = 1`, the degree `k = S.card - 1 = 1` sum equals
   `-1 ≠ 0`, showing that the threshold `S.card ≤ k` cannot be lowered to `S.card - 1 ≤ k`. -/
theorem sum_monicPolys_even_exp_mod_five_ne_zero :
    (∀ s ∈ ({0} : Finset (ZMod 5)), quadMulChar 5 ^ ((fun _ : ZMod 5 ↦ 2) s) = 1) ∧
      ∑ g ∈ monicPolys 5 1,
          shiftPolyWeight (quadMulChar 5) ({0} : Finset (ZMod 5)) (fun _ ↦ 2) g = 4 ∧
      ∑ g ∈ monicPolys 5 1,
          shiftPolyWeight (quadMulChar 5) ({0} : Finset (ZMod 5)) (fun _ ↦ 2) g ≠ 0 ∧
      ∑ g ∈ monicPolys 5 1,
          shiftPolyWeight (quadMulChar 5) ({0, 1} : Finset (ZMod 5)) (fun _ ↦ 1) g = -1 ∧
      ∑ g ∈ monicPolys 5 1,
          shiftPolyWeight (quadMulChar 5) ({0, 1} : Finset (ZMod 5)) (fun _ ↦ 1) g ≠ 0 := by
  have hsq_char : quadMulChar 5 ^ 2 = 1 := by
    ext x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, quadMulChar_apply]
    have hsq : quadraticChar (ZMod 5) (x : ZMod 5) ^ 2 = 1 :=
      quadraticChar_sq_one (Units.ne_zero x)
    exact_mod_cast hsq
  have hsum_even :
      ∑ g ∈ monicPolys 5 1,
          shiftPolyWeight (quadMulChar 5) ({0} : Finset (ZMod 5)) (fun _ ↦ 2) g = 4 := by
    rw [sum_monicPolys_one_eq]
    have hZ : (∑ x : ZMod 5, quadraticChar (ZMod 5) x ^ 2 : ℤ) = 4 := by decide
    have hprod :
        ∀ x : ZMod 5,
          ∏ s ∈ ({0} : Finset (ZMod 5)), quadMulChar 5 (x + s) ^ 2 =
            ((quadraticChar (ZMod 5) x ^ 2 : ℤ) : ℂ) := fun x ↦ by
      rw [Finset.prod_singleton, add_zero, quadMulChar_apply, Int.cast_pow]
    simp_rw [hprod]
    simpa only [← Int.cast_sum, Int.cast_ofNat] using congr_arg (Int.cast : ℤ → ℂ) hZ
  have hsum_sub :
      ∑ g ∈ monicPolys 5 1,
          shiftPolyWeight (quadMulChar 5) ({0, 1} : Finset (ZMod 5)) (fun _ ↦ 1) g = -1 := by
    rw [sum_monicPolys_one_eq]
    have hprod :
        ∀ x : ZMod 5,
          ∏ s ∈ ({0, 1} : Finset (ZMod 5)), quadMulChar 5 (x + s) ^ 1 =
            quadMulChar 5 x * quadMulChar 5 (x + 1) := fun x ↦ by
      rw [Finset.prod_pair (by decide : (0 : ZMod 5) ≠ 1), add_zero, pow_one, pow_one]
    simp_rw [hprod]
    exact sum_quadMulChar_five_pair
  have h4_ne : (4 : ℂ) ≠ 0 := by norm_num
  have hneg1_ne : (-1 : ℂ) ≠ 0 := by norm_num
  exact ⟨fun _ _ ↦ hsq_char, hsum_even, hsum_even ▸ h4_ne, hsum_sub, hsum_sub ▸ hneg1_ne⟩

end MultiplicativeShiftSum
