module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Cyclotomic $q$-th Power Descent and Kummer Prime Independence

Over the $q$-th cyclotomic field $K = \mathbb{Q}(\zeta_q)$ of prime index $q$, norm descent
shows that a nonzero integer $a$ is a $q$-th power in $K^\times$ if and only if it is a
$q$-th power in $\mathbb{Z}$, distinct primes $p_0, \dots, p_{k-1}$ are
$\mathbb{F}_q$-linearly independent in $K^\times / (K^\times)^q$, and the Kummer extension
$L = K(p_0^{1/q}, \dots, p_{k-1}^{1/q})$ has Galois group $\mathrm{Gal}(L/K) \simeq \mathbb{F}_q^k$
of order $q^k$ and degrees $[L : K] = q^k$ and $[L : \mathbb{Q}] = (q - 1)q^k$.

## Main declarations

* `PaperLib.Int.exists_pow_eq_iff_cyclotomic`: descent of $q$-th powers from
  $\mathbb{Q}(\zeta_q)$ to $\mathbb{Z}$.
* `PaperLib.Nat.not_exists_pow_prod_cyclotomic_of_lt`: $\mathbb{F}_q$-linear independence of
  distinct primes in $\mathbb{Q}(\zeta_q)^\times / (\mathbb{Q}(\zeta_q)^\times)^q$.
* `PaperLib.NumberField.kummerGalEquiv`, `PaperLib.NumberField.kummerGalEquiv_mul`,
  `PaperLib.NumberField.kummerGalEquiv_spec`: Kummer Galois isomorphism
  $\mathrm{Gal}(L/K) \simeq \mathbb{F}_q^k$.
* `PaperLib.NumberField.kummer_finrank_over_cyclotomic`,
  `PaperLib.NumberField.kummer_finrank_over_rat`: Kummer relative and absolute degree formulas
  $[L:K] = q^k$ and $[L:\mathbb{Q}] = (q-1)q^k$.
-/

public section

namespace PaperLib

open Filter Polynomial IntermediateField IsDedekindDomain
open scoped NumberField Topology BigOperators symmDiff

/-! ### Cyclotomic $q$-th power descent and Kummer prime independence -/

section CyclotomicDescent

private lemma finrank_adjoin_primitiveRoot_rat {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set F)) = q - 1 := by
  have hint : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ q - 1, Polynomial.monic_X_pow_sub_C 1 (Fact.out : q.Prime).ne_zero, by
      simp [hζ.pow_eq_one]⟩
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Fact.out : q.Prime).pos
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic q ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_cyclotomic]
  exact Nat.totient_prime Fact.out

private lemma finiteDimensional_adjoin_primitiveRoot_rat {q : ℕ} [Fact q.Prime] {F : Type*}
    [Field F] [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ζ} : Set F)) := by
  have hint : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ q - 1, Polynomial.monic_X_pow_sub_C 1 (Fact.out : q.Prime).ne_zero, by
      simp [hζ.pow_eq_one]⟩
  exact IntermediateField.adjoin.finiteDimensional hint

theorem IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    {ζ x y : F} (hζ : IsPrimitiveRoot ζ q) (hxy : x ^ q = y ^ q) :
    ∃ m < q, x = ζ ^ m * y := by
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (Fact.out : q.Prime).ne_zero, pow_eq_zero_iff (Fact.out : q.Prime).ne_zero] at hxy
    exact ⟨0, (Fact.out : q.Prime).pos, by simp [hxy]⟩
  · have hdiv : (x / y) ^ q = 1 := by
      rw [div_pow, hxy, div_self (pow_ne_zero q hy)]
    obtain ⟨m, hm, hζm⟩ := hζ.eq_pow_of_pow_eq_one hdiv
    refine ⟨m, hm, ?_⟩
    rw [hζm, div_mul_cancel₀ _ hy]

/-- **Cyclotomic $q$-th power descent**: for a prime $q$ and a nonzero integer $a \in \mathbb{Z}$,
$a$ is a $q$-th power in $K = \mathbb{Q}(\zeta_q)$ if and only if $a$ is a $q$-th power in
$\mathbb{Z}$. -/
theorem Int.exists_pow_eq_iff_cyclotomic {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {a : ℤ} (ha : a ≠ 0) :
    (∃ α : IntermediateField.adjoin ℚ ({ζ} : Set F),
      α ^ q = algebraMap ℤ (IntermediateField.adjoin ℚ ({ζ} : Set F)) a) ↔
      (∃ y : ℤ, y ^ q = a) := by
  let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  have hfin_dim : FiniteDimensional ℚ K := finiteDimensional_adjoin_primitiveRoot_rat hζ
  have hfin_alg : @Module.Finite ℚ K _ _ (@Algebra.toModule ℚ K _ _ DivisionRing.toRatAlgebra) := by
    convert hfin_dim
    exact Subsingleton.elim _ _
  have hfree : @Module.Free ℚ K _ _ (@Algebra.toModule ℚ K _ _ DivisionRing.toRatAlgebra) :=
    @Module.Free.of_divisionRing ℚ K _ _ (@Algebra.toModule ℚ K _ _ DivisionRing.toRatAlgebra)
  have hfin : Module.finrank ℚ K = q - 1 := finrank_adjoin_primitiveRoot_rat hζ
  constructor
  · rintro ⟨α, hα⟩
    have haK : algebraMap ℤ K a ≠ 0 := Int.cast_ne_zero.mpr ha
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Fact.out : q.Prime).ne_zero] at hα
      exact haK hα.symm
    let n : ℚ := Algebra.norm ℚ α
    have hn0 : n ≠ 0 :=
      (@Algebra.norm_ne_zero_iff ℚ K _ _ _ _ _ hfree hfin_alg α).mpr hα0
    have hnq : n ^ q = (a : ℚ) ^ (q - 1) := by
      calc
        n ^ q = Algebra.norm ℚ (α ^ q) := (map_pow (Algebra.norm ℚ) α q).symm
        _ = Algebra.norm ℚ (algebraMap ℚ K (a : ℚ)) := by
          rw [hα]
          simp
        _ = (a : ℚ) ^ Module.finrank ℚ K := by
          rw [Algebra.norm_algebraMap (S := K)]
          congr 2
          exact Subsingleton.elim _ _
        _ = (a : ℚ) ^ (q - 1) := by rw [hfin]
    set r : ℚ := (a : ℚ) * n⁻¹
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hq_ge : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
    have hrq : r ^ q = (a : ℚ) := by
      calc
        r ^ q = (a : ℚ) ^ q * (n ^ q)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (a : ℚ) ^ q * ((a : ℚ) ^ (q - 1))⁻¹ := by rw [hnq]
        _ = (a : ℚ) ^ (q - 1 + 1) * ((a : ℚ) ^ (q - 1))⁻¹ := by
          rw [Nat.sub_add_cancel hq_ge]
        _ = (a : ℚ) * ((a : ℚ) ^ (q - 1) * ((a : ℚ) ^ (q - 1))⁻¹) := by
          rw [pow_succ']
          ring
        _ = (a : ℚ) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ haQ), mul_one]
    have hint : IsIntegral ℤ r := by
      refine ⟨Polynomial.X ^ q - Polynomial.C a,
        Polynomial.monic_X_pow_sub_C a (Fact.out : q.Prime).ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp [hrq]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨y, Int.cast_injective (α := ℚ) ?_⟩
    have hy' : (y : ℚ) = r := hy
    push_cast
    rw [hy', hrq]
  · rintro ⟨y, rfl⟩
    exact ⟨algebraMap ℤ K y, by rw [map_pow]⟩

/-- **$\mathbb{F}_q$-linear independence of distinct primes in $K^\times / (K^\times)^q$**:
for pairwise distinct primes $p_0, \dots, p_{k-1}$ and exponents $0 \le c_i < q$, the product
$\prod_i p_i^{c_i}$ is a $q$-th power in $K = \mathbb{Q}(\zeta_q)$ if and only if every
$c_i = 0$. -/
theorem Nat.not_exists_pow_prod_cyclotomic_of_lt {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {k : ℕ} {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {c : Fin k → ℕ}
    (hc : ∀ i, c i < q) :
    (∃ α : IntermediateField.adjoin ℚ ({ζ} : Set F),
      α ^ q = algebraMap ℕ (IntermediateField.adjoin ℚ ({ζ} : Set F)) (∏ i, p i ^ c i)) ↔
      ∀ i, c i = 0 := by
  set K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  have hprod_pos : 0 < ∏ i, p i ^ c i :=
    Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos _
  have hprod_ne : ((∏ i, p i ^ c i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hprod_pos.ne'
  have hcast :
      algebraMap ℕ K (∏ i, p i ^ c i) =
        algebraMap ℤ K ((∏ i, p i ^ c i : ℕ) : ℤ) := by
    simp
  rw [hcast, Int.exists_pow_eq_iff_cyclotomic hζ hprod_ne]
  constructor
  · rintro ⟨y, hy⟩ i
    have hy_abs : y.natAbs ^ q = ∏ j, p j ^ c j := by
      have h := congrArg Int.natAbs hy
      simpa [Int.natAbs_pow] using h
    have hfact := congrArg (fun n : ℕ ↦ n.factorization (p i)) hy_abs
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_prod (fun j _ ↦ (pow_pos (hp_prime j).pos _).ne')] at hfact
    simp only [Finset.sum_apply'] at hfact
    have hsum :
        (∑ j : Fin k, (p j ^ c j).factorization (p i)) = c i := by
      rw [Finset.sum_eq_single i]
      · rw [(hp_prime i).factorization_pow, Finsupp.single_eq_same]
      · intro j _ hji
        rw [(hp_prime j).factorization_pow, Finsupp.single_eq_of_ne (hp_inj.ne hji.symm)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hfact
    have hdvd : q ∣ c i := ⟨y.natAbs.factorization (p i), hfact.symm⟩
    exact Nat.eq_zero_of_dvd_of_lt hdvd (hc i)
  · intro hc0
    refine ⟨1, ?_⟩
    have hprod1 : (∏ i, p i ^ c i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [hc0 i, pow_zero]
    simp [hprod1]

end CyclotomicDescent

/-! ### Splitting-field and Galois setup for Kummer extensions -/

section KummerGaloisSetup

private lemma splits_X_pow_sub_C_of_primitiveRoot {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    {ζ α : L} (hζ : IsPrimitiveRoot ζ q) :
    (Polynomial.X ^ q - Polynomial.C (α ^ q)).Splits := by
  classical
  by_cases hα0 : α = 0
  · subst hα0
    rw [zero_pow (Fact.out : q.Prime).ne_zero, map_zero, sub_zero]
    exact Splits.X_pow q
  · have hroots_inj : Set.InjOn (fun m : ℕ ↦ ζ ^ m * α) (Finset.range q : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ hmul
      exact hζ.injOn_pow hm₁ hm₂ (mul_right_cancel₀ hα0 hmul)
    have hroots_sub :
        ∀ x ∈ (Finset.range q).image (fun m : ℕ ↦ ζ ^ m * α),
          x ∈ (Polynomial.X ^ q - Polynomial.C (α ^ q)).roots := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨m, _, rfl⟩ := hx
      rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (Fact.out : q.Prime).pos _),
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, mul_pow, ← pow_mul, mul_comm m q, pow_mul, hζ.pow_eq_one,
        one_pow, one_mul, sub_self]
    have hcard :
        (Polynomial.X ^ q - Polynomial.C (α ^ q)).natDegree ≤
          (Polynomial.X ^ q - Polynomial.C (α ^ q)).roots.card := by
      rw [Polynomial.natDegree_X_pow_sub_C]
      let s : Finset L := (Finset.range q).image (fun m : ℕ ↦ ζ ^ m * α)
      have hle_ms : s.val ≤ (Polynomial.X ^ q - Polynomial.C (α ^ q)).roots :=
        (Multiset.le_iff_subset s.nodup).mpr hroots_sub
      conv_lhs => rw [← Finset.card_range q, ← Finset.card_image_of_injOn hroots_inj]
      exact Multiset.card_le_card hle_ms
    exact Polynomial.splits_iff_card_roots.mpr (le_antisymm (Polynomial.card_roots' _) hcard)

private lemma separable_prod_X_pow_sub_C_of_inj {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [CharZero F] {s : Finset ℤ} (hs0 : ∀ c ∈ s, c ≠ 0) :
    (∏ c ∈ s, (Polynomial.X ^ q - Polynomial.C (algebraMap ℤ F c))).Separable := by
  refine Polynomial.separable_prod' (fun c₁ hc₁ c₂ hc₂ hne ↦ ?_) (fun c hc ↦ ?_)
  · refine isCoprime_of_dvd _ _ (fun h ↦ Polynomial.X_pow_sub_C_ne_zero
      (Fact.out : q.Prime).pos _ h.1) ?_
    intro z hz_nu _ h1 h2
    rw [mem_nonunits_iff, Polynomial.isUnit_iff_degree_eq_zero] at hz_nu
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (z.map (algebraMap F (AlgebraicClosure F)))
      (by rwa [Polynomial.degree_map])
    have hw1 : Polynomial.aeval w (Polynomial.X ^ q - Polynomial.C (algebraMap ℤ F c₁)) = 0 := by
      have hdvd := Polynomial.map_dvd (algebraMap F (AlgebraicClosure F)) h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hw
    have hw2 : Polynomial.aeval w (Polynomial.X ^ q - Polynomial.C (algebraMap ℤ F c₂)) = 0 := by
      have hdvd := Polynomial.map_dvd (algebraMap F (AlgebraicClosure F)) h2
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hw
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hw1 hw2
    have hceq : algebraMap ℤ (AlgebraicClosure F) c₁ = algebraMap ℤ (AlgebraicClosure F) c₂ := by
      simpa using hw1.symm.trans hw2
    exact hne (Int.cast_injective hceq)
  · exact Polynomial.separable_X_pow_sub_C _ (NeZero.ne (q : F)) (Int.cast_ne_zero.mpr (hs0 c hc))

private lemma isSplittingField_adjoin_radicals_rat {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] (ζ : F) (hζ : IsPrimitiveRoot ζ q) {l : ℕ}
    {a : Fin l → ℤ} (ha : ∀ j, a j ≠ 0) {α : Fin l → F}
    (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
    let L := IntermediateField.adjoin K (Set.range α)
    let s : Finset ℤ := insert 1 (Finset.univ.image a)
    let P : ℚ[X] := ∏ c ∈ s, (Polynomial.X ^ q - Polynomial.C (algebraMap ℤ ℚ c))
    P.Separable ∧ P.IsSplittingField ℚ L := by
  classical
  intro K L s P
  have hs0 : ∀ c ∈ s, c ≠ 0 := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact one_ne_zero
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc'
      exact ha j
  have hP_sep : P.Separable := separable_prod_X_pow_sub_C_of_inj hs0
  have hP_ne : P ≠ 0 := hP_sep.ne_zero
  let ζ_L : L := algebraMap K L ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζ_L : IsPrimitiveRoot ζ_L q :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val) Subtype.val_injective).mp hζ
  let α_L : Fin l → L := fun j ↦ ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have hα_L_pow : ∀ j, α_L j ^ q = algebraMap ℤ L (a j) := fun j ↦
    Subtype.ext (by simpa [α_L] using hα j)
  have hP_splits : (P.map (algebraMap ℚ L)).Splits := by
    rw [Polynomial.map_prod]
    refine Splits.prod fun c hc ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · have h1 : (algebraMap ℚ L (algebraMap ℤ ℚ 1)) = (1 : L) ^ q := by simp
      rw [h1]
      exact splits_X_pow_sub_C_of_primitiveRoot hζ_L
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc'
      have hj : algebraMap ℚ L (algebraMap ℤ ℚ (a j)) = α_L j ^ q := by
        rw [hα_L_pow j]
        simp
      rw [hj]
      exact splits_X_pow_sub_C_of_primitiveRoot hζ_L
  have hP_adjoin : Algebra.adjoin ℚ (P.rootSet L : Set L) = ⊤ := by
    have hζ_mem : ζ_L ∈ P.rootSet L := by
      rw [Polynomial.mem_rootSet]
      refine ⟨hP_ne, ?_⟩
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_insert_self 1 _) ?_
      simp [ζ_L, hζ_L.pow_eq_one]
    have hα_mem : ∀ j, α_L j ∈ P.rootSet L := fun j ↦ by
      rw [Polynomial.mem_rootSet]
      refine ⟨hP_ne, ?_⟩
      rw [map_prod]
      refine Finset.prod_eq_zero
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ j))) ?_
      simp [hα_L_pow j]
    let M := IntermediateField.adjoin ℚ (insert ζ (Set.range α))
    have hK_le_M : (K : Set F) ⊆ (M : Set F) := by
      have hle : K ≤ M := IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert ζ _)
      exact fun x hx ↦ hle hx
    have hL_sub : (L : Set F) ⊆ (M : Set F) := by
      intro x hx
      refine IntermediateField.adjoin_induction (F := K) (E := F)
        (motive := fun y _ ↦ y ∈ M)
        (fun y hy ↦ by
          rcases hy with ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
        (fun c ↦ hK_le_M c.2)
        (fun _ _ _ _ hu hv ↦ add_mem hu hv)
        (fun _ _ hu ↦ inv_mem hu)
        (fun _ _ _ _ hu hv ↦ mul_mem hu hv)
        hx
    have htop_int : IntermediateField.adjoin ℚ (P.rootSet L : Set L) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx_mem : (x : F) ∈ M := hL_sub x.2
      have hmap_le :
          M ≤ (IntermediateField.adjoin ℚ (P.rootSet L : Set L)).map
              (IsScalarTower.toAlgHom ℚ L F) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (rfl | ⟨j, rfl⟩)
        · exact ⟨ζ_L, IntermediateField.subset_adjoin ℚ _ hζ_mem, rfl⟩
        · exact ⟨α_L j, IntermediateField.subset_adjoin ℚ _ (hα_mem j), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hmap_le hx_mem
      have hy_eq : y = x := Subtype.ext hyx
      rwa [← hy_eq]
    have halg_int : ∀ x ∈ (P.rootSet L : Set L), IsAlgebraic ℚ x := fun x hx ↦
      ⟨P, hP_ne, (Polynomial.mem_rootSet.mp hx).2⟩
    have hsub := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg_int
    rw [htop_int, IntermediateField.top_toSubalgebra] at hsub
    exact hsub.symm
  exact ⟨hP_sep, ⟨hP_splits, hP_adjoin⟩⟩

end KummerGaloisSetup

namespace NumberField

/-- Adjoining $q$-th roots $\alpha_j$ ($\alpha_j^q = a_j \in \mathbb{Z} \setminus \{0\}$) to
$K = \mathbb{Q}(\zeta_q)$ yields a Galois extension over $\mathbb{Q}$. -/
theorem isGalois_adjoin_radicals_rat {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    IsGalois ℚ
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) := by
  obtain ⟨hP_sep, hP_split⟩ := isSplittingField_adjoin_radicals_rat ζ hζ ha hα
  let := hP_split
  exact IsGalois.of_separable_splitting_field hP_sep

/-- Adjoining $q$-th roots $\alpha_j$ ($\alpha_j^q = a_j \in \mathbb{Z} \setminus \{0\}$) to
$K = \mathbb{Q}(\zeta_q)$ yields a finite-dimensional extension over $\mathbb{Q}$. -/
theorem finiteDimensional_adjoin_radicals_rat {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    FiniteDimensional ℚ
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) := by
  obtain ⟨_, hP_split⟩ := isSplittingField_adjoin_radicals_rat ζ hζ ha hα
  let := hP_split
  exact Polynomial.IsSplittingField.finiteDimensional
    (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α))
    (∏ c ∈ insert 1 (Finset.univ.image a), (Polynomial.X ^ q - Polynomial.C (algebraMap ℤ ℚ c)))

/-- Adjoining $q$-th roots $\alpha_j$ ($\alpha_j^q = a_j \in \mathbb{Z} \setminus \{0\}$) to
$K = \mathbb{Q}(\zeta_q)$ yields a finite-dimensional extension over $K$. -/
theorem finiteDimensional_adjoin_radicals_over_cyclotomic {q : ℕ} [Fact q.Prime]
    {F : Type*} [Field F] [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ}
    {a : Fin l → ℤ} (ha : ∀ j, a j ≠ 0) {α : Fin l → F}
    (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    FiniteDimensional (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) := by
  have := finiteDimensional_adjoin_radicals_rat hζ ha hα
  exact FiniteDimensional.right ℚ
    (IntermediateField.adjoin ℚ ({ζ} : Set F))
    (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α))

/-- Adjoining $q$-th roots $\alpha_j$ ($\alpha_j^q = a_j \in \mathbb{Z} \setminus \{0\}$) to
$K = \mathbb{Q}(\zeta_q)$ yields a Galois extension over $K$. -/
theorem isGalois_adjoin_radicals_over_cyclotomic {q : ℕ} [Fact q.Prime] {F : Type*}
    [Field F] [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ}
    {a : Fin l → ℤ} (ha : ∀ j, a j ≠ 0) {α : Fin l → F}
    (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    IsGalois (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) := by
  have := isGalois_adjoin_radicals_rat hζ ha hα
  have : IsScalarTower ℚ (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IsGalois.tower_top_of_isGalois ℚ
    (IntermediateField.adjoin ℚ ({ζ} : Set F))
    (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α))

/-- **Kummer Galois homomorphism**: for $K = \mathbb{Q}(\zeta_q)$ and
$L = K(\alpha_0, \dots, \alpha_{l-1})$ with $\alpha_j^q = a_j \in \mathbb{Z} \setminus \{0\}$,
each $\sigma \in \mathrm{Gal}(L / K)$ acts on $\alpha_j$ via
$\sigma(\alpha_j) = \zeta_q^{\chi(\sigma)_j} \alpha_j$ for a unique exponent vector
$\chi(\sigma) \in \mathbb{F}_q^l$, and $\chi$ is an injective group homomorphism. -/
noncomputable def kummerExponentHom {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (_ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j))
    (σ : IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) :
    Fin l → ZMod q :=
  fun j ↦
    let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
    let L := IntermediateField.adjoin K (Set.range α)
    let α_L : L := ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have hpow : (σ α_L : F) ^ q = α j ^ q := by
      have h1 : (σ α_L) ^ q = σ (α_L ^ q) := (map_pow σ α_L q).symm
      have h2 : α_L ^ q = algebraMap K L (algebraMap ℤ K (a j)) :=
        Subtype.ext (by simpa [α_L] using hα j)
      rw [h2, σ.commutes] at h1
      have h3 := congrArg (algebraMap L F) h1
      simpa [α_L, hα j] using h3
    ((IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ hpow).choose : ZMod q)

theorem kummerExponentHom_spec {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j))
    (σ : IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α))
    (j : Fin l) :
    (σ ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : F) =
      ζ ^ (kummerExponentHom hζ ha hα σ j).val * α j := by
  dsimp only [kummerExponentHom]
  let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  let L := IntermediateField.adjoin K (Set.range α)
  let α_L : L := ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have hpow : (σ α_L : F) ^ q = α j ^ q := by
    have h1 : (σ α_L) ^ q = σ (α_L ^ q) := (map_pow σ α_L q).symm
    have h2 : α_L ^ q = algebraMap K L (algebraMap ℤ K (a j)) :=
      Subtype.ext (by simpa [α_L] using hα j)
    rw [h2, σ.commutes] at h1
    simpa [α_L, hα j] using congrArg Subtype.val h1
  have hm_lt : (IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ hpow).choose < q :=
    (IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ hpow).choose_spec.1
  have hm_eq : ((IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ hpow).choose : ZMod q).val =
      (IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ hpow).choose := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
  rw [hm_eq]
  exact (IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ hpow).choose_spec.2

theorem kummerExponentHom_mul {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j))
    (σ τ : IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)) :
    kummerExponentHom hζ ha hα (σ * τ) =
      kummerExponentHom hζ ha hα σ + kummerExponentHom hζ ha hα τ := by
  have : CharZero F :=
    ⟨fun m n h ↦ Nat.cast_injective ((algebraMap ℚ F).injective (by simpa using h))⟩
  ext j
  let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  let L := IntermediateField.adjoin K (Set.range α)
  let ζ_K : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  let ζ_L : L := algebraMap K L ζ_K
  let α_L : L := ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have hτ : τ α_L = ζ_L ^ (kummerExponentHom hζ ha hα τ j).val * α_L :=
    Subtype.ext (by simpa [ζ_L, ζ_K, α_L] using kummerExponentHom_spec hζ ha hα τ j)
  have hσ : σ α_L = ζ_L ^ (kummerExponentHom hζ ha hα σ j).val * α_L :=
    Subtype.ext (by simpa [ζ_L, ζ_K, α_L] using kummerExponentHom_spec hζ ha hα σ j)
  have hστ : (σ * τ) α_L =
      ζ_L ^ ((kummerExponentHom hζ ha hα σ j).val + (kummerExponentHom hζ ha hα τ j).val) *
        α_L := by
    rw [AlgEquiv.mul_apply, hτ, map_mul, map_pow, show σ ζ_L = ζ_L from σ.commutes ζ_K, hσ]
    ring
  have hστ_F := congrArg Subtype.val hστ
  have hspec := kummerExponentHom_spec hζ ha hα (σ * τ) j
  have hlhs : (((σ * τ) α_L : L) : F) = ζ ^ (kummerExponentHom hζ ha hα (σ * τ) j).val * α j :=
    hspec
  rw [hlhs] at hστ_F
  have hrhs :
      ((ζ_L ^ ((kummerExponentHom hζ ha hα σ j).val +
        (kummerExponentHom hζ ha hα τ j).val) * α_L : L) : F) =
      ζ ^ ((kummerExponentHom hζ ha hα σ j).val +
        (kummerExponentHom hζ ha hα τ j).val) * α j := by
    simp [ζ_L, ζ_K, α_L]
  rw [hrhs] at hστ_F
  have hα0 : α j ≠ 0 := by
    intro h0
    have hαj := hα j
    rw [h0, zero_pow (Fact.out : q.Prime).ne_zero] at hαj
    exact Int.cast_ne_zero.mpr (ha j) hαj.symm
  have hpow_eq :
      ζ ^ (kummerExponentHom hζ ha hα (σ * τ) j).val =
        ζ ^ ((kummerExponentHom hζ ha hα σ j).val + (kummerExponentHom hζ ha hα τ j).val) :=
    mul_right_cancel₀ hα0 hστ_F
  let m₁ := (kummerExponentHom hζ ha hα (σ * τ) j).val
  let m₂ := (kummerExponentHom hζ ha hα σ j).val + (kummerExponentHom hζ ha hα τ j).val
  have hmod : (m₁ : ZMod q) = (m₂ : ZMod q) := by
    rcases le_total m₁ m₂ with hle | hle
    · have h1 : ζ ^ (m₂ - m₁) = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero m₁ (hζ.ne_zero (Fact.out : q.Prime).ne_zero))
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow_eq]
      obtain ⟨d, hd⟩ := (hζ.pow_eq_one_iff_dvd (m₂ - m₁)).mp h1
      have hm₂_eq : m₂ = m₁ + q * d := by omega
      rw [hm₂_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · have h1 : ζ ^ (m₁ - m₂) = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero m₂ (hζ.ne_zero (Fact.out : q.Prime).ne_zero))
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow_eq]
      obtain ⟨d, hd⟩ := (hζ.pow_eq_one_iff_dvd (m₁ - m₂)).mp h1
      have hm₁_eq : m₁ = m₂ + q * d := by omega
      rw [hm₁_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [Pi.add_apply]
  dsimp only [m₁, m₂, kummerExponentHom] at hmod ⊢
  simpa [ZMod.natCast_zmod_val] using hmod

theorem kummerExponentHom_one {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    kummerExponentHom hζ ha hα 1 = 0 := by
  have h := kummerExponentHom_mul hζ ha hα 1 1
  rw [one_mul] at h
  have hsub := congrArg (· - kummerExponentHom hζ ha hα 1) h
  simpa using hsub.symm

theorem kummerExponentHom_injective {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j)) :
    Function.Injective (kummerExponentHom hζ ha hα) := by
  intro σ τ hst
  let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  let L := IntermediateField.adjoin K (Set.range α)
  ext x
  have hfix : ∀ y (hy : y ∈ L), σ ⟨y, hy⟩ = τ ⟨y, hy⟩ := by
    intro y hy
    refine IntermediateField.adjoin_induction (F := K) (E := F)
      (motive := fun z hz ↦ σ ⟨z, hz⟩ = τ ⟨z, hz⟩)
      (fun z hz ↦ by
        rcases hz with ⟨j, rfl⟩
        apply Subtype.ext
        rw [kummerExponentHom_spec hζ ha hα σ j, kummerExponentHom_spec hζ ha hα τ j, hst])
      (fun c ↦ (σ.commutes c).trans (τ.commutes c).symm)
      (fun u v hu hv hiu hiv ↦ by
        have hadd : (⟨u + v, add_mem hu hv⟩ : L) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
        rw [hadd, map_add, map_add, hiu, hiv])
      (fun u hu hiu ↦ by
        have hinv : (⟨u⁻¹, inv_mem hu⟩ : L) = (⟨u, hu⟩ : L)⁻¹ := rfl
        rw [hinv, map_inv₀, map_inv₀, hiu])
      (fun u v hu hv hiu hiv ↦ by
        have hmul : (⟨u * v, mul_mem hu hv⟩ : L) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
        rw [hmul, map_mul, map_mul, hiu, hiv])
      hy
  exact congrArg Subtype.val (hfix x.1 x.2)

/-- **Kummer Galois isomorphism for distinct primes**: for $K = \mathbb{Q}(\zeta_q)$ and
$L = K(\pi_0, \dots, \pi_{k-1})$ where $p_0, \dots, p_{k-1}$ are pairwise distinct primes and
$\pi_i^q = p_i$, the map $\sigma \mapsto (\chi_0(\sigma), \dots, \chi_{k-1}(\sigma))$ with
$\sigma(\pi_i) = \zeta_q^{\chi_i(\sigma)} \pi_i$ is a bijection
$\mathrm{Gal}(L / K) \simeq \mathbb{F}_q^k$ that is multiplicative into addition. -/
noncomputable def kummerGalEquiv {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {k : ℕ} {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {π : Fin k → F}
    (hπ : ∀ i, π i ^ q = algebraMap ℕ F (p i)) :
    (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) ≃
      (Fin k → ZMod q) := by
  let a : Fin k → ℤ := fun i ↦ (p i : ℤ)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero
  have hα : ∀ i, π i ^ q = algebraMap ℤ F (a i) := fun i ↦ by
    simpa [a] using hπ i
  let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  let L := IntermediateField.adjoin K (Set.range π)
  have : IsGalois K L := isGalois_adjoin_radicals_over_cyclotomic hζ ha hα
  have : FiniteDimensional K L := finiteDimensional_adjoin_radicals_over_cyclotomic hζ ha hα
  let χ := kummerExponentHom hζ ha hα
  have hχ_inj : Function.Injective χ := kummerExponentHom_injective hζ ha hα
  let W : AddSubgroup (Fin k → ZMod q) :=
    { carrier := Set.range χ
      zero_mem' := ⟨1, kummerExponentHom_one hζ ha hα⟩
      add_mem' := by
        rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
        exact ⟨σ * τ, kummerExponentHom_mul hζ ha hα σ τ⟩
      neg_mem' := by
        rintro _ ⟨σ, rfl⟩
        refine ⟨σ⁻¹, ?_⟩
        have h := kummerExponentHom_mul hζ ha hα σ σ⁻¹
        rw [mul_inv_cancel, kummerExponentHom_one hζ ha hα] at h
        exact eq_neg_of_add_eq_zero_right h.symm }
  let W_sub : Submodule (ZMod q) (Fin k → ZMod q) :=
    { W with
      smul_mem' := by
        intro c v hv
        have hsmul : c • v = c.val • v := by
          ext i
          simp
        rw [hsmul]
        exact W.nsmul_mem hv c.val }
  have hW_top : W_sub = ⊤ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W_sub
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      have htop : W_sub = ⊤ := by
        have hsup := hC.sup_eq_top
        rw [hbot, sup_bot_eq] at hsup
        exact hsup
      exact hne htop
    obtain ⟨w, hwC, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
    let φ : (Fin k → ZMod q) →ₗ[ZMod q] ZMod q :=
      (LinearMap.proj (R := ZMod q) (φ := fun _ : Fin k ↦ ZMod q) i₀).comp
        (C.projection W_sub hC.symm)
    have hproj_w : C.projection W_sub hC.symm w = w :=
      Submodule.projection_apply_of_mem_left hC.symm hwC
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hval := LinearMap.congr_fun h0 w
      simp only [φ, LinearMap.comp_apply, hproj_w, LinearMap.proj_apply,
        LinearMap.zero_apply] at hval
      exact hi₀ hval
    have hφ_vanish : ∀ u ∈ W_sub, φ u = 0 := by
      intro u hu
      have hproj_u : C.projection W_sub hC.symm u = 0 :=
        Submodule.projection_apply_of_mem_right hC.symm hu
      simp only [φ, LinearMap.comp_apply, hproj_u, LinearMap.proj_apply, Pi.zero_apply]
    let c : Fin k → ℕ := fun i ↦ (φ (Pi.single i 1)).val
    have hc_lt : ∀ i, c i < q := fun i ↦ ZMod.val_lt _
    have hc_not_all_zero : ¬ ∀ i, c i = 0 := by
      intro hall
      apply hφ_ne
      apply LinearMap.ext
      intro v
      have hv_eq : v = ∑ i : Fin k, v i • Pi.single i (1 : ZMod q) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq, map_sum, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul]
      have hsingle0 : φ (Pi.single i 1) = 0 := by
        have hval0 : (φ (Pi.single i 1)).val = 0 := hall i
        exact (ZMod.val_eq_zero _).mp hval0
      rw [hsingle0, smul_zero]
    let ζ_K : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    let ζ_L : L := algebraMap K L ζ_K
    have hζ_L_pow : ζ_L ^ q = 1 := Subtype.ext (by simpa [ζ_L, ζ_K] using hζ.pow_eq_one)
    let π_L : Fin k → L := fun i ↦ ⟨π i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    let γ : L := ∏ i : Fin k, π_L i ^ c i
    have hγ_fix : ∀ σ : L ≃ₐ[K] L, σ γ = γ := by
      intro σ
      have hσ_term : ∀ i : Fin k, σ (π_L i ^ c i) = ζ_L ^ ((χ σ i).val * c i) * π_L i ^ c i := by
        intro i
        have hσi : σ (π_L i) = ζ_L ^ (χ σ i).val * π_L i :=
          Subtype.ext (by simpa [ζ_L, ζ_K, π_L, χ] using kummerExponentHom_spec hζ ha hα σ i)
        rw [map_pow, hσi, mul_pow, ← pow_mul]
      calc
        σ γ = ∏ i : Fin k, σ (π_L i ^ c i) := map_prod σ _ _
        _ = ∏ i : Fin k, (ζ_L ^ ((χ σ i).val * c i) * π_L i ^ c i) :=
          Finset.prod_congr rfl fun i _ ↦ hσ_term i
        _ = (∏ i : Fin k, ζ_L ^ ((χ σ i).val * c i)) * γ := by
          rw [Finset.prod_mul_distrib]
        _ = ζ_L ^ (∑ i : Fin k, (χ σ i).val * c i) * γ := by
          rw [Finset.prod_pow_eq_pow_sum]
        _ = γ := by
          have hsum_mod : (∑ i : Fin k, (χ σ i).val * c i) % q = 0 := by
            rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
            push_cast
            have hφ_apply : φ (χ σ) = 0 := hφ_vanish (χ σ) ⟨σ, rfl⟩
            have hv_eq : χ σ = ∑ i : Fin k, χ σ i • Pi.single i (1 : ZMod q) := by
              ext j
              simp [Finset.sum_apply, Pi.single_apply]
            rw [hv_eq, map_sum] at hφ_apply
            simp only [map_smul, smul_eq_mul] at hφ_apply
            simpa [c, ZMod.natCast_zmod_val] using hφ_apply
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
          rw [hm, pow_mul, hζ_L_pow, one_pow, one_mul]
    obtain ⟨α₀, hα₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed γ).mpr hγ_fix
    have hα₀_pow : α₀ ^ q = algebraMap ℕ K (∏ i, p i ^ c i) := by
      apply (algebraMap K L).injective
      rw [map_pow, hα₀]
      have hγ_pow : γ ^ q = algebraMap ℕ L (∏ i, p i ^ c i) := by
        calc
          γ ^ q = ∏ i : Fin k, (π_L i ^ c i) ^ q := (Finset.prod_pow _ _ _).symm
          _ = ∏ i : Fin k, (π_L i ^ q) ^ c i :=
            Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
          _ = ∏ i : Fin k, algebraMap ℕ L (p i ^ c i) :=
            Finset.prod_congr rfl fun i _ ↦ by
              have hi : π_L i ^ q = algebraMap ℕ L (p i) := Subtype.ext (hπ i)
              rw [hi, map_pow]
          _ = algebraMap ℕ L (∏ i, p i ^ c i) := (map_prod (algebraMap ℕ L) _ _).symm
      rw [hγ_pow]
      rfl
    exact hc_not_all_zero
      ((Nat.not_exists_pow_prod_cyclotomic_of_lt hζ hp_prime hp_inj hc_lt).mp ⟨α₀, hα₀_pow⟩)
  have hχ_surj : Function.Surjective χ := by
    intro v
    have hv : v ∈ W_sub := hW_top ▸ Submodule.mem_top
    exact hv
  exact Equiv.ofBijective χ ⟨hχ_inj, hχ_surj⟩

theorem kummerGalEquiv_mul {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {k : ℕ} {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {π : Fin k → F}
    (hπ : ∀ i, π i ^ q = algebraMap ℕ F (p i))
    (σ τ : IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) :
    kummerGalEquiv hζ hp_prime hp_inj hπ (σ * τ) =
      kummerGalEquiv hζ hp_prime hp_inj hπ σ + kummerGalEquiv hζ hp_prime hp_inj hπ τ := by
  simp only [kummerGalEquiv]
  exact kummerExponentHom_mul hζ
    (a := fun i ↦ (p i : ℤ))
    (fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero)
    (fun i ↦ by simpa using hπ i) σ τ

theorem kummerGalEquiv_spec {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {k : ℕ} {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {π : Fin k → F}
    (hπ : ∀ i, π i ^ q = algebraMap ℕ F (p i))
    (σ : IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π))
    (i : Fin k) :
    (σ ⟨π i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : F) =
      ζ ^ (kummerGalEquiv hζ hp_prime hp_inj hπ σ i).val * π i := by
  simp only [kummerGalEquiv]
  exact kummerExponentHom_spec hζ
    (a := fun i ↦ (p i : ℤ))
    (fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero)
    (fun i ↦ by simpa using hπ i) σ i

/-- **Kummer relative degree**: $[K(\pi_0, \dots, \pi_{k-1}) : K] = q^k$ for pairwise distinct
primes $p_0, \dots, p_{k-1}$ over $K = \mathbb{Q}(\zeta_q)$. -/
theorem kummer_finrank_over_cyclotomic {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {k : ℕ} {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {π : Fin k → F}
    (hπ : ∀ i, π i ^ q = algebraMap ℕ F (p i)) :
    Module.finrank (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) =
      q ^ k := by
  let a : Fin k → ℤ := fun i ↦ (p i : ℤ)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero
  have hα : ∀ i, π i ^ q = algebraMap ℤ F (a i) := fun i ↦ by simpa [a] using hπ i
  have : IsGalois (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) :=
    isGalois_adjoin_radicals_over_cyclotomic hζ ha hα
  have : FiniteDimensional (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) :=
    finiteDimensional_adjoin_radicals_over_cyclotomic hζ ha hα
  rw [← IsGalois.card_aut_eq_finrank,
    Nat.card_congr (kummerGalEquiv hζ hp_prime hp_inj hπ)]
  simp

/-- **Kummer absolute degree**: $[K(\pi_0, \dots, \pi_{k-1}) : \mathbb{Q}] = (q - 1)q^k$ for
pairwise distinct primes $p_0, \dots, p_{k-1}$ over $K = \mathbb{Q}(\zeta_q)$. -/
theorem kummer_finrank_over_rat {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {k : ℕ} {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {π : Fin k → F}
    (hπ : ∀ i, π i ^ q = algebraMap ℕ F (p i)) :
    Module.finrank ℚ
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) =
      (q - 1) * q ^ k := by
  let a : Fin k → ℤ := fun i ↦ (p i : ℤ)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero
  have hα : ∀ i, π i ^ q = algebraMap ℤ F (a i) := fun i ↦ by simpa [a] using hπ i
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ζ} : Set F)) :=
    finiteDimensional_adjoin_primitiveRoot_rat hζ
  have : FiniteDimensional (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) :=
    finiteDimensional_adjoin_radicals_over_cyclotomic hζ ha hα
  have : IsScalarTower ℚ (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← Module.finrank_mul_finrank ℚ
      (IntermediateField.adjoin ℚ ({ζ} : Set F))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range π)),
    finrank_adjoin_primitiveRoot_rat hζ,
    kummer_finrank_over_cyclotomic hζ hp_prime hp_inj hπ]

end NumberField

end PaperLib

end
