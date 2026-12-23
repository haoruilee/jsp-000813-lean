module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.EffectiveBounds.Regulator
public import TauCeti.NumberTheory.NumberField.Units.Regulator.Height
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card

import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.DedekindZeta
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField

/-!
# Effective $n$-Selmer Group Bounds and Two-Sided Dedekind Zeta Residue Envelopes

This module formalizes unconditional, closed-form upper and lower bounds for torsion unit orders,
$S$-class numbers, global $n$-Selmer group cardinalities, Brauer–Siegel products $h_K R_K$, and
Dedekind zeta residues $\kappa_K = \lim_{s \to 1^+} (s - 1)\zeta_K(s)$ of algebraic number fields:

1. **Euler totient and torsion-order bounds**: using $m \le 2\varphi(m)^2$ for all
   $m \in \mathbb{N}$, every number field $K$ of degree $d = [K : \mathbb{Q}]$ satisfies
   $2 \le w_K \le 2 d^2$.
2. **$S$-class numbers and Minkowski trivialization**: `PaperLib.NumberField.sClassNumber K S`
   counts the ideal class group $\mathrm{Cl}(\mathcal{O}_{K, S})$, divides $h_K$, decreases under
   enlargement of $S$, satisfies $h_S(K) \le |d_K| \cdot 4^d$, and equals $1$ whenever $S$ contains
   all prime ideals of absolute norm at most Minkowski's bound $M_K$.
3. **$S$-unit torsion, $n$-power indices, and global $n$-Selmer bounds**: for finite $S$ and
   $n \ge 1$, `#(\mathcal{O}_{K, S}^\times[n]) = \gcd(n, w_K)`,
   $[\mathcal{O}_{K, S}^\times : (\mathcal{O}_{K, S}^\times)^n] = n^{r + |S|} \gcd(n, w_K)$, and
   $|K(S, n)|$ is bounded explicitly in terms of $n$, $r$, $d$, $|S|$, $w_K$, $h_S(K)$, and
   $|d_K|$, with exact specialization at $n = 2$.
4. **Two-sided envelopes for $h_K R_K$ and $\kappa_K$**: combining `regulatorLowerBound`,
   Hadamard's height bound for regulators, $h_K \le |d_K| \cdot 4^d$, and $2 \le w_K \le 2 d^2$
   yields explicit lower and upper bounds for $h_K R_K$ and `NumberField.dedekindZeta_residue K`,
   together with residue-to-class-number inversion.
5. **Concrete evaluations and witnesses**: exact envelope evaluations on $\mathbb{Q}$, the
   golden-ratio polynomial `PaperLib.NumberField.goldenRatioPoly`, and private non-vacuity
   witnesses on $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{5})$.

## Main declarations

* `PaperLib.NumberField.Units.two_le_torsionOrder`,
  `PaperLib.NumberField.Units.torsionOrder_le_two_mul_finrank_sq`:
  $2 \le w_K \le 2 [K : \mathbb{Q}]^2$.
* `PaperLib.NumberField.sClassNumber`, `PaperLib.NumberField.sClassNumber_dvd_of_subset`,
  `PaperLib.NumberField.sClassNumber_dvd_classNumber`,
  `PaperLib.NumberField.sClassNumber_le_bound`,
  `PaperLib.NumberField.sClassNumber_eq_one_of_minkowski_subset`: $S$-class number divisibility,
  effective discriminant bound, and Minkowski prime-generation trivialization.
* `PaperLib.NumberField.natCard_rootsOfUnity_eq_gcd_torsionOrder`,
  `PaperLib.NumberField.card_ker_powMonoidHom_sUnit`,
  `PaperLib.NumberField.index_range_powMonoidHom_sUnit`: exact $n$-torsion cardinality and $n$-th
  power index of $\mathcal{O}_{K, S}^\times$.
* `PaperLib.NumberField.card_selmerGroup_le_gcd_mul_sClassNumber`,
  `PaperLib.NumberField.card_selmerGroup_le_min_two_mul_finrank_sq`,
  `PaperLib.NumberField.card_selmerGroup_le_pow_finrank_add_card_mul_sClassNumber`,
  `PaperLib.NumberField.card_selmerGroup_le_discr_bound`,
  `PaperLib.NumberField.card_selmerGroup_two_eq`,
  `PaperLib.NumberField.card_selmerGroup_two_le_sClassNumber`,
  `PaperLib.NumberField.card_selmerGroup_two_le_discr_bound`: effective upper bounds and $n = 2$
  exact formula for global $n$-Selmer groups.
* `PaperLib.NumberField.regulatorLowerBound_le_classNumber_mul_regulator`,
  `PaperLib.NumberField.classNumber_mul_regulator_le_discr_mul_prod_absLogHeight₁`,
  `PaperLib.NumberField.le_dedekindZeta_residue_of_regulatorLowerBound`,
  `PaperLib.NumberField.le_dedekindZeta_residue_of_finrank_sq`,
  `PaperLib.NumberField.dedekindZeta_residue_le_two_pi_pow_mul`,
  `PaperLib.NumberField.dedekindZeta_residue_le_eight_pi_pow_mul_prod_absLogHeight₁`,
  `PaperLib.NumberField.classNumber_eq_of_dedekindZeta_residue`,
  `PaperLib.NumberField.classNumber_le_of_dedekindZeta_residue`: two-sided envelopes for $h_K R_K$
  and $\kappa_K$, and class-number inversion.
* `PaperLib.NumberField.dedekindZeta_residue_rat_envelopes`,
  `PaperLib.NumberField.goldenRatioPoly`, `PaperLib.NumberField.irreducible_goldenRatioPoly`:
  concrete evaluation on $\mathbb{Q}$ and the minimal polynomial $X^2 - X - 1$ of the golden ratio.
-/

public section

open Height IsDedekindDomain Module NumberField NumberField.InfinitePlace NumberField.Units
  Polynomial TauCeti.NumberField.Units
open scoped NumberField

/-! ### Euler Totient Square Bounds and Number-Field Torsion Order -/

namespace PaperLib.NumberField.Units

section TorsionOrderBounds

variable (K : Type*) [Field K] [NumberField K]

/-- The order `w_K = torsionOrder K` of the root-of-unity subgroup of a number field is at least
`2`, since `-1` has multiplicative order `2`. -/
theorem two_le_torsionOrder : 2 ≤ torsionOrder K :=
  Nat.le_of_dvd (torsionOrder_pos K) (even_iff_two_dvd.mp (even_torsionOrder K))

/-- Explicit degree-only upper bound on the torsion order of a number field:
`torsionOrder K ≤ 2 * (Module.finrank ℚ K) ^ 2`. -/
theorem torsionOrder_le_two_mul_finrank_sq :
    torsionOrder K ≤ 2 * Module.finrank ℚ K ^ 2 :=
  (Nat.le_two_mul_totient_sq (torsionOrder K)).trans <|
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left totient_torsionOrder_le_finrank 2)

end TorsionOrderBounds

end PaperLib.NumberField.Units

/-! ### $S$-Class Numbers, Divisibility, and Minkowski Trivialization -/

namespace PaperLib.NumberField

/-- The *$S$-class number* $h_S(K) = |\mathrm{Cl}(\mathcal{O}_{K, S})|$ of a number field $K$ at
a set $S$ of height-one prime ideals of $\mathcal{O}_K$. -/
noncomputable def sClassNumber (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : ℕ :=
  Nat.card (ClassGroup (S.integer K))

/-- Defining equation for `PaperLib.NumberField.sClassNumber`. -/
theorem sClassNumber_def (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    sClassNumber K S = Nat.card (ClassGroup (S.integer K)) := by
  rfl

section SClassNumber

variable (K : Type*) [Field K] [NumberField K]

/-- Every $S$-class number $h_S(K)$ of a number field is strictly positive. -/
theorem sClassNumber_pos (S : Set (HeightOneSpectrum (𝓞 K))) : 0 < sClassNumber K S := by
  rw [sClassNumber_def]
  exact Nat.card_pos

/-- At the empty set of primes, the $S$-class number equals the ordinary class number $h_K$. -/
@[simp, grind =]
theorem sClassNumber_empty : sClassNumber K ∅ = classNumber K := by
  rw [sClassNumber_def, ← RingEquiv.natCard_classGroup_eq_classNumber (RingEquiv.refl (𝓞 K))]
  let e : ClassGroup ((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K) ≃* ClassGroup (𝓞 K) :=
    (integerClassGroupEquiv K ∅).trans <|
      (QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot
  exact Nat.card_congr e.toEquiv

variable {K} in
/-- Enlarging the set of primes `S ⊆ S'` quotients the $S$-class group further, so
`sClassNumber K S' ∣ sClassNumber K S`. -/
theorem sClassNumber_dvd_of_subset {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') :
    sClassNumber K S' ∣ sClassNumber K S := by
  rw [sClassNumber_def, sClassNumber_def,
    Nat.card_congr (integerClassGroupEquiv K S).toEquiv,
    Nat.card_congr (integerClassGroupEquiv K S').toEquiv,
    ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
  exact Subgroup.index_dvd_of_le (Subgroup.closure_mono (Set.image_mono h))

variable {K} in
/-- Monotonicity of $S$-class numbers under inclusion: if `S ⊆ S'`, then
`sClassNumber K S' ≤ sClassNumber K S`. -/
theorem sClassNumber_le_of_subset {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') :
    sClassNumber K S' ≤ sClassNumber K S :=
  Nat.le_of_dvd (sClassNumber_pos K S) (sClassNumber_dvd_of_subset h)

/-- Every $S$-class number divides the ordinary class number `classNumber K`. -/
theorem sClassNumber_dvd_classNumber (S : Set (HeightOneSpectrum (𝓞 K))) :
    sClassNumber K S ∣ classNumber K := by
  rw [← sClassNumber_empty K]
  exact sClassNumber_dvd_of_subset (Set.empty_subset S)

/-- Every $S$-class number is at most the ordinary class number `classNumber K`. -/
theorem sClassNumber_le_classNumber (S : Set (HeightOneSpectrum (𝓞 K))) :
    sClassNumber K S ≤ classNumber K :=
  Nat.le_of_dvd (classNumber_pos K) (sClassNumber_dvd_classNumber K S)

/-- Explicit discriminant-and-degree upper bound for the $S$-class number:
`sClassNumber K S ≤ (discr K).natAbs * 4 ^ Module.finrank ℚ K`. -/
theorem sClassNumber_le_bound (S : Set (HeightOneSpectrum (𝓞 K))) :
    sClassNumber K S ≤ (discr K).natAbs * 4 ^ Module.finrank ℚ K :=
  (sClassNumber_le_classNumber K S).trans <|
    classNumber_le_nat_of_abs_discr_le K (by rw [Int.abs_eq_natAbs])

/-- The $S$-class number equals `1` if and only if the ideal classes of primes in `S` generate
`ClassGroup (𝓞 K)`. -/
theorem sClassNumber_eq_one_iff (S : Set (HeightOneSpectrum (𝓞 K))) :
    sClassNumber K S = 1 ↔ Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) = ⊤ := by
  rw [sClassNumber_def, Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨hsub, _⟩ ↦ (subsingleton_integer_classGroup_iff K S).mp hsub,
    fun h ↦ ⟨(subsingleton_integer_classGroup_iff K S).mpr h, ⟨1⟩⟩⟩

variable {K} in
/-- **Minkowski trivialization of the $S$-class group**: if `S` contains all height-one prime
ideals of `𝓞 K` of absolute norm at most `B`, where `B` is at least Minkowski's bound, then
`sClassNumber K S = 1`. -/
theorem sClassNumber_eq_one_of_minkowski_subset {S : Set (HeightOneSpectrum (𝓞 K))} {B : ℝ}
    (hB : (4 / Real.pi) ^ nrComplexPlaces K *
      ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |(discr K : ℝ)|) ≤ B)
    (hS : {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ B} ⊆ S) :
    sClassNumber K S = 1 := by
  rw [sClassNumber_eq_one_iff]
  exact top_unique <|
    TauCeti.NumberField.closure_classGroupMk_image_absNorm_le_eq_top K hB ▸
      Subgroup.closure_mono (Set.image_mono hS)

end SClassNumber

/-! ### $S$-Unit Torsion, $n$-Power Indices, and Global $n$-Selmer Group Bounds -/

section SelmerBounds

variable (K : Type*) [Field K] [NumberField K]

private lemma units_rank_add_one_le_finrank :
    Units.rank K + 1 ≤ Module.finrank ℚ K := by
  have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h2 := card_add_two_mul_card_eq_rank K
  have h3 : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  have hrk : Units.rank K + 1 = Fintype.card (InfinitePlace K) := by
    change Fintype.card (InfinitePlace K) - 1 + 1 = Fintype.card (InfinitePlace K)
    omega
  omega

/-- For `n ≠ 0`, the group `rootsOfUnity n K` of `n`-th roots of unity in a number field `K` has
cardinality `Nat.gcd n (Units.torsionOrder K)`. -/
theorem natCard_rootsOfUnity_eq_gcd_torsionOrder (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n K) = Nat.gcd n (Units.torsionOrder K) := by
  have hdvd : Nat.card (rootsOfUnity n K) ∣ Nat.gcd n (Units.torsionOrder K) := by
    refine Nat.dvd_gcd (TauCeti.card_rootsOfUnity_dvd n) ?_
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := rootsOfUnity n K)
    have hpos : 0 < Nat.card (rootsOfUnity n K) := Nat.card_pos
    have : NeZero (Nat.card (rootsOfUnity n K)) := ⟨hpos.ne'⟩
    rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
      ← IsPrimitiveRoot.coe_units_iff] at hζ
    exact dvd_torsionOrder_of_isPrimitiveRoot hζ
  have hg_dvd : Nat.gcd n (Units.torsionOrder K) ∣ Nat.card (rootsOfUnity n K) := by
    obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_torsionOrder (K := K)
    set g := Nat.gcd n (Units.torsionOrder K)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
    have : NeZero g := ⟨hg_pos.ne'⟩
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right n (Units.torsionOrder K)
    have hμg : IsPrimitiveRoot (μ ^ k) g :=
      hμ.pow (torsionOrder_pos K) (by rw [mul_comm]; exact hk)
    rw [← hμg.card_rootsOfUnity]
    exact Subgroup.card_dvd_of_le
      (rootsOfUnity_le_of_dvd (Nat.gcd_dvd_left n (Units.torsionOrder K)))
  exact Nat.dvd_antisymm hdvd hg_dvd

/-- For any set `S` of finite places of `K` and `n ≠ 0`, the `n`-torsion subgroup of the $S$-unit
group `S.unit K` has cardinality `Nat.gcd n (Units.torsionOrder K)`. -/
theorem card_ker_powMonoidHom_sUnit (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ) [NeZero n] :
    Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker =
      Nat.gcd n (Units.torsionOrder K) := by
  rw [Set.natCard_ker_powMonoidHom_unit S K n, natCard_rootsOfUnity_eq_gcd_torsionOrder K n]

/-- For a finite set `S` of finite places of `K` and `n ≠ 0`, the index of `n`-th powers in the
$S$-unit group `S.unit K` equals `n ^ (Units.rank K + Nat.card S) * gcd n (Units.torsionOrder K)`.
-/
theorem index_range_powMonoidHom_sUnit (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S]
    (n : ℕ) [NeZero n] :
    (powMonoidHom n : S.unit K →* S.unit K).range.index =
      n ^ (Units.rank K + Nat.card S) * Nat.gcd n (Units.torsionOrder K) := by
  rw [Subgroup.index_range_powMonoidHom_of_fg (S.unit K) n,
    TauCeti.finrank_sUnits_numberField K S, card_ker_powMonoidHom_sUnit K S n]

/-- Every global $n$-Selmer group `selmerGroup K S n` (`n ≠ 0`, `S` finite) of a number field is
finite. -/
scoped instance finite_selmerGroup (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] (n : ℕ)
    [NeZero n] :
    Finite (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) :=
  finite_selmerGroup_of_numberField K S n (Set.toFinite S)

private lemma card_ker_powMonoidHom_classGroup_le (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    Nat.card (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker ≤
      sClassNumber K S := by
  rw [sClassNumber_def]
  exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)

/-- Refined upper bound on the cardinality of the global $n$-Selmer group in terms of unit rank,
`|S|`, `gcd(n, w_K)`, and the $S$-class number:
`#K(S, n) ≤ n ^ (Units.rank K + Nat.card S) * Nat.gcd n (Units.torsionOrder K) * sClassNumber K S`.
-/
theorem card_selmerGroup_le_gcd_mul_sClassNumber (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S]
    (n : ℕ) [NeZero n] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) ≤
      n ^ (Units.rank K + Nat.card S) * Nat.gcd n (Units.torsionOrder K) *
        sClassNumber K S := by
  rw [selmerGroup.card_eq K S n, index_range_powMonoidHom_sUnit K S n]
  exact Nat.mul_le_mul_left _ (card_ker_powMonoidHom_classGroup_le K S n)

/-- Upper bound on the global $n$-Selmer group replacing `gcd(n, w_K)` by `min n (2 * d ^ 2)` and
`sClassNumber K S` by `classNumber K`. -/
theorem card_selmerGroup_le_min_two_mul_finrank_sq (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S]
    (n : ℕ) [NeZero n] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) ≤
      n ^ (Units.rank K + Nat.card S) * min n (2 * Module.finrank ℚ K ^ 2) *
        classNumber K := by
  refine (card_selmerGroup_le_gcd_mul_sClassNumber K S n).trans ?_
  refine Nat.mul_le_mul ?_ (sClassNumber_le_classNumber K S)
  refine Nat.mul_le_mul_left _ (le_min ?_ ?_)
  · exact Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n _)
  · exact (Nat.le_of_dvd (torsionOrder_pos K) (Nat.gcd_dvd_right n _)).trans
      (Units.torsionOrder_le_two_mul_finrank_sq K)

/-- Degree-and-$S$-class-number upper bound on the global $n$-Selmer group:
`#K(S, n) ≤ n ^ (Module.finrank ℚ K + Nat.card S) * sClassNumber K S`. -/
theorem card_selmerGroup_le_pow_finrank_add_card_mul_sClassNumber
    (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] (n : ℕ) [NeZero n] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) ≤
      n ^ (Module.finrank ℚ K + Nat.card S) * sClassNumber K S := by
  refine (card_selmerGroup_le_gcd_mul_sClassNumber K S n).trans ?_
  refine Nat.mul_le_mul_right _ ?_
  have hg : Nat.gcd n (Units.torsionOrder K) ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n _)
  have hrk := units_rank_add_one_le_finrank K
  calc n ^ (Units.rank K + Nat.card S) * Nat.gcd n (Units.torsionOrder K)
      ≤ n ^ (Units.rank K + Nat.card S) * n := Nat.mul_le_mul_left _ hg
    _ = n ^ (Units.rank K + 1 + Nat.card S) := by
        rw [← pow_succ]
        congr 1
        omega
    _ ≤ n ^ (Module.finrank ℚ K + Nat.card S) :=
        Nat.pow_le_pow_right (NeZero.pos n) (by omega)

/-- Closed-form degree-and-discriminant upper bound on the global $n$-Selmer group:
`#K(S, n) ≤ (discr K).natAbs * 4 ^ Module.finrank ℚ K * n ^ (Module.finrank ℚ K + Nat.card S)`. -/
theorem card_selmerGroup_le_discr_bound (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S]
    (n : ℕ) [NeZero n] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) ≤
      (discr K).natAbs * 4 ^ Module.finrank ℚ K *
        n ^ (Module.finrank ℚ K + Nat.card S) := by
  refine (card_selmerGroup_le_pow_finrank_add_card_mul_sClassNumber K S n).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (sClassNumber_le_bound K S)

/-- **Exact cardinality of the global $2$-Selmer group**: for finite `S`,
`#K(S, 2) = 2 ^ (Units.rank K + 1 + Nat.card S) * #Cl(𝓞_{K, S})[2]`. -/
theorem card_selmerGroup_two_eq (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) =
      2 ^ (Units.rank K + 1 + Nat.card S) *
        Nat.card (powMonoidHom 2 : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  have hgcd : Nat.gcd 2 (Units.torsionOrder K) = 2 :=
    Nat.gcd_eq_left (even_iff_two_dvd.mp (even_torsionOrder K))
  rw [selmerGroup.card_eq K S 2, index_range_powMonoidHom_sUnit K S 2, hgcd, ← pow_succ]
  congr 2
  omega

/-- Upper bound on the global $2$-Selmer group in terms of degree, `|S|`, and $S$-class number:
`#K(S, 2) ≤ 2 ^ (Module.finrank ℚ K + Nat.card S) * sClassNumber K S`. -/
theorem card_selmerGroup_two_le_sClassNumber (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) ≤
      2 ^ (Module.finrank ℚ K + Nat.card S) * sClassNumber K S :=
  card_selmerGroup_le_pow_finrank_add_card_mul_sClassNumber K S 2

/-- Closed-form discriminant upper bound on the global $2$-Selmer group:
`#K(S, 2) ≤ (discr K).natAbs * 2 ^ (3 * Module.finrank ℚ K + Nat.card S)`. -/
theorem card_selmerGroup_two_le_discr_bound (S : Set (HeightOneSpectrum (𝓞 K))) [Finite S] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) ≤
      (discr K).natAbs * 2 ^ (3 * Module.finrank ℚ K + Nat.card S) := by
  refine (card_selmerGroup_le_discr_bound K S 2).trans_eq ?_
  have h4 : (4 : ℕ) ^ Module.finrank ℚ K = 2 ^ (2 * Module.finrank ℚ K) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  rw [mul_assoc, h4, ← pow_add]
  congr 2
  omega

end SelmerBounds

/-! ### Two-Sided Envelopes for $h_K R_K$ and the Dedekind Zeta Residue -/

section DedekindZetaResidueBounds

variable (K : Type*) [Field K] [NumberField K]

private lemma sqrt_abs_discr_pos : 0 < Real.sqrt |(discr K : ℝ)| :=
  Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma two_pow_nrRealPlaces_mul_two_pi_pow_pos :
    0 < (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K := by
  positivity

private lemma two_pow_nrRealPlaces_mul_two_pi_pow_le :
    (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K ≤
      (2 * Real.pi) ^ finrank ℚ K := by
  have hdeg := card_add_two_mul_card_eq_rank K
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpi2 : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K
      ≤ (2 * Real.pi) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K := by gcongr
    _ = (2 * Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) := (pow_add _ _ _).symm
    _ ≤ (2 * Real.pi) ^ finrank ℚ K := pow_le_pow_right₀ hpi1 (by omega)

/-- Explicit positive lower bound on the Brauer–Siegel product `h_K * R_K`:
`regulatorLowerBound (finrank ℚ K) (Units.rank K) ≤ (classNumber K : ℝ) * Units.regulator K`. -/
theorem regulatorLowerBound_le_classNumber_mul_regulator :
    regulatorLowerBound (finrank ℚ K) (Units.rank K) ≤
      (classNumber K : ℝ) * Units.regulator K := by
  have h1 : (1 : ℝ) ≤ (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have hreg := regulatorLowerBound_le_regulator K
  calc regulatorLowerBound (finrank ℚ K) (Units.rank K)
      = 1 * regulatorLowerBound (finrank ℚ K) (Units.rank K) := (one_mul _).symm
    _ ≤ (classNumber K : ℝ) * Units.regulator K :=
        mul_le_mul h1 hreg (regulatorLowerBound_pos _ _).le (Nat.cast_nonneg _)

variable {K} in
/-- Explicit Hadamard–Minkowski upper bound on the Brauer–Siegel product `h_K * R_K` in terms of
any fundamental system `ε` of units of `𝓞 K`. -/
theorem classNumber_mul_regulator_le_discr_mul_prod_absLogHeight₁
    {ε : Fin (Units.rank K) → (𝓞 K)ˣ}
    (hε : Subgroup.closure (Set.range ε) ⊔ Units.torsion K = ⊤) :
    (classNumber K : ℝ) * Units.regulator K ≤
      |(discr K : ℝ)| * 4 ^ finrank ℚ K *
        ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K)) :=
  mul_le_mul (classNumber_le_bound K) (regulator_le_prod_absLogHeight₁ hε)
    (Units.regulator_pos K).le (by positivity)

/-- Explicit lower bound for `dedekindZeta_residue K` retaining the exact torsion order `w_K`. -/
theorem le_dedekindZeta_residue_of_regulatorLowerBound :
    (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        regulatorLowerBound (finrank ℚ K) (Units.rank K) /
        ((Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|) ≤
      dedekindZeta_residue K := by
  rw [dedekindZeta_residue_def]
  have hc := two_pow_nrRealPlaces_mul_two_pi_pow_pos K
  have hd : 0 < (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| :=
    mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) (sqrt_abs_discr_pos K)
  refine div_le_div_of_nonneg_right ?_ hd.le
  calc (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          regulatorLowerBound (finrank ℚ K) (Units.rank K)
      ≤ (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          ((classNumber K : ℝ) * Units.regulator K) :=
        mul_le_mul_of_nonneg_left (regulatorLowerBound_le_classNumber_mul_regulator K) hc.le
    _ = (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          Units.regulator K * (classNumber K : ℝ) := by ring

/-- Explicit lower bound for `dedekindZeta_residue K` depending only on signature, degree, unit
rank, and discriminant, obtained via `torsionOrder K ≤ 2 * (finrank ℚ K) ^ 2`. -/
theorem le_dedekindZeta_residue_of_finrank_sq :
    (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        regulatorLowerBound (finrank ℚ K) (Units.rank K) /
        (2 * (finrank ℚ K : ℝ) ^ 2 * Real.sqrt |(discr K : ℝ)|) ≤
      dedekindZeta_residue K := by
  refine le_trans ?_ (le_dedekindZeta_residue_of_regulatorLowerBound K)
  have hnum : 0 ≤ (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
      regulatorLowerBound (finrank ℚ K) (Units.rank K) :=
    mul_nonneg (two_pow_nrRealPlaces_mul_two_pi_pow_pos K).le (regulatorLowerBound_pos _ _).le
  have hden_pos : 0 < (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| :=
    mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) (sqrt_abs_discr_pos K)
  have hw : (Units.torsionOrder K : ℝ) ≤ 2 * (finrank ℚ K : ℝ) ^ 2 := by
    exact_mod_cast Units.torsionOrder_le_two_mul_finrank_sq K
  exact div_le_div_of_nonneg_left hnum hden_pos
    (mul_le_mul_of_nonneg_right hw (sqrt_abs_discr_pos K).le)

/-- Signature-free upper bound on `dedekindZeta_residue K` in terms of `h_K * R_K`, `[K : ℚ]`,
and `|d_K|`:
`dedekindZeta_residue K ≤ (2 * π) ^ [K : ℚ] * h_K * R_K / (2 * √|d_K|)`. -/
theorem dedekindZeta_residue_le_two_pi_pow_mul :
    dedekindZeta_residue K ≤
      (2 * Real.pi) ^ finrank ℚ K * (classNumber K : ℝ) * Units.regulator K /
        (2 * Real.sqrt |(discr K : ℝ)|) := by
  rw [dedekindZeta_residue_def]
  have hhr : 0 ≤ Units.regulator K * (classNumber K : ℝ) :=
    mul_nonneg (Units.regulator_pos K).le (Nat.cast_nonneg _)
  have hnum : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) ≤
      (2 * Real.pi) ^ finrank ℚ K * (classNumber K : ℝ) * Units.regulator K := by
    calc (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
            Units.regulator K * (classNumber K : ℝ)
        = ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) *
            (Units.regulator K * (classNumber K : ℝ)) := by ring
      _ ≤ (2 * Real.pi) ^ finrank ℚ K * (Units.regulator K * (classNumber K : ℝ)) :=
          mul_le_mul_of_nonneg_right (two_pow_nrRealPlaces_mul_two_pi_pow_le K) hhr
      _ = (2 * Real.pi) ^ finrank ℚ K * (classNumber K : ℝ) * Units.regulator K := by ring
  have hw : (2 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by exact_mod_cast Units.two_le_torsionOrder K
  have hsq := sqrt_abs_discr_pos K
  refine le_trans (div_le_div_of_nonneg_right hnum
    (mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) hsq).le) ?_
  refine div_le_div_of_nonneg_left ?_ (mul_pos two_pos hsq)
    (mul_le_mul_of_nonneg_right hw hsq.le)
  have hpi : 0 ≤ (2 * Real.pi) ^ finrank ℚ K := by positivity
  nlinarith

variable {K} in
/-- Explicit closed-form upper bound on `dedekindZeta_residue K` in terms of `[K : ℚ]`, `|d_K|`,
and the absolute logarithmic heights of any fundamental system `ε` of units of `𝓞 K`. -/
theorem dedekindZeta_residue_le_eight_pi_pow_mul_prod_absLogHeight₁
    {ε : Fin (Units.rank K) → (𝓞 K)ˣ}
    (hε : Subgroup.closure (Set.range ε) ⊔ Units.torsion K = ⊤) :
    dedekindZeta_residue K ≤
      (8 * Real.pi) ^ finrank ℚ K * Real.sqrt |(discr K : ℝ)| / 2 *
        ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K)) := by
  have hsq := sqrt_abs_discr_pos K
  have hsq_eq : |(discr K : ℝ)| = Real.sqrt |(discr K : ℝ)| * Real.sqrt |(discr K : ℝ)| :=
    (Real.mul_self_sqrt (abs_nonneg _)).symm
  have h8 : (2 * Real.pi) ^ finrank ℚ K * (4 : ℝ) ^ finrank ℚ K = (8 * Real.pi) ^ finrank ℚ K := by
    rw [← mul_pow]
    congr 1
    ring
  calc dedekindZeta_residue K
      ≤ (2 * Real.pi) ^ finrank ℚ K * ((classNumber K : ℝ) * Units.regulator K) /
          (2 * Real.sqrt |(discr K : ℝ)|) := by
        simpa only [mul_assoc] using dedekindZeta_residue_le_two_pi_pow_mul K
    _ ≤ (2 * Real.pi) ^ finrank ℚ K *
          (|(discr K : ℝ)| * 4 ^ finrank ℚ K *
            ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K))) /
          (2 * Real.sqrt |(discr K : ℝ)|) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (classNumber_mul_regulator_le_discr_mul_prod_absLogHeight₁ hε) ?_)
          (mul_pos two_pos hsq).le
        have : 0 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        exact pow_nonneg this _
    _ = (8 * Real.pi) ^ finrank ℚ K * Real.sqrt |(discr K : ℝ)| / 2 *
          ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K)) := by
        set s := Real.sqrt |(discr K : ℝ)|
        have hs_ne : s ≠ 0 := hsq.ne'
        have hd_eq : |(discr K : ℝ)| = s * s := hsq_eq
        rw [hd_eq]
        calc (2 * Real.pi) ^ finrank ℚ K *
                (s * s * 4 ^ finrank ℚ K *
                  ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K))) /
                (2 * s)
            = (((2 * Real.pi) ^ finrank ℚ K * 4 ^ finrank ℚ K * s) * s) / (2 * s) *
                ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K)) := by
              ring
          _ = (8 * Real.pi) ^ finrank ℚ K * s / 2 *
                ((2 * finrank ℚ K : ℝ) ^ Units.rank K * ∏ i, absLogHeight₁ (ε i : K)) := by
              rw [h8, mul_div_mul_right _ 2 hs_ne]

/-- **Exact residue-to-class-number inversion**: solving Dirichlet's analytic class number formula
for `classNumber K` expresses `h_K` in terms of `dedekindZeta_residue K`, `w_K`, `√|d_K|`,
signature, and `Units.regulator K`. -/
theorem classNumber_eq_of_dedekindZeta_residue :
    (classNumber K : ℝ) =
      (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K /
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * Units.regulator K) := by
  rw [dedekindZeta_residue_def]
  have hw : (Units.torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hsq : Real.sqrt |(discr K : ℝ)| ≠ 0 := (sqrt_abs_discr_pos K).ne'
  have hc : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K ≠ 0 :=
    (two_pow_nrRealPlaces_mul_two_pi_pow_pos K).ne'
  have hreg : Units.regulator K ≠ 0 := (Units.regulator_pos K).ne'
  field_simp [hw, hsq, hc, hreg]

/-- **Effective residue-to-class-number upper bound**: any upper bound on `dedekindZeta_residue K`
bounds `classNumber K` explicitly via `w_K ≤ 2 d^2` and `R_K ≥ regulatorLowerBound d r`. -/
theorem classNumber_le_of_dedekindZeta_residue :
    (classNumber K : ℝ) ≤
      2 * (finrank ℚ K : ℝ) ^ 2 * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K /
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          regulatorLowerBound (finrank ℚ K) (Units.rank K)) := by
  rw [classNumber_eq_of_dedekindZeta_residue K]
  have hsq := sqrt_abs_discr_pos K
  have hres := dedekindZeta_residue_pos K
  have hc := two_pow_nrRealPlaces_mul_two_pi_pow_pos K
  have hrmin := regulatorLowerBound_pos (finrank ℚ K) (Units.rank K)
  have hw : (Units.torsionOrder K : ℝ) ≤ 2 * (finrank ℚ K : ℝ) ^ 2 := by
    exact_mod_cast Units.torsionOrder_le_two_mul_finrank_sq K
  have hnum : (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K ≤
      2 * (finrank ℚ K : ℝ) ^ 2 * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hsq.le) hres.le
  have hden : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        regulatorLowerBound (finrank ℚ K) (Units.rank K) ≤
      (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * Units.regulator K :=
    mul_le_mul_of_nonneg_left (regulatorLowerBound_le_regulator K) hc.le
  refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hc (Units.regulator_pos K)).le) ?_
  refine div_le_div_of_nonneg_left ?_ (mul_pos hc hrmin) hden
  have hd_nonneg : 0 ≤ 2 * (finrank ℚ K : ℝ) ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg hd_nonneg hsq.le) hres.le

end DedekindZetaResidueBounds

/-! ### Concrete Witnesses and Sharpness Evaluations -/

section Witnesses

private lemma card_ker_powMonoidHom_empty_eq_one_of_classNumber_eq_one
    {K : Type*} [Field K] [NumberField K] (hcl : classNumber K = 1) (n : ℕ) :
    Nat.card (powMonoidHom n :
      ClassGroup ((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K) →* _).ker = 1 := by
  have hscl : sClassNumber K ∅ = 1 := by rw [sClassNumber_empty, hcl]
  exact Nat.le_antisymm
    ((card_ker_powMonoidHom_classGroup_le K ∅ n).trans_eq hscl) Nat.card_pos

/-- Concrete witness over `ℚ` (`[Nontrivial ℚ]`): both lower bounds
`le_dedekindZeta_residue_of_regulatorLowerBound ℚ` and `le_dedekindZeta_residue_of_finrank_sq ℚ`
evaluate to `1` (attaining `κ_ℚ = 1` with exact equality), the upper envelope evaluates to `π`,
and `#ℚ(∅, 2) = 2`. -/
theorem dedekindZeta_residue_rat_envelopes :
    Nontrivial ℚ ∧
      (2 : ℝ) ^ nrRealPlaces ℚ * (2 * Real.pi) ^ nrComplexPlaces ℚ *
          regulatorLowerBound (finrank ℚ ℚ) (Units.rank ℚ) /
          ((Units.torsionOrder ℚ : ℝ) * Real.sqrt |(discr ℚ : ℝ)|) = 1 ∧
      (2 : ℝ) ^ nrRealPlaces ℚ * (2 * Real.pi) ^ nrComplexPlaces ℚ *
          regulatorLowerBound (finrank ℚ ℚ) (Units.rank ℚ) /
          (2 * (finrank ℚ ℚ : ℝ) ^ 2 * Real.sqrt |(discr ℚ : ℝ)|) = 1 ∧
      (2 * Real.pi) ^ finrank ℚ ℚ * (classNumber ℚ : ℝ) * Units.regulator ℚ /
          (2 * Real.sqrt |(discr ℚ : ℝ)|) = Real.pi ∧
      Nat.card (selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := ∅) (n := 2)) = 2 := by
  have hfin : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hr1 : nrRealPlaces ℚ = 1 := nrRealPlaces_eq_one_of_finrank_eq_one hfin
  have hr2 : nrComplexPlaces ℚ = 0 := nrComplexPlaces_eq_zero_of_finrank_eq_one hfin
  have hrk : Units.rank ℚ = 0 := by
    change Fintype.card (InfinitePlace ℚ) - 1 = 0
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces ℚ, hr1, hr2]
  have hw : Units.torsionOrder ℚ = 2 :=
    torsionOrder_eq_two_of_odd_finrank (by rw [hfin]; exact odd_one)
  have hker2 := card_ker_powMonoidHom_empty_eq_one_of_classNumber_eq_one Rat.classNumber_eq 2
  have hcard_empty : Nat.card (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) = 0 := Nat.card_of_isEmpty
  have hsqrt1 : Real.sqrt |(1 : ℝ)| = 1 := by
    rw [abs_of_pos one_pos, Real.sqrt_one]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [hr1, hr2, hfin, hrk, regulatorLowerBound_rank_zero, hw, Rat.numberField_discr]
    push_cast
    rw [hsqrt1]
    norm_num
  · rw [hr1, hr2, hfin, hrk, regulatorLowerBound_rank_zero, Rat.numberField_discr]
    push_cast
    rw [hsqrt1]
    norm_num
  · rw [hfin, Rat.classNumber_eq, regulator_rat_eq_one, Rat.numberField_discr]
    push_cast
    rw [hsqrt1]
    ring
  · rw [card_selmerGroup_two_eq ℚ ∅, hrk, hcard_empty, hker2]
    norm_num

/-- Concrete witness on the Gaussian rationals `ℚ(i) = CyclotomicField 4 ℚ` (`d = 2`, `w_K = 4`,
`d_K = -4`, `h_K = 1`, `R_K = 1`): `torsionOrder = 4` exceeds `2`, `sClassNumber = 1`,
`#K(∅, 4) = 4`, `#K(∅, 2) = 2`, and `dedekindZeta_residue = π / 4`. -/
private theorem cyclotomicField_four_torsion_and_selmer_witness :
    Nontrivial (CyclotomicField 4 ℚ) ∧
      Units.torsionOrder (CyclotomicField 4 ℚ) = 4 ∧
      sClassNumber (CyclotomicField 4 ℚ) ∅ = 1 ∧
      Nat.card (selmerGroup (R := 𝓞 (CyclotomicField 4 ℚ))
        (K := CyclotomicField 4 ℚ) (S := ∅) (n := 4)) = 4 ∧
      Nat.card (selmerGroup (R := 𝓞 (CyclotomicField 4 ℚ))
        (K := CyclotomicField 4 ℚ) (S := ∅) (n := 2)) = 2 ∧
      dedekindZeta_residue (CyclotomicField 4 ℚ) = Real.pi / 4 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  set ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hmin := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hcoe : (hζ.toInteger : CyclotomicField 4 ℚ) = ζ := IsPrimitiveRoot.coe_toInteger hζ
  have hgen : Algebra.adjoin ℚ {(hζ.toInteger : CyclotomicField 4 ℚ)} = ⊤ := by
    rw [hcoe]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrk := TauCeti.NumberField.GaussianRationals.units_rank_eq_zero hmin hgen
  have hw := TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four hmin hgen
  have hcl := TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin hgen
  have hreg : Units.regulator (CyclotomicField 4 ℚ) = 1 :=
    regulator_eq_one_of_rank_eq_zero (CyclotomicField 4 ℚ) hrk
  have hscl : sClassNumber (CyclotomicField 4 ℚ) ∅ = 1 := by rw [sClassNumber_empty, hcl]
  have hcard_empty :
      Nat.card (∅ : Set (HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)))) = 0 :=
    Nat.card_of_isEmpty
  refine ⟨inferInstance, hw, hscl, ?_, ?_, ?_⟩
  · rw [selmerGroup.card_eq (CyclotomicField 4 ℚ) ∅ 4,
      index_range_powMonoidHom_sUnit (CyclotomicField 4 ℚ) ∅ 4, hrk, hw, hcard_empty,
      card_ker_powMonoidHom_empty_eq_one_of_classNumber_eq_one hcl 4]
    norm_num
  · rw [card_selmerGroup_two_eq (CyclotomicField 4 ℚ) ∅, hrk, hcard_empty,
      card_ker_powMonoidHom_empty_eq_one_of_classNumber_eq_one hcl 2]
    norm_num
  · rw [dedekindZeta_residue_def,
      TauCeti.NumberField.GaussianRationals.nrRealPlaces_eq_zero hmin,
      TauCeti.NumberField.GaussianRationals.nrComplexPlaces_eq_one hmin hgen,
      hreg, hcl, hw, WorkedExamples.discr_cyclotomicField_four]
    push_cast
    have hsqrt : Real.sqrt |(-4 : ℝ)| = 2 := by
      rw [show |(-4 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring

/-- The minimal polynomial `X^2 - X - 1 ∈ ℚ[X]` of the golden ratio `(1 + √5) / 2`, whose root
extension `AdjoinRoot goldenRatioPoly` realizes the real quadratic field `ℚ(√5)`. -/
noncomputable def goldenRatioPoly : ℚ[X] :=
  X ^ 2 - X - 1

/-- Defining equation for `PaperLib.NumberField.goldenRatioPoly`. -/
theorem goldenRatioPoly_def : goldenRatioPoly = (X ^ 2 - X - 1 : ℚ[X]) := by
  rfl

/-- The golden-ratio polynomial `X^2 - X - 1` is irreducible over `ℚ`. -/
theorem irreducible_goldenRatioPoly : Irreducible goldenRatioPoly := by
  rw [goldenRatioPoly_def]
  have hmon : (X ^ 2 - X - 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro q hq
  rw [mem_roots hmon.ne_zero, IsRoot.def, eval_sub, eval_sub, eval_pow, eval_X, eval_one] at hq
  have h5 : ((2 * q - 1 : ℚ) : ℝ) ^ 2 = (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    exact_mod_cast (by linear_combination 4 * hq : (2 * q - 1) ^ 2 = (5 : ℚ))
  have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt Nat.prime_five
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h5 with heq | heq
  · exact hirr ⟨2 * q - 1, heq⟩
  · refine hirr ⟨-(2 * q - 1), ?_⟩
    rw [Rat.cast_neg, heq, neg_neg]

/-- `goldenRatioPoly = X^2 - X - 1` is irreducible over `ℚ`, equipping `AdjoinRoot goldenRatioPoly`
with its canonical `Field` and `NumberField` instances when `PaperLib.NumberField` is opened. -/
scoped instance instFactIrreducibleGoldenRatioPoly : Fact (Irreducible goldenRatioPoly) :=
  ⟨irreducible_goldenRatioPoly⟩

/-- Concrete unit-rank-one witness on `ℚ(√5) = AdjoinRoot goldenRatioPoly` (`d = 2`, `r = 1`,
`d_K = 5`, `w_K = 2`, `h_K = 1`, `R_K = log((1 + √5)/2)`): `#K(∅, 2) = 4` and
`dedekindZeta_residue = 2 * log goldenRatio / √5`, bounded between `regulatorLowerBound 2 1` and
Hadamard's fundamental-unit bound. -/
private theorem adjoinRoot_goldenRatioPoly_zeta_residue_witness :
    Nontrivial (AdjoinRoot goldenRatioPoly) ∧
      Units.rank (AdjoinRoot goldenRatioPoly) = 1 ∧
      Units.regulator (AdjoinRoot goldenRatioPoly) = Real.log Real.goldenRatio ∧
      Nat.card (selmerGroup (R := 𝓞 (AdjoinRoot goldenRatioPoly))
        (K := AdjoinRoot goldenRatioPoly) (S := ∅) (n := 2)) = 4 ∧
      dedekindZeta_residue (AdjoinRoot goldenRatioPoly) =
        2 * Real.log Real.goldenRatio / Real.sqrt 5 ∧
      regulatorLowerBound 2 1 ≤ Real.log Real.goldenRatio := by
  have hf_monic : goldenRatioPoly.Monic := by rw [goldenRatioPoly_def]; monicity!
  set r : AdjoinRoot goldenRatioPoly := AdjoinRoot.root goldenRatioPoly
  have haeval : aeval r goldenRatioPoly = 0 :=
    AdjoinRoot.aeval_eq goldenRatioPoly ▸ AdjoinRoot.mk_self
  have hroot_sq : r ^ 2 - r - 1 = 0 := by
    have h : aeval (A := AdjoinRoot goldenRatioPoly) r (X ^ 2 - X - 1 : ℚ[X]) = 0 :=
      congrArg (aeval r) goldenRatioPoly_def.symm |>.trans haeval
    rwa [map_sub, map_sub, map_pow, aeval_X, map_one] at h
  have hθ_int : IsIntegral ℤ (AdjoinRoot.root goldenRatioPoly) :=
    ⟨X ^ 2 - X - 1, by monicity!, by
      rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      exact hroot_sq⟩
  let θ : 𝓞 (AdjoinRoot goldenRatioPoly) := ⟨AdjoinRoot.root goldenRatioPoly, hθ_int⟩
  have hgen : Algebra.adjoin ℚ {(θ : AdjoinRoot goldenRatioPoly)} = ⊤ :=
    (AdjoinRoot.powerBasis hf_monic.ne_zero).adjoin_gen_eq_top
  have hminQ : minpoly ℚ (AdjoinRoot.root goldenRatioPoly) = goldenRatioPoly :=
    (minpoly.eq_of_irreducible_of_monic irreducible_goldenRatioPoly haeval hf_monic).symm
  have hmin : minpoly ℤ θ = X ^ 2 - X - 1 := by
    apply map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    have hmap := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ_int).symm
    have hθ_eq : minpoly ℤ (AdjoinRoot.root goldenRatioPoly) = minpoly ℤ θ :=
      minpoly.algHom_eq
        (IsScalarTower.toAlgHom ℤ (𝓞 (AdjoinRoot goldenRatioPoly)) (AdjoinRoot goldenRatioPoly))
        RingOfIntegers.coe_injective θ
    rw [← hθ_eq, hmap, hminQ, goldenRatioPoly_def]
    simp
  have hfin := TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen
  have hrk := TauCeti.NumberField.Sqrt5.units_rank_eq_one hmin hgen
  have hreg := TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio hmin hgen
  have hcl := TauCeti.NumberField.Sqrt5.classNumber_eq_one hmin hgen
  have hcard_empty :
      Nat.card (∅ : Set (HeightOneSpectrum (𝓞 (AdjoinRoot goldenRatioPoly)))) = 0 :=
    Nat.card_of_isEmpty
  have hsel : Nat.card (selmerGroup (R := 𝓞 (AdjoinRoot goldenRatioPoly))
      (K := AdjoinRoot goldenRatioPoly) (S := ∅) (n := 2)) = 4 := by
    rw [card_selmerGroup_two_eq (AdjoinRoot goldenRatioPoly) ∅, hrk, hcard_empty,
      card_ker_powMonoidHom_empty_eq_one_of_classNumber_eq_one hcl 2]
    norm_num
  have hrlb : regulatorLowerBound 2 1 ≤ Real.log Real.goldenRatio := by
    simpa [hfin, hrk, hreg] using regulatorLowerBound_le_regulator (AdjoinRoot goldenRatioPoly)
  exact ⟨inferInstance, hrk, hreg, hsel,
    TauCeti.NumberField.Sqrt5.dedekindZeta_residue_eq hmin hgen, hrlb⟩

end Witnesses

end PaperLib.NumberField
