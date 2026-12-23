module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity

import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Relative Asymptotic Density on Rational Primes and Power-Residue Prime Sets

For a subset $S \subseteq \mathbb{N}$, its *relative asymptotic prime density*
`PaperLib.Nat.HasRelativePrimeDensity S δ` is the limit as $n \to \infty$ of the ratio
$|S \cap \mathbb{P} \cap \{1, \dots, n\}| / |\mathbb{P} \cap \{1, \dots, n\}|$, where $\mathbb{P}$
denotes the set of rational primes. For an exponent $q \in \mathbb{N}$ and a subset
$A \subseteq \mathbb{Z}$, the *$q$-th power-residue prime set*
`PaperLib.Nat.powerResiduePrimeSet q A` collects all primes $p$ modulo which some $a \in A$ is a
$q$-th power residue, and `PaperLib.Nat.ContainsPowerResidueAlmostEveryPrime q A` expresses that
this prime set has relative asymptotic prime density $1$.

This module develops (under standard Lean axioms):
1. Foundational counting bounds and divergence $|\mathbb{P} \cap \{1, \dots, n\}| \to +\infty$
   (`PaperLib.Nat.one_le_card_filter_prime_Icc`,
   `PaperLib.Nat.tendsto_card_filter_prime_Icc_atTop`).
2. Uniqueness, unit-interval bounds `[0, 1]`, extremal values at `∅`, `{p | p.Prime}`, and
   `Set.univ`, monotonicity, complement duality `1 - δ`, and invariance under finite symmetric
   differences on primes (`PaperLib.Nat.HasRelativePrimeDensity.unique`,
   `PaperLib.Nat.HasRelativePrimeDensity.mono`,
   `PaperLib.Nat.HasRelativePrimeDensity.compl_primes`,
   `PaperLib.Nat.HasRelativePrimeDensity.compl`,
   `PaperLib.Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime`).
3. Equivalence between relative asymptotic prime density on $\mathbb{N}$ and ratio-normalized
   natural density `NumberField.Set.HasNaturalDensity` on the height-one prime spectrum
   $\mathrm{Spec}_{\neq 0}(\mathcal{O}_{\mathbb{Q}})$
   (`PaperLib.Nat.hasRelativePrimeDensity_iff_hasNaturalDensity_rat`,
   `PaperLib.Nat.containsPowerResidueAlmostEveryPrime_iff_hasNaturalDensity_rat`).

## Main declarations

* `PaperLib.Nat.HasRelativePrimeDensity`, `PaperLib.Nat.hasRelativePrimeDensity_def`: relative
  asymptotic prime density on $\mathbb{N}$.
* `PaperLib.Nat.powerResiduePrimeSet`, `PaperLib.Nat.powerResiduePrimeSet_def`,
  `PaperLib.Nat.mem_powerResiduePrimeSet_iff`, `PaperLib.Nat.powerResiduePrimeSet_empty`,
  `PaperLib.Nat.ContainsPowerResidueAlmostEveryPrime`,
  `PaperLib.Nat.containsPowerResidueAlmostEveryPrime_def`: $q$-th power-residue prime sets and
  density-$1$ coverage.
* `PaperLib.Nat.one_le_card_filter_prime_Icc`,
  `PaperLib.Nat.tendsto_card_filter_prime_Icc_atTop`: positivity and divergence of the
  prime-counting denominator.
* `PaperLib.Nat.HasRelativePrimeDensity.unique`, `PaperLib.Nat.hasRelativePrimeDensity_empty`,
  `PaperLib.Nat.hasRelativePrimeDensity_setOf_prime`, `PaperLib.Nat.hasRelativePrimeDensity_univ`,
  `PaperLib.Nat.HasRelativePrimeDensity.nonneg`, `PaperLib.Nat.HasRelativePrimeDensity.le_one`,
  `PaperLib.Nat.HasRelativePrimeDensity.mono`, `PaperLib.Nat.HasRelativePrimeDensity.compl_primes`,
  `PaperLib.Nat.HasRelativePrimeDensity.compl`,
  `PaperLib.Nat.hasRelativePrimeDensity_symmDiff_zero_of_finite`,
  `PaperLib.Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime`,
  `PaperLib.Nat.hasRelativePrimeDensity_zero_of_finite`,
  `PaperLib.Nat.HasRelativePrimeDensity.infinite_inter_prime`,
  `PaperLib.Nat.hasRelativePrimeDensity_one_of_finite_compl_prime`: Boolean and finite-error
  calculus.
* `PaperLib.Nat.hasRelativePrimeDensity_iff_hasNaturalDensity_rat`,
  `PaperLib.Nat.containsPowerResidueAlmostEveryPrime_iff_hasNaturalDensity_rat`: equivalence with
  height-one natural density over $\mathbb{Q}$.

## References

* Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*,
  Springer, 1990, DOI `10.1007/978-1-4757-2103-4`.
* Jürgen Neukirch, *Algebraic Number Theory*, Springer, 1999,
  DOI `10.1007/978-3-662-03983-0`.
* Gérald Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*,
  American Mathematical Society, 2015, DOI `10.1090/gsm/163`.
* Lawrence C. Washington, *Introduction to Cyclotomic Fields*, Springer, 1997,
  DOI `10.1007/978-1-4612-1934-7`.
-/

public section

open Filter Topology
open scoped NumberField symmDiff
open IsDedekindDomain (HeightOneSpectrum)

namespace PaperLib.Nat

/-- A subset `S : Set ℕ` has *relative asymptotic prime density* `δ : ℝ` when the proportion of
primes `p ∈ S ∩ {1, ..., n}` among all primes `p ∈ {1, ..., n}` tends to `δ` as `n → ∞`. -/
def HasRelativePrimeDensity (S : Set ℕ) (δ : ℝ) : Prop := by
  classical
  exact Tendsto
    (fun n : ℕ ↦
      (((Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ) /
        (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ))
    atTop (𝓝 δ)

/-- Definitional unfolding of `PaperLib.Nat.HasRelativePrimeDensity`. -/
theorem hasRelativePrimeDensity_def (S : Set ℕ) (δ : ℝ) :
    HasRelativePrimeDensity S δ ↔ by
      classical
      exact Tendsto
        (fun n : ℕ ↦
          (((Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ) /
            (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ))
        atTop (𝓝 δ) := by
  rfl

/-- The *`q`-th power-residue prime set* $\mathcal{P}_q(A)$ of `A : Set ℤ`: the set of rational
primes `p` modulo which at least one `a ∈ A` is a `q`-th power residue. -/
def powerResiduePrimeSet (q : ℕ) (A : Set ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ a ∈ A, ∃ x : ℤ, (p : ℤ) ∣ x ^ q - a}

/-- Definitional unfolding of `PaperLib.Nat.powerResiduePrimeSet`. -/
theorem powerResiduePrimeSet_def (q : ℕ) (A : Set ℤ) :
    powerResiduePrimeSet q A =
      {p : ℕ | p.Prime ∧ ∃ a ∈ A, ∃ x : ℤ, (p : ℤ) ∣ x ^ q - a} := by
  rfl

/-- Membership criterion for `PaperLib.Nat.powerResiduePrimeSet`. -/
@[grind =]
theorem mem_powerResiduePrimeSet_iff {q : ℕ} {A : Set ℤ} {p : ℕ} :
    p ∈ powerResiduePrimeSet q A ↔ p.Prime ∧ ∃ a ∈ A, ∃ x : ℤ, (p : ℤ) ∣ x ^ q - a := by
  rfl

/-- The `q`-th power-residue prime set of the empty set is empty. -/
@[simp]
theorem powerResiduePrimeSet_empty (q : ℕ) : powerResiduePrimeSet q ∅ = ∅ := by
  ext p
  simp [mem_powerResiduePrimeSet_iff]

/-- `A : Set ℤ` *contains a `q`-th power residue modulo almost every prime* when
`PaperLib.Nat.powerResiduePrimeSet q A` has relative asymptotic prime density `1`. -/
def ContainsPowerResidueAlmostEveryPrime (q : ℕ) (A : Set ℤ) : Prop :=
  HasRelativePrimeDensity (powerResiduePrimeSet q A) 1

/-- Definitional unfolding of `PaperLib.Nat.ContainsPowerResidueAlmostEveryPrime`. -/
theorem containsPowerResidueAlmostEveryPrime_def (q : ℕ) (A : Set ℤ) :
    ContainsPowerResidueAlmostEveryPrime q A ↔
      HasRelativePrimeDensity (powerResiduePrimeSet q A) 1 := by
  rfl

/-! ### Positivity and divergence of the prime-counting denominator -/

/-- For every `n ≥ 2`, `{1, ..., n}` contains at least one prime (namely `2`). -/
theorem one_le_card_filter_prime_Icc {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ((Finset.Icc 1 n).filter Nat.Prime).card := by
  refine Finset.one_le_card.mpr ⟨2, Finset.mem_filter.mpr ?_⟩
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩, Nat.prime_two⟩

/-- The count of primes in `{1, ..., n}` diverges to `+∞` in `ℝ` as `n → ∞`. -/
theorem tendsto_card_filter_prime_Icc_atTop :
    Tendsto (fun n : ℕ ↦ (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun M ↦ ?_)
  induction M with
  | zero =>
    exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ m ih =>
    rcases ih with ⟨N, hN⟩
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (max (N + 1) 2)
    have hpN : N < p := by omega
    have hp2 : 2 ≤ p := by omega
    refine ⟨p, fun n hn ↦ ?_⟩
    have hsub : insert p ((Finset.Icc 1 N).filter Nat.Prime) ⊆
        (Finset.Icc 1 n).filter Nat.Prime := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩, hp_prime⟩
      · obtain ⟨hxIcc, hxp⟩ := Finset.mem_filter.mp hx'
        obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxIcc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, hxp⟩
    have hp_notmem : p ∉ (Finset.Icc 1 N).filter Nat.Prime := by
      intro hmem
      have hle : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_notmem] at hcard
    have hm := hN N le_rfl
    omega

/-! ### Boolean and finite-symmetric-difference calculus -/

/-- Relative asymptotic prime density is unique when it exists. -/
theorem HasRelativePrimeDensity.unique {S : Set ℕ} {δ₁ δ₂ : ℝ}
    (h₁ : HasRelativePrimeDensity S δ₁) (h₂ : HasRelativePrimeDensity S δ₂) :
    δ₁ = δ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The empty set has relative asymptotic prime density `0`. -/
@[simp]
theorem hasRelativePrimeDensity_empty : HasRelativePrimeDensity ∅ 0 := by
  rw [hasRelativePrimeDensity_def]
  simp

/-- The set of all primes has relative asymptotic prime density `1`. -/
@[simp]
theorem hasRelativePrimeDensity_setOf_prime :
    HasRelativePrimeDensity {p : ℕ | p.Prime} 1 := by
  rw [hasRelativePrimeDensity_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : (0 : ℝ) < (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast one_le_card_filter_prime_Icc hn
  have heq : (Finset.Icc 1 n).filter (fun p ↦ p ∈ {p : ℕ | p.Prime} ∧ p.Prime) =
      (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp
  simpa [heq] using (div_self hpos.ne').symm

/-- The universal set `Set.univ` has relative asymptotic prime density `1`. -/
@[simp]
theorem hasRelativePrimeDensity_univ : HasRelativePrimeDensity Set.univ 1 := by
  rw [hasRelativePrimeDensity_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : (0 : ℝ) < (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast one_le_card_filter_prime_Icc hn
  have heq : (Finset.Icc 1 n).filter (fun p ↦ p ∈ (Set.univ : Set ℕ) ∧ p.Prime) =
      (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp
  simpa [heq] using (div_self hpos.ne').symm

/-- Relative asymptotic prime density is always nonnegative. -/
theorem HasRelativePrimeDensity.nonneg {S : Set ℕ} {δ : ℝ}
    (h : HasRelativePrimeDensity S δ) : 0 ≤ δ := by
  refine ge_of_tendsto h (Eventually.of_forall fun n ↦ ?_)
  positivity

/-- Relative asymptotic prime density is at most `1`. -/
theorem HasRelativePrimeDensity.le_one {S : Set ℕ} {δ : ℝ}
    (h : HasRelativePrimeDensity S δ) : δ ≤ 1 := by
  classical
  refine le_of_tendsto h (Eventually.of_forall fun n ↦ ?_)
  have hle : ((Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime)).card ≤
      ((Finset.Icc 1 n).filter Nat.Prime).card := by
    refine Finset.card_le_card fun p hp ↦ ?_
    obtain ⟨hpIcc, _, hpp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpIcc, hpp⟩
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)

/-- Inclusion of prime intersections orders relative asymptotic prime densities. -/
theorem HasRelativePrimeDensity.mono {S₁ S₂ : Set ℕ} {δ₁ δ₂ : ℝ}
    (hsub : {p : ℕ | p ∈ S₁ ∧ p.Prime} ⊆ {p : ℕ | p ∈ S₂ ∧ p.Prime})
    (h₁ : HasRelativePrimeDensity S₁ δ₁) (h₂ : HasRelativePrimeDensity S₂ δ₂) :
    δ₁ ≤ δ₂ := by
  classical
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n ↦ ?_)
  have hle : ((Finset.Icc 1 n).filter (fun p ↦ p ∈ S₁ ∧ p.Prime)).card ≤
      ((Finset.Icc 1 n).filter (fun p ↦ p ∈ S₂ ∧ p.Prime)).card := by
    refine Finset.card_le_card fun p hp ↦ ?_
    obtain ⟨hpIcc, hpS₁⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpIcc, hsub hpS₁⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

/-- If `S` has relative asymptotic prime density `δ`, then `{p : ℕ | p.Prime} \ S` has relative
asymptotic prime density `1 - δ`. -/
theorem HasRelativePrimeDensity.compl_primes {S : Set ℕ} {δ : ℝ}
    (h : HasRelativePrimeDensity S δ) :
    HasRelativePrimeDensity ({p : ℕ | p.Prime} \ S) (1 - δ) := by
  classical
  rw [hasRelativePrimeDensity_def] at h ⊢
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : (0 : ℝ) < (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast one_le_card_filter_prime_Icc hn
  have hpart :
      ((Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime)).card +
        ((Finset.Icc 1 n).filter (fun p ↦ p ∈ ({p : ℕ | p.Prime} \ S) ∧ p.Prime)).card =
      ((Finset.Icc 1 n).filter Nat.Prime).card := by
    have hdisj : Disjoint
        ((Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime))
        ((Finset.Icc 1 n).filter (fun p ↦ p ∈ ({p : ℕ | p.Prime} \ S) ∧ p.Prime)) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact (Finset.mem_filter.mp hp₂).2.1.2 (Finset.mem_filter.mp hp₁).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  have hpart' :
      (((Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ) +
        (((Finset.Icc 1 n).filter (fun p ↦ p ∈ ({p : ℕ | p.Prime} \ S) ∧ p.Prime)).card : ℝ) =
      (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hpart
  rw [← div_self hpos.ne', ← sub_div, ← hpart', add_sub_cancel_left]
  congr 3
  ext p
  simp

/-- If `S` has relative asymptotic prime density `δ`, then `Sᶜ` has relative asymptotic prime
density `1 - δ`. -/
theorem HasRelativePrimeDensity.compl {S : Set ℕ} {δ : ℝ}
    (h : HasRelativePrimeDensity S δ) :
    HasRelativePrimeDensity Sᶜ (1 - δ) := by
  classical
  have h' := h.compl_primes
  rw [hasRelativePrimeDensity_def] at h' ⊢
  refine h'.congr fun n ↦ ?_
  congr 3
  ext p
  simp only [Finset.mem_filter, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_compl_iff]
  tauto

/-- Any set containing only finitely many primes has relative asymptotic prime density `0`. -/
theorem hasRelativePrimeDensity_zero_of_finite {S : Set ℕ}
    (hfin : (S ∩ {p : ℕ | p.Prime}).Finite) :
    HasRelativePrimeDensity S 0 := by
  classical
  rw [hasRelativePrimeDensity_def]
  have hlim : Tendsto
      (fun n : ℕ ↦ (hfin.toFinset.card : ℝ) / (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_card_filter_prime_Icc_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  have hsub : (Finset.Icc 1 n).filter (fun p ↦ p ∈ S ∧ p.Prime) ⊆ hfin.toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hp).2
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)

/-- If `(S₁ ∆ S₂) ∩ {p | p.Prime}` is finite, then `S₁ ∆ S₂` has relative asymptotic prime
density `0`. -/
theorem hasRelativePrimeDensity_symmDiff_zero_of_finite {S₁ S₂ : Set ℕ}
    (hfin : ((S₁ ∆ S₂) ∩ {p : ℕ | p.Prime}).Finite) :
    HasRelativePrimeDensity (S₁ ∆ S₂) 0 :=
  hasRelativePrimeDensity_zero_of_finite hfin

/-- Modifying a set on finitely many primes preserves its relative asymptotic prime density. -/
theorem hasRelativePrimeDensity_iff_of_finite_symmDiff_prime {S₁ S₂ : Set ℕ}
    (hfin : ((S₁ ∆ S₂) ∩ {p : ℕ | p.Prime}).Finite) (δ : ℝ) :
    HasRelativePrimeDensity S₁ δ ↔ HasRelativePrimeDensity S₂ δ := by
  classical
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun p ↦ p ∈ (S₁ ∆ S₂) ∧ p.Prime)).card : ℝ) /
          (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ))
      atTop (𝓝 0) :=
    hasRelativePrimeDensity_symmDiff_zero_of_finite hfin
  have hbound : ∀ n : ℕ,
      |(((Finset.Icc 1 n).filter (fun p ↦ p ∈ S₁ ∧ p.Prime)).card : ℝ) /
          (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) -
        (((Finset.Icc 1 n).filter (fun p ↦ p ∈ S₂ ∧ p.Prime)).card : ℝ) /
          (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ)| ≤
      (((Finset.Icc 1 n).filter (fun p ↦ p ∈ (S₁ ∆ S₂) ∧ p.Prime)).card : ℝ) /
        (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
    intro n
    set F₁ := (Finset.Icc 1 n).filter (fun p ↦ p ∈ S₁ ∧ p.Prime)
    set F₂ := (Finset.Icc 1 n).filter (fun p ↦ p ∈ S₂ ∧ p.Prime)
    set Fd := (Finset.Icc 1 n).filter (fun p ↦ p ∈ (S₁ ∆ S₂) ∧ p.Prime)
    have hsub1 : F₁ \ F₂ ⊆ Fd := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpIcc, hpS₁, hpp⟩ := Finset.mem_filter.mp hp1
      have hpS₂ : p ∉ S₂ := fun h ↦ hp2 (Finset.mem_filter.mpr ⟨hpIcc, h, hpp⟩)
      exact Finset.mem_filter.mpr ⟨hpIcc, Set.mem_symmDiff.mpr (Or.inl ⟨hpS₁, hpS₂⟩), hpp⟩
    have hsub2 : F₂ \ F₁ ⊆ Fd := by
      intro p hp
      obtain ⟨hp2, hp1⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpIcc, hpS₂, hpp⟩ := Finset.mem_filter.mp hp2
      have hpS₁ : p ∉ S₁ := fun h ↦ hp1 (Finset.mem_filter.mpr ⟨hpIcc, h, hpp⟩)
      exact Finset.mem_filter.mpr ⟨hpIcc, Set.mem_symmDiff.mpr (Or.inr ⟨hpS₂, hpS₁⟩), hpp⟩
    have hc1 : F₁.card ≤ F₂.card + Fd.card := by
      have h := Finset.card_sdiff_add_card_inter F₁ F₂
      have hle : (F₁ \ F₂).card ≤ Fd.card := Finset.card_le_card hsub1
      have hle2 : (F₁ ∩ F₂).card ≤ F₂.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hc2 : F₂.card ≤ F₁.card + Fd.card := by
      have h := Finset.card_sdiff_add_card_inter F₂ F₁
      have hle : (F₂ \ F₁).card ≤ Fd.card := Finset.card_le_card hsub2
      have hle1 : (F₂ ∩ F₁).card ≤ F₁.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hc1' : (F₁.card : ℝ) ≤ (F₂.card : ℝ) + (Fd.card : ℝ) := by exact_mod_cast hc1
    have hc2' : (F₂.card : ℝ) ≤ (F₁.card : ℝ) + (Fd.card : ℝ) := by exact_mod_cast hc2
    simp only [← sub_div, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hdiff : Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun p ↦ p ∈ S₁ ∧ p.Prime)).card : ℝ) /
          (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) -
        (((Finset.Icc 1 n).filter (fun p ↦ p ∈ S₂ ∧ p.Prime)).card : ℝ) /
          (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
  rw [hasRelativePrimeDensity_def, hasRelativePrimeDensity_def]
  constructor
  · intro h₁
    simpa using h₁.sub hdiff
  · intro h₂
    simpa using h₂.add hdiff

/-- A set of nonzero relative asymptotic prime density contains infinitely many primes. -/
theorem HasRelativePrimeDensity.infinite_inter_prime {S : Set ℕ} {δ : ℝ}
    (h : HasRelativePrimeDensity S δ) (hδ : δ ≠ 0) :
    (S ∩ {p : ℕ | p.Prime}).Infinite := fun hfin ↦
  hδ (h.unique (hasRelativePrimeDensity_zero_of_finite hfin))

/-- Any set containing all but finitely many primes has relative asymptotic prime density `1`. -/
theorem hasRelativePrimeDensity_one_of_finite_compl_prime {S : Set ℕ}
    (hfin : ({p : ℕ | p.Prime} \ S).Finite) :
    HasRelativePrimeDensity S 1 := by
  have hfin' : ((S ∆ {p : ℕ | p.Prime}) ∩ {p : ℕ | p.Prime}).Finite := by
    refine hfin.subset fun p hp ↦ ?_
    obtain ⟨hp_sd, hpp⟩ := hp
    rcases Set.mem_symmDiff.mp hp_sd with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact absurd hpp hnot
    · exact ⟨hpp, hnot⟩
  exact (hasRelativePrimeDensity_iff_of_finite_symmDiff_prime hfin' 1).mpr
    hasRelativePrimeDensity_setOf_prime

/-! ### Equivalence with height-one natural density over `ℚ` -/

private lemma card_primesLE_rat_filter_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℝ) :
    ((TauCeti.primesLE ℚ x).filter
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal ∈ S)).card =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)).card := by
  refine Finset.card_bij (fun (v : HeightOneSpectrum (𝓞 ℚ)) _ ↦ Ideal.absNorm v.asIdeal)
    ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv_le, hvS⟩ := Finset.mem_filter.mp hv
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using Rat.HeightOneSpectrum.prime_natGenerator v
    have hle_real : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)).mp hv_le
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hle_real⟩, hvS, hp⟩
  · intro v₁ _ v₂ _ h
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  · intro p hp
    obtain ⟨hpIcc, hpS, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hple⟩ := Finset.mem_Icc.mp hpIcc
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hpp
    refine ⟨v, Finset.mem_filter.mpr
      ⟨(TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)).mpr ?_,
        ?_⟩, hv⟩
    · rw [hv]
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg p)
        (le_trans (Nat.cast_le.mpr hple) (Nat.floor_le (by
          by_contra hxneg
          have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hxneg)
          have hp2 := hpp.two_le
          omega)))
      exact (Nat.cast_le.mpr hple).trans (Nat.floor_le hx0)
    · rwa [hv]

private lemma primeCount_rat_eq_card_Icc (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℝ) :
    TauCeti.primeCount ℚ
        {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ S} x =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ) := by
  rw [TauCeti.primeCount_eq_card]
  exact_mod_cast card_primesLE_rat_filter_eq S x

private lemma primeCount_rat_univ_eq_card_Icc (x : ℝ) :
    TauCeti.primeCount ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) x =
      (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
  have huniv :
      (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) =
        {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ (Set.univ : Set ℕ)} := by
    ext v
    simp
  rw [huniv, primeCount_rat_eq_card_Icc]
  congr 3
  ext p
  simp

/-- Relative asymptotic prime density of `S : Set ℕ` agrees with ratio-normalized natural density
`NumberField.Set.HasNaturalDensity` on the height-one prime spectrum of `𝓞 ℚ`. -/
theorem hasRelativePrimeDensity_iff_hasNaturalDensity_rat (S : Set ℕ) (δ : ℝ) :
    HasRelativePrimeDensity S δ ↔
      NumberField.Set.HasNaturalDensity
        {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ S} δ := by
  classical
  rw [hasRelativePrimeDensity_def, NumberField.Set.hasNaturalDensity_def]
  simp_rw [primeCount_rat_eq_card_Icc, primeCount_rat_univ_eq_card_Icc]
  constructor
  · intro h
    exact h.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun x hx ↦ Nat.le_floor hx⟩)
  · intro h
    have hcomp := h.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Nat.floor_natCast] using hcomp

/-- `A : Set ℤ` contains a `q`-th power residue modulo almost every rational prime if and only if
the corresponding set of height-one primes of `𝓞 ℚ` has natural density `1`. -/
theorem containsPowerResidueAlmostEveryPrime_iff_hasNaturalDensity_rat (q : ℕ) (A : Set ℤ) :
    ContainsPowerResidueAlmostEveryPrime q A ↔
      NumberField.Set.HasNaturalDensity
        {v : HeightOneSpectrum (𝓞 ℚ) |
          Ideal.absNorm v.asIdeal ∈ powerResiduePrimeSet q A} 1 :=
  hasRelativePrimeDensity_iff_hasNaturalDensity_rat (powerResiduePrimeSet q A) 1

end PaperLib.Nat

end
