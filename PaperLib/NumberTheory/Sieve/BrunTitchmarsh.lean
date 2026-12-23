module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The Brun–Titchmarsh Inequality, Progression Prime Sums, and Iterated Carmichael Divisibility

Prime sets in arithmetic progressions modulo $n$, the restricted radical $(m, \mathcal{P}_n)$
supported on primes $p \equiv 1 \pmod n$, the unconditional Brun–Titchmarsh upper bound for
$\pi(z; n, a)$ ($z > n \ge 1$), its dyadic corollary bounding $\sum_{p \in \mathcal{P}_n(z)} 1/p$
by $109 (\log \log z) / \varphi(n)$ ($z > e^e$), the two-step prime-power divisibility tree for
`ArithmeticFunction.carmichael`, and the Martin–Pomerance upper bound
$47636 x (\log \log x)^2 / q^\alpha$ for $q^\alpha \mid \lambda(\lambda(m))$ up to $x$.

## Main declarations

- `Nat.IsPrimeCongrOne`, `Nat.primesCongrOne`, `Nat.primeCountingMod`, `Nat.gcdPrimesCongrOne`:
  progression prime predicate, truncated prime finset $\mathcal{P}_n(z)$, progression prime count
  $\pi(z; n, a)$ (bridged via `Nat.primeCountingMod_eq_primeCountMod`), and restricted radical.
- `Nat.primeCountingMod_le_nine_mul_div`, `Nat.exists_primeCountingMod_le`: unconditional
  Brun–Titchmarsh upper bounds for $\pi(z; n, a)$ when $z > n \ge 1$.
- `Nat.sum_inv_primesCongrOne_le`, `Nat.exists_sum_inv_primesCongrOne_le`: dyadic upper bounds for
  $\sum_{p \in \mathcal{P}_n(z)} 1/p$ when $z > e^e$.
- `ArithmeticFunction.prime_pow_dvd_carmichael_imp`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_carmichael_imp`: one-step and four-branch two-step
  prime-power divisibility classifications for `ArithmeticFunction.carmichael`.
- `Nat.card_filter_pow_dvd_carmichael_carmichael_le`,
  `Nat.exists_card_filter_pow_dvd_carmichael_carmichael_le`: Martin–Pomerance upper bounds for
  $\#\{1 \le m \le \lfloor x \rfloor_+ : q^\alpha \mid \lambda(\lambda(m))\}$ when $x > e^e$.
-/

public section

namespace Nat

/-! ### Progression prime sets, progression counts, and the restricted radical -/

/-- Predicate asserting that $p$ is prime and $p \equiv 1 \pmod n$. -/
def IsPrimeCongrOne (n p : ℕ) : Prop := p.Prime ∧ p ≡ 1 [MOD n]

/-- Definitional equivalence for `Nat.IsPrimeCongrOne`. -/
@[simp, grind =]
theorem isPrimeCongrOne_iff {n p : ℕ} : IsPrimeCongrOne n p ↔ p.Prime ∧ p ≡ 1 [MOD n] := Iff.rfl

/-- Decidability of `Nat.IsPrimeCongrOne` for all natural-number arguments. -/
instance instDecidablePredIsPrimeCongrOne (n : ℕ) : DecidablePred (IsPrimeCongrOne n) :=
  fun p ↦ decidable_of_iff (p.Prime ∧ p ≡ 1 [MOD n]) isPrimeCongrOne_iff.symm

/-- Primality projection from `Nat.IsPrimeCongrOne`. -/
theorem IsPrimeCongrOne.prime {n p : ℕ} (h : IsPrimeCongrOne n p) : p.Prime := h.1

/-- Congruence projection $p \equiv 1 \pmod n$ from `Nat.IsPrimeCongrOne`. -/
theorem IsPrimeCongrOne.modEq {n p : ℕ} (h : IsPrimeCongrOne n p) : p ≡ 1 [MOD n] := h.2

/-- Characterization of `Nat.IsPrimeCongrOne` via $n \mid p - 1$. -/
theorem isPrimeCongrOne_iff_prime_and_dvd_sub_one {n p : ℕ} :
    IsPrimeCongrOne n p ↔ p.Prime ∧ n ∣ p - 1 := by
  rw [isPrimeCongrOne_iff]; refine and_congr_right fun hp ↦ ?_
  rw [← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast,
    Nat.cast_sub hp.one_le, Nat.cast_one]

/-- Divisibility $n \mid p - 1$ for $p$ satisfying `Nat.IsPrimeCongrOne n p`. -/
theorem IsPrimeCongrOne.dvd_sub_one {n p : ℕ} (h : IsPrimeCongrOne n p) : n ∣ p - 1 :=
  (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp h).2

/-- Every prime $p$ congruent to $1$ modulo $n$ satisfies $n < p$. -/
theorem IsPrimeCongrOne.lt {n p : ℕ} (h : IsPrimeCongrOne n p) : n < p := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact h.prime.pos
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn0) with rfl | hn2
    · exact h.prime.one_lt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h.prime.one_lt) h.dvd_sub_one; omega

/-- Concrete positive witness: $7$ is prime and $7 \equiv 1 \pmod 3$. -/
theorem isPrimeCongrOne_three_seven : IsPrimeCongrOne 3 7 := by rw [isPrimeCongrOne_iff]; decide

/-- Satisfiability witness for `Nat.IsPrimeCongrOne`. -/
theorem exists_isPrimeCongrOne : ∃ n p : ℕ, IsPrimeCongrOne n p :=
  ⟨3, 7, isPrimeCongrOne_three_seven⟩

/-- Concrete non-tautology witness: $5$ is prime, yet $5 \not\equiv 1 \pmod 3$. -/
theorem not_isPrimeCongrOne_three_five : ¬ IsPrimeCongrOne 3 5 := by
  rw [isPrimeCongrOne_iff]; decide

/-- Non-tautology witness for `Nat.IsPrimeCongrOne`. -/
theorem exists_not_isPrimeCongrOne : ∃ n p : ℕ, ¬ IsPrimeCongrOne n p :=
  ⟨3, 5, not_isPrimeCongrOne_three_five⟩

/-- Finite set $\mathcal{P}_n(z)$ of primes $p \le \lfloor z \rfloor_+$ congruent to $1 \pmod n$. -/
noncomputable def primesCongrOne (n : ℕ) (z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p ≡ 1 [MOD n])

/-- Definitional equation for `Nat.primesCongrOne`. -/
theorem primesCongrOne_def (n : ℕ) (z : ℝ) :
    primesCongrOne n z = (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p ≡ 1 [MOD n]) := by rfl

/-- Floor-level membership characterization of `Nat.primesCongrOne`. -/
theorem mem_primesCongrOne_iff_le_floor {n : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ primesCongrOne n z ↔ p.Prime ∧ p ≤ ⌊z⌋₊ ∧ p ≡ 1 [MOD n] := by
  rw [primesCongrOne_def, Finset.mem_filter, Nat.mem_primesLE]; tauto

/-- Real-threshold membership characterization of `Nat.primesCongrOne`. -/
@[simp, grind =]
theorem mem_primesCongrOne_iff {n : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ primesCongrOne n z ↔ p.Prime ∧ (p : ℝ) ≤ z ∧ p ≡ 1 [MOD n] := by
  rw [mem_primesCongrOne_iff_le_floor]
  refine and_congr_right fun hp ↦ and_congr_left fun _ ↦ ?_
  by_cases hz : 0 ≤ z
  · exact Nat.le_floor_iff hz
  · rw [Nat.floor_of_nonpos (not_le.mp hz).le]
    exact ⟨fun hp0 ↦ absurd hp0 (by have := hp.two_le; omega),
      fun hpz ↦ by linarith [show (0 : ℝ) < p by exact_mod_cast hp.pos]⟩

/-- Predicate-based membership characterization of `Nat.primesCongrOne`. -/
theorem mem_primesCongrOne_iff_isPrimeCongrOne {n : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ primesCongrOne n z ↔ IsPrimeCongrOne n p ∧ (p : ℝ) ≤ z := by
  rw [mem_primesCongrOne_iff, isPrimeCongrOne_iff]; tauto

/-- At modulus $n = 1$, `Nat.primesCongrOne 1 z` equals `Nat.primesLE ⌊z⌋₊`. -/
theorem primesCongrOne_one (z : ℝ) : primesCongrOne 1 z = Nat.primesLE ⌊z⌋₊ := by
  ext p; simp [primesCongrOne_def, Nat.modEq_one]

/-- When $z \le n$, `Nat.primesCongrOne n z` is empty. -/
theorem primesCongrOne_eq_empty_of_le {n : ℕ} {z : ℝ} (hz : z ≤ (n : ℝ)) :
    primesCongrOne n z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  rcases mem_primesCongrOne_iff_isPrimeCongrOne.mp hp with ⟨hp1, hpz⟩
  linarith [show (n : ℝ) < p by exact_mod_cast hp1.lt]

/-- Monotonicity of `Nat.primesCongrOne` in the real cutoff $z$. -/
theorem primesCongrOne_mono {n : ℕ} {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    primesCongrOne n z₁ ⊆ primesCongrOne n z₂ := fun _ hp ↦ by
  rcases mem_primesCongrOne_iff.mp hp with ⟨hp1, hp2, hp3⟩
  exact mem_primesCongrOne_iff.mpr ⟨hp1, hp2.trans hz, hp3⟩

/-- Progression prime counting function $\pi(z; n, a)$ on $[1, \lfloor z \rfloor_+]$. -/
noncomputable def primeCountingMod (z : ℝ) (n : ℕ) (a : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (n : ℤ)])).card

/-- Definitional equation for `Nat.primeCountingMod`. -/
theorem primeCountingMod_def (z : ℝ) (n : ℕ) (a : ℤ) :
    primeCountingMod z n a =
      ((Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (n : ℤ)])).card := by
  rfl

/-- Bridge identifying `Nat.primeCountingMod` with `LargeSieve.primeCountMod` on `ZMod n`. -/
theorem primeCountingMod_eq_primeCountMod (z : ℝ) (n : ℕ) (a : ℤ) :
    primeCountingMod z n a = LargeSieve.primeCountMod n (a : ZMod n) z := by
  rw [primeCountingMod_def, LargeSieve.primeCountMod_def]; congr 1; ext p
  simp only [Finset.mem_filter, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]

/-- At cutoff $z = 0$, `Nat.primeCountingMod` vanishes. -/
@[simp, grind =]
theorem primeCountingMod_zero_left (n : ℕ) (a : ℤ) : primeCountingMod 0 n a = 0 := by
  simp [primeCountingMod_def]

/-- At residue $a = 1$, `Nat.primeCountingMod z n 1` equals `(Nat.primesCongrOne n z).card`. -/
theorem primeCountingMod_one_right (z : ℝ) (n : ℕ) :
    primeCountingMod z n 1 = (primesCongrOne n z).card := by
  rw [primeCountingMod_def]; congr 1; ext p
  rw [Finset.mem_filter, Finset.mem_Icc, mem_primesCongrOne_iff_le_floor]
  exact ⟨fun ⟨⟨_, hpz⟩, hp, hmod⟩ ↦ ⟨hp, hpz, Int.natCast_modEq_iff.mp hmod⟩,
    fun ⟨hp, hpz, hmod⟩ ↦ ⟨⟨hp.one_le, hpz⟩, hp, Int.natCast_modEq_iff.mpr hmod⟩⟩

/-- Monotonicity of `Nat.primeCountingMod` in the real cutoff $z$. -/
theorem primeCountingMod_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (n : ℕ) (a : ℤ) :
    primeCountingMod z₁ n a ≤ primeCountingMod z₂ n a := by
  rw [primeCountingMod_def, primeCountingMod_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hz)))

/-- Restricted radical $(m, \mathcal{P}_n) = \prod_{p \mid m,\, p \equiv 1 \pmod n} p$. -/
def gcdPrimesCongrOne (m n : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p ↦ p ≡ 1 [MOD n])).prod id

/-- Definitional equation for `Nat.gcdPrimesCongrOne`. -/
theorem gcdPrimesCongrOne_def (m n : ℕ) :
    gcdPrimesCongrOne m n = (m.primeFactors.filter (fun p ↦ p ≡ 1 [MOD n])).prod id := by rfl

/-- At $m = 0$, the restricted radical $(0, \mathcal{P}_n)$ equals $1$. -/
@[simp, grind =]
theorem gcdPrimesCongrOne_zero_left (n : ℕ) : gcdPrimesCongrOne 0 n = 1 := by
  simp [gcdPrimesCongrOne_def]

/-- At $m = 1$, the restricted radical $(1, \mathcal{P}_n)$ equals $1$. -/
@[simp, grind =]
theorem gcdPrimesCongrOne_one_left (n : ℕ) : gcdPrimesCongrOne 1 n = 1 := by
  simp [gcdPrimesCongrOne_def]

/-- At modulus $n = 1$, $(m, \mathcal{P}_1)$ equals the full radical $\prod_{p \mid m} p$. -/
theorem gcdPrimesCongrOne_one_right (m : ℕ) : gcdPrimesCongrOne m 1 = m.primeFactors.prod id := by
  simp [gcdPrimesCongrOne_def, Nat.modEq_one]

/-- Positivity of the restricted radical $(m, \mathcal{P}_n)$. -/
theorem gcdPrimesCongrOne_pos (m n : ℕ) : 0 < gcdPrimesCongrOne m n := by
  rw [gcdPrimesCongrOne_def]
  exact Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- Divisibility $(m, \mathcal{P}_n) \mid m$ for all $m, n \in \mathbb{N}$. -/
theorem gcdPrimesCongrOne_dvd (m n : ℕ) : gcdPrimesCongrOne m n ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [gcdPrimesCongrOne_zero_left, one_dvd]
  · rw [gcdPrimesCongrOne_def]
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)

/-- Squarefreeness of $(m, \mathcal{P}_n)$ for all $m, n \in \mathbb{N}$. -/
theorem squarefree_gcdPrimesCongrOne (m n : ℕ) : Squarefree (gcdPrimesCongrOne m n) := by
  rw [gcdPrimesCongrOne_def]
  have hS : ∀ p ∈ m.primeFactors.filter (fun p ↦ p ≡ 1 [MOD n]), p.Prime :=
    fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  revert hS
  induction m.primeFactors.filter (fun p ↦ p ≡ 1 [MOD n]) using Finset.cons_induction with
  | empty => exact fun _ ↦ squarefree_one
  | cons p s hp ih =>
    intro hS; rw [Finset.prod_cons, id_eq, Nat.squarefree_mul_iff]
    have hp_prime := hS p (Finset.mem_cons_self p s)
    refine ⟨?_, hp_prime.squarefree, ih fun q hq ↦ hS q (Finset.mem_cons.mpr (Or.inr hq))⟩
    exact Nat.Coprime.prod_right fun q hq ↦ hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp (((Nat.dvd_prime (hS q (Finset.mem_cons.mpr (Or.inr hq)))).mp hdvd).resolve_left
        hp_prime.ne_one ▸ hq)

/-- Prime-divisor characterization of $(m, \mathcal{P}_n)$ for $m \ne 0$. -/
theorem dvd_gcdPrimesCongrOne_iff_of_prime {m n p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    p ∣ gcdPrimesCongrOne m n ↔ p ∣ m ∧ p ≡ 1 [MOD n] := by
  rw [gcdPrimesCongrOne_def, Prime.dvd_finsetProd_iff hp.prime]
  refine ⟨fun ⟨q, hq, hpq⟩ ↦ ?_, fun ⟨hpm, hmod⟩ ↦ ?_⟩
  · rcases Finset.mem_filter.mp hq with ⟨hqm, hqmod⟩
    have heq : p = q := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hqm)).mp hpq).resolve_left
      hp.ne_one
    subst heq; exact ⟨Nat.dvd_of_mem_primeFactors hqm, hqmod⟩
  · exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩, hmod⟩, dvd_rfl⟩

/-- Characterization of $(m, \mathcal{P}_n) > 1$ for $m \ne 0$. -/
theorem one_lt_gcdPrimesCongrOne_iff {m n : ℕ} (hm : m ≠ 0) :
    1 < gcdPrimesCongrOne m n ↔ ∃ p, IsPrimeCongrOne n p ∧ p ∣ m := by
  refine ⟨fun h1 ↦ ?_, fun ⟨p, hp, hpm⟩ ↦ ?_⟩
  · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd h1.ne'
    rcases (dvd_gcdPrimesCongrOne_iff_of_prime hm hp_prime).mp hp_dvd with ⟨hpm, hmod⟩
    exact ⟨p, ⟨hp_prime, hmod⟩, hpm⟩
  · exact lt_of_lt_of_le hp.prime.one_lt (Nat.le_of_dvd (gcdPrimesCongrOne_pos m n)
      ((dvd_gcdPrimesCongrOne_iff_of_prime hm hp.prime).mpr ⟨hpm, hp.modEq⟩))

/-- Characterization of $(m, \mathcal{P}_n) = 1$ for $m \ne 0$. -/
theorem gcdPrimesCongrOne_eq_one_iff {m n : ℕ} (hm : m ≠ 0) :
    gcdPrimesCongrOne m n = 1 ↔ ∀ p, IsPrimeCongrOne n p → ¬ p ∣ m := by
  have hpos := gcdPrimesCongrOne_pos m n
  rw [show (gcdPrimesCongrOne m n = 1 ↔ ¬ 1 < gcdPrimesCongrOne m n) by omega,
    one_lt_gcdPrimesCongrOne_iff hm]
  push Not; rfl

/-- Coprime multiplicativity $(ab, \mathcal{P}_n) = (a, \mathcal{P}_n)(b, \mathcal{P}_n)$. -/
theorem gcdPrimesCongrOne_mul_of_coprime {a b n : ℕ} (hab : a.Coprime b) :
    gcdPrimesCongrOne (a * b) n = gcdPrimesCongrOne a n * gcdPrimesCongrOne b n := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Nat.coprime_zero_left] at hab; subst hab
    simp only [gcdPrimesCongrOne_zero_left, gcdPrimesCongrOne_one_left, mul_one]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [Nat.coprime_zero_right] at hab; subst hab
    simp only [mul_zero, gcdPrimesCongrOne_zero_left, gcdPrimesCongrOne_one_left, mul_one]
  rw [gcdPrimesCongrOne_def, gcdPrimesCongrOne_def, gcdPrimesCongrOne_def, hab.primeFactors_mul,
    Finset.filter_union]
  exact Finset.prod_union (hab.disjoint_primeFactors.mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-! ### Unconditional Brun–Titchmarsh inequality -/

/-- Explicit unconditional Brun–Titchmarsh inequality: for every modulus $n \ge 1$, integer residue
$a \in \mathbb{Z}$, and real cutoff $z > n$,
$\pi(z; n, a) \le 9 \frac{z}{\varphi(n) \log(z / n)}$. -/
theorem primeCountingMod_le_nine_mul_div {n : ℕ} (hn : 1 ≤ n) (a : ℤ) {z : ℝ} (hz : (n : ℝ) < z) :
    (primeCountingMod z n a : ℝ) ≤ 9 * (z / ((n.totient : ℝ) * Real.log (z / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hz0 : 0 ≤ z := by linarith
  have hy : 1 < z / (n : ℝ) := (one_lt_div hn_pos).mpr hz
  have hlog_pos : 0 < Real.log (z / (n : ℝ)) := Real.log_pos hy
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have htot_le : (n.totient : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
  let r : ℕ := (a % (n : ℤ)).toNat
  have hred : primeCountingMod z n a ≤ 1 +
      Int.linearFormsPrimeCount 1 (fun _ ↦ (n : ℤ)) (fun _ ↦ (r : ℤ)) (z / (n : ℝ)) := by
    rw [primeCountingMod_def, Int.linearFormsPrimeCount_def]
    have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hr_coe : (r : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hnZ.ne')
    let S := (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (n : ℤ)])
    have hmod_r : ∀ p ∈ S, p % n = r := fun p hp ↦ by
      have hcongr : (p : ℤ) % (n : ℤ) = a % (n : ℤ) := (Finset.mem_filter.mp hp).2.2
      rw [← hr_coe, ← Int.natCast_emod] at hcongr; exact Int.ofNat.inj hcongr
    have hS_sub : S ⊆ S.filter (fun p ↦ p / n = 0) ∪ S.filter (fun p ↦ ¬ p / n = 0) := fun p hp ↦
      if h0 : p / n = 0 then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
      else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
    refine (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · refine (Finset.card_le_card (t := {r}) fun p hp ↦ ?_).trans (by simp)
      rcases Finset.mem_filter.mp hp with ⟨hpS, hdiv0⟩
      have hdiv := Nat.div_add_mod p n
      rw [hdiv0, mul_zero, zero_add, hmod_r p hpS] at hdiv
      exact Finset.mem_singleton.mpr hdiv.symm
    · refine Finset.card_le_card_of_injOn (fun p ↦ p / n) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Int.mem_linearFormsPrimeFinset_iff] at hp ⊢
        rcases hp with ⟨hpS, hdiv_ne⟩
        have hp_mem := Finset.mem_filter.mp hpS
        have hp_le_z : (p : ℝ) ≤ z := (Nat.le_floor_iff hz0).mp (Finset.mem_Icc.mp hp_mem.1).2
        have hdiv_eq : n * (p / n) + r = p := by simpa [hmod_r p hpS] using Nat.div_add_mod p n
        have hk_le : ((p / n : ℕ) : ℝ) ≤ z / (n : ℝ) := by
          rw [le_div_iff₀' hn_pos]
          have hnk : ((n * (p / n) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le.intro hdiv_eq)
          simpa [Nat.cast_mul] using hnk.trans hp_le_z
        exact ⟨⟨Nat.pos_of_ne_zero hdiv_ne, (Nat.le_floor_iff (by positivity)).mpr hk_le⟩,
          fun _ ↦ ⟨p, hp_mem.2.1, by exact_mod_cast hdiv_eq⟩⟩
      · simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂; dsimp only at heq
        calc p₁ = n * (p₁ / n) + p₁ % n := (Nat.div_add_mod p₁ n).symm
          _ = n * (p₂ / n) + p₂ % n := by rw [heq, hmod_r p₁ hp₁.1, hmod_r p₂ hp₂.1]
          _ = p₂ := Nat.div_add_mod p₂ n
  have hone : 1 ≤ z / ((n.totient : ℝ) * Real.log (z / (n : ℝ))) := by
    rw [one_le_div (mul_pos htot_pos hlog_pos)]
    have hlog_le : Real.log (z / (n : ℝ)) ≤ z / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < z / (n : ℝ))]
    exact (mul_le_mul htot_le hlog_le hlog_pos.le hn_pos.le).trans_eq (mul_div_cancel₀ z hn_pos.ne')
  have hstep : (primeCountingMod z n a : ℝ) ≤ 1 +
      (Int.linearFormsPrimeCount 1 (fun _ ↦ (n : ℤ)) (fun _ ↦ (r : ℤ)) (z / (n : ℝ)) : ℝ) := by
    exact_mod_cast hred
  have hbt := Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log hn (r : ℤ) hy
  have hsimp : 8 * ((n : ℝ) / (n.totient : ℝ)) * ((z / (n : ℝ)) / Real.log (z / (n : ℝ))) =
      8 * (z / ((n.totient : ℝ) * Real.log (z / (n : ℝ)))) := by
    field_simp [hn_pos.ne', htot_pos.ne', hlog_pos.ne']
  linarith

/-- Existential unconditional Brun–Titchmarsh bound across $z > n \ge 1$ and $a \in \mathbb{Z}$. -/
theorem exists_primeCountingMod_le :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℤ) (z : ℝ), (n : ℝ) < z →
      (Nat.primeCountingMod z n a : ℝ) ≤
        C * (z / ((Nat.totient n : ℝ) * Real.log (z / (n : ℝ)))) :=
  ⟨9, by norm_num, fun _ hn a _ hz ↦ primeCountingMod_le_nine_mul_div hn a hz⟩

end Nat

/-! ### Dyadic reciprocal sums of primes congruent to $1$ modulo $n$ -/

namespace Real

/-- Elementary lower bound $\frac{1}{2} \le \log 2$ on the natural logarithm of $2$. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  simpa [Real.log_exp] using Real.log_le_log hexp_pos
    (by nlinarith [mul_le_mul_of_nonneg_left h1 hexp_pos.le] : Real.exp (1 / 2 : ℝ) ≤ 2)

/-- Elementary upper bound $\log 2 \le 1$ on the natural logarithm of $2$. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)]

/-- For every real $z > e^e$, the iterated logarithm satisfies $\log(\log z) > 1$. -/
theorem one_lt_log_log_of_exp_exp_lt {z : ℝ} (hz : Real.exp (Real.exp 1) < z) :
    1 < Real.log (Real.log z) := by
  have hlogz : Real.exp 1 < Real.log z := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hz
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogz

end Real

namespace Nat

/-- Initial-block bound $\sum_{p \in \mathcal{P}_n(z),\, p \le 2n} 1/p \le 1 / \varphi(n)$
for $n \ge 1$. -/
theorem sum_inv_primesCongrOne_filter_le_two_mul {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    (∑ p ∈ (primesCongrOne n z).filter (fun p ↦ p ≤ 2 * n), (1 / (p : ℝ))) ≤
      1 / (n.totient : ℝ) := by
  have hsub : (primesCongrOne n z).filter (fun p ↦ p ≤ 2 * n) ⊆ {n + 1} := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, hp2n⟩
    rcases mem_primesCongrOne_iff_isPrimeCongrOne.mp hpP with ⟨hp1, _⟩
    have hgt : n < p := hp1.lt
    obtain ⟨k, hk⟩ := hp1.dvd_sub_one
    have hk1 : k = 1 := by
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
      have hk_lt : k < 2 := by by_contra! hk2; have := Nat.mul_le_mul_left n hk2; omega
      omega
    rw [hk1, mul_one] at hk; exact Finset.mem_singleton.mpr (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
  rw [Finset.sum_singleton]
  exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr hn)
    (by exact_mod_cast (Nat.totient_le n).trans (Nat.le_succ n))

/-- Dyadic-block bound
$\sum_{p \in \mathcal{P}_n(2^{k+1} n),\, p > 2^k n} 1/p \le \frac{36}{\varphi(n) k}$
for $n, k \ge 1$. -/
theorem sum_inv_primesCongrOne_dyadic_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∑ p ∈ (primesCongrOne n ((2 ^ (k + 1) * n : ℕ) : ℝ)).filter (fun p ↦ 2 ^ k * n < p),
      (1 / (p : ℝ))) ≤ 36 / ((n.totient : ℝ) * (k : ℝ)) := by
  let zk : ℝ := ((2 ^ (k + 1) * n : ℕ) : ℝ)
  let Bk := (primesCongrOne n zk).filter (fun p ↦ 2 ^ k * n < p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have h2k_pos : (0 : ℝ) < ((2 ^ k * n : ℕ) : ℝ) := by positivity
  have hsum_card : (∑ p ∈ Bk, (1 / (p : ℝ))) ≤ (Bk.card : ℝ) * (1 / ((2 ^ k * n : ℕ) : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 1 / ((2 ^ k * n : ℕ) : ℝ)) fun p hp ↦ ?_).trans
      (by simp)
    have hlt : ((2 ^ k * n : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact one_div_le_one_div_of_le h2k_pos hlt.le
  have hcard_le : (Bk.card : ℝ) ≤ (primeCountingMod zk n 1 : ℝ) := by
    rw [primeCountingMod_one_right]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hn_lt_zk : (n : ℝ) < zk := by
    have h4 : 2 ≤ 2 ^ (k + 1) :=
      (pow_one 2).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    dsimp [zk]; exact_mod_cast (by nlinarith : n < 2 ^ (k + 1) * n)
  have hbt := primeCountingMod_le_nine_mul_div hn 1 hn_lt_zk
  have hzk_div : zk / (n : ℝ) = (2 : ℝ) ^ (k + 1) := by
    dsimp [zk]; push_cast; exact mul_div_cancel_right₀ _ hn_pos.ne'
  rw [hzk_div, Real.log_pow] at hbt
  have hlog_ge : (k : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith [Real.half_le_log_two, hk1, hk_pos]
  have hbt' : (Bk.card : ℝ) ≤ 9 * (zk / ((n.totient : ℝ) * ((k : ℝ) / 2))) :=
    hcard_le.trans (hbt.trans (by gcongr))
  refine hsum_card.trans ((mul_le_mul_of_nonneg_right hbt' (by positivity)).trans ?_)
  dsimp [zk]; push_cast; rw [pow_succ]
  field_simp [hn_pos.ne', hk_pos.ne', htot_pos.ne']; norm_num

/-- Explicit Brun–Titchmarsh prime reciprocal sum bound: for $n \ge 1$ and $z > e^e$,
$\sum_{p \in \mathcal{P}_n(z)} \frac{1}{p} \le 109 \frac{\log \log z}{\varphi(n)}$. -/
theorem sum_inv_primesCongrOne_le {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : Real.exp (Real.exp 1) < z) :
    (∑ p ∈ primesCongrOne n z, (1 / (p : ℝ))) ≤
      109 * (Real.log (Real.log z) / (n.totient : ℝ)) := by
  have hll : 1 < Real.log (Real.log z) := Real.one_lt_log_log_of_exp_exp_lt hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [(Finset.sum_filter_add_sum_filter_not (primesCongrOne n z)
    (fun p ↦ p ≤ 2 * n) (fun p ↦ 1 / (p : ℝ))).symm]
  have hA : (∑ p ∈ (primesCongrOne n z).filter (fun p ↦ p ≤ 2 * n), (1 / (p : ℝ))) ≤
      Real.log (Real.log z) / (n.totient : ℝ) :=
    (sum_inv_primesCongrOne_filter_le_two_mul hn z).trans
      (div_le_div_of_nonneg_right hll.le htot_pos.le)
  suffices hB : (∑ p ∈ (primesCongrOne n z).filter (fun p ↦ ¬ p ≤ 2 * n), (1 / (p : ℝ))) ≤
      108 * (Real.log (Real.log z) / (n.totient : ℝ)) by linarith
  by_cases hz2n : z ≤ (2 * n : ℝ)
  · have hemp : (primesCongrOne n z).filter (fun p ↦ ¬ p ≤ 2 * n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp_gt⟩
      have hp_gt' : (2 * n : ℝ) < (p : ℝ) := by exact_mod_cast (not_le.mp hp_gt)
      linarith [(mem_primesCongrOne_iff.mp hpP).2.1]
    rw [hemp, Finset.sum_empty]; positivity
  · have hz2n' : (2 * n : ℝ) < z := not_le.mp hz2n
    have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) Real.half_le_log_two
    have hy2 : 2 < z / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hz2n'
    have hlog_zn_pos : 0 < Real.log (z / (n : ℝ)) :=
      lt_trans hlog2_pos (Real.log_lt_log (by positivity) hy2)
    let K : ℕ := ⌊Real.log (z / (n : ℝ)) / Real.log 2⌋₊
    have hK1 : 1 ≤ K := Nat.le_floor <| by
      rw [Nat.cast_one, le_div_iff₀ hlog2_pos, one_mul]
      exact (Real.log_lt_log (by positivity) hy2).le
    let block (k : ℕ) :=
      (primesCongrOne n ((2 ^ (k + 1) * n : ℕ) : ℝ)).filter (fun p ↦ 2 ^ k * n < p)
    have hdisj : ((Finset.Icc 1 K : Finset ℕ) : Set ℕ).PairwiseDisjoint block := by
      intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hk₁_lt⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hk₂_lt⟩
      have hp₁_le : p ≤ 2 ^ (k₁ + 1) * n := by exact_mod_cast (mem_primesCongrOne_iff.mp hp₁P).2.1
      have hp₂_le : p ≤ 2 ^ (k₂ + 1) * n := by exact_mod_cast (mem_primesCongrOne_iff.mp hp₂P).2.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (k₁ + 1) * n ≤ 2 ^ k₂ * n :=
          Nat.mul_le_mul_right n (Nat.pow_le_pow_right Nat.two_pos hlt)
        omega
      · have : 2 ^ (k₂ + 1) * n ≤ 2 ^ k₁ * n :=
          Nat.mul_le_mul_right n (Nat.pow_le_pow_right Nat.two_pos hgt)
        omega
    have hcov : (primesCongrOne n z).filter (fun p ↦ ¬ p ≤ 2 * n) ⊆
        (Finset.Icc 1 K).biUnion block := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp_gt⟩
      rcases mem_primesCongrOne_iff.mp hpP with ⟨hprime, hpz, hmod⟩
      have hp2n : 2 * n < p := not_le.mp hp_gt
      let q : ℕ := (p - 1) / n
      have hq2 : 2 ≤ q := by
        dsimp [q]; rw [← Nat.mul_div_cancel 2 hn]; exact Nat.div_le_div_right (by omega)
      let k : ℕ := Nat.log 2 q
      have hk1 : 1 ≤ k := (by decide : 1 = Nat.log 2 2).trans_le (Nat.log_mono_right hq2)
      have hpow_lo : 2 ^ k * n < p := by
        have h1 : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
        have h2 : q * n ≤ p - 1 := Nat.div_mul_le_self (p - 1) n
        have h3 : 2 ^ k * n ≤ p - 1 := (Nat.mul_le_mul_right n h1).trans h2; omega
      have hpow_hi : p ≤ 2 ^ (k + 1) * n := by
        have h1 : q + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
        have h2 : p - 1 < (q + 1) * n := by
          have hdiv : n * q + (p - 1) % n = p - 1 := Nat.div_add_mod (p - 1) n
          have hmod_lt : (p - 1) % n < n := Nat.mod_lt (p - 1) hn; nlinarith
        have h3 := lt_of_lt_of_le h2 (Nat.mul_le_mul_right n h1); omega
      have hk_le_K : k ≤ K := by
        refine (Nat.le_floor_iff (div_nonneg hlog_zn_pos.le hlog2_pos.le)).mpr ?_
        rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
        have hpow_z : (2 : ℝ) ^ k < z / (n : ℝ) := by
          rw [lt_div_iff₀ hn_pos]
          have hcast : ((2 ^ k * n : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hpow_lo
          exact (by simpa using hcast : (2 : ℝ) ^ k * (n : ℝ) < (p : ℝ)).trans_le hpz
        exact (Real.log_lt_log (by positivity) hpow_z).le
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le_K⟩,
        Finset.mem_filter.mpr ⟨mem_primesCongrOne_iff.mpr
          ⟨hprime, by exact_mod_cast hpow_hi, hmod⟩, hpow_lo⟩⟩
    have hsum_cov : (∑ p ∈ (primesCongrOne n z).filter (fun p ↦ ¬ p ≤ 2 * n), (1 / (p : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ block k, (1 / (p : ℝ)) := by
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
    have hsum_blocks : (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ block k, (1 / (p : ℝ))) ≤
        (36 / (n.totient : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
      refine (Finset.sum_le_sum fun k hk ↦
        sum_inv_primesCongrOne_dyadic_le hn (Finset.mem_Icc.mp hk).1).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hharm : (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) ≤ 3 * Real.log (Real.log z) := by
      have h1 : (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) ≤ 1 + Real.log (K : ℝ) := by
        have heq : (harmonic K : ℝ) = ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
          simp [harmonic_eq_sum_Icc]
        linarith [harmonic_le_one_add_log K]
      have hz_pos : 0 < z := by linarith [Real.exp_pos (Real.exp 1)]
      have hlogz_pos : 0 < Real.log z := lt_trans (Real.exp_pos 1)
        (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hz)
      have hzn_le_z : z / (n : ℝ) ≤ z := _root_.div_le_self hz_pos.le (by exact_mod_cast hn)
      have hnum : Real.log (z / (n : ℝ)) ≤ Real.log z := Real.log_le_log (by positivity) hzn_le_z
      have hK_le : (K : ℝ) ≤ 2 * Real.log z :=
        ((Nat.floor_le (div_nonneg hlog_zn_pos.le hlog2_pos.le)).trans
          (div_le_div_of_nonneg_right hnum hlog2_pos.le)).trans
          ((div_le_div_of_nonneg_left hlogz_pos.le (by norm_num) Real.half_le_log_two).trans_eq
            (by ring))
      have hlogK : Real.log (K : ℝ) ≤ 1 + Real.log (Real.log z) := by
        calc Real.log (K : ℝ) ≤ Real.log (2 * Real.log z) :=
              Real.log_le_log (by exact_mod_cast hK1) hK_le
          _ = Real.log 2 + Real.log (Real.log z) := Real.log_mul (by norm_num) hlogz_pos.ne'
          _ ≤ 1 + Real.log (Real.log z) := by linarith [Real.log_two_le_one]
      linarith
    exact (hsum_cov.trans hsum_blocks).trans
      ((mul_le_mul_of_nonneg_left hharm (by positivity)).trans_eq (by ring))

/-- Existential Brun–Titchmarsh prime reciprocal sum bound across all $n \ge 1$ and $z > e^e$. -/
theorem exists_sum_inv_primesCongrOne_le :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ z : ℝ, Real.exp (Real.exp 1) < z →
      (∑ p ∈ Nat.primesCongrOne n z, (1 / (p : ℝ))) ≤
        C * (Real.log (Real.log z) / (Nat.totient n : ℝ)) :=
  ⟨109, by norm_num, fun _ hn _ hz ↦ sum_inv_primesCongrOne_le hn hz⟩

end Nat

/-! ### Iterated Carmichael prime-power divisibility classification and Martin–Pomerance bound -/

namespace ArithmeticFunction

private lemma prime_pow_dvd_lcm_iff {q β : ℕ} (hq : q.Prime) {x y : ℕ} :
    q ^ β ∣ Nat.lcm x y ↔ q ^ β ∣ x ∨ q ^ β ∣ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx.trans (Nat.dvd_lcm_left x y))
    (fun hy ↦ hy.trans (Nat.dvd_lcm_right x y))⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl (dvd_zero _)
  rcases eq_or_ne y 0 with rfl | hy
  · exact Or.inr (dvd_zero _)
  have hlcm : Nat.lcm x y ≠ 0 := Nat.lcm_ne_zero hx hy
  rwa [hq.pow_dvd_iff_le_factorization hlcm, Nat.factorization_lcm hx hy, Finsupp.sup_apply,
    le_sup_iff, ← hq.pow_dvd_iff_le_factorization hx, ← hq.pow_dvd_iff_le_factorization hy] at h

private lemma prime_pow_dvd_finset_lcm {α : Type*} {s : Finset α} {f : α → ℕ} {q β : ℕ}
    (hq : q.Prime) (hβ : 1 ≤ β) (hdvd : q ^ β ∣ s.lcm f) :
    ∃ a ∈ s, q ^ β ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le_of_gt (one_lt_pow₀ hq.one_lt (by omega)))
  | insert a t _ ih =>
    rw [Finset.lcm_insert, _root_.lcm_eq_nat_lcm, prime_pow_dvd_lcm_iff hq] at hdvd
    exact hdvd.elim (fun hfa ↦ ⟨a, Finset.mem_insert_self a t, hfa⟩) fun htl ↦
      let ⟨b, hb, hfb⟩ := ih htl; ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

/-- One-step prime-power divisibility classification for `ArithmeticFunction.carmichael`: if
$n \ne 0$, $q$ is prime, $\beta \ge 1$, and $q^\beta \mid \lambda(n)$, then either
$q^{\beta + 1} \mid n$ or some prime factor $p \mid n$ satisfies $q^\beta \mid p - 1$. -/
theorem prime_pow_dvd_carmichael_imp {n q β : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hβ : 1 ≤ β)
    (hdvd : q ^ β ∣ carmichael n) :
    q ^ (β + 1) ∣ n ∨ ∃ p ∈ n.primeFactors, q ^ β ∣ p - 1 := by
  have : NeZero n := ⟨hn⟩
  rw [carmichael_factorization n] at hdvd
  obtain ⟨r, hr_mem, hr_dvd⟩ := prime_pow_dvd_finset_lcm hq hβ hdvd
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  let e : ℕ := n.factorization r
  have he : 1 ≤ e := hr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr_mem)
  have hre : r ^ e ∣ n := Nat.ordProj_dvd n r
  by_cases hr2 : r = 2
  · subst hr2
    have hpow_dvd : ∃ k ≤ e - 1, q ^ β ∣ 2 ^ k :=
      if he2 : e ≤ 2 then ⟨e - 1, le_rfl, carmichael_two_pow_of_le_two he2 ▸ hr_dvd⟩
      else ⟨e - 2, by omega, carmichael_two_pow_of_ne_two (n := e) (by omega) ▸ hr_dvd⟩
    obtain ⟨k, hk, hq2⟩ := hpow_dvd
    have hq_eq : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp
      (hq.dvd_of_dvd_pow ((dvd_pow_self q (by omega)).trans hq2))).resolve_left hq.ne_one
    subst hq_eq
    have hβk : β ≤ k := (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp hq2
    exact Or.inl ((Nat.pow_dvd_pow 2 (by omega : β + 1 ≤ e)).trans hre)
  · rw [carmichael_pow_of_prime_ne_two e hr hr2, Nat.totient_prime_pow hr he] at hr_dvd
    by_cases hqr : q = r
    · subst hqr
      have hcop : q.Coprime (q - 1) := by
        simpa [Nat.sub_add_cancel hq.one_le] using
          (Nat.coprime_self_add_left (m := q - 1) (n := 1)).mpr (Nat.coprime_one_left _)
      have hβe : β ≤ e - 1 := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
        ((hcop.pow_left β).dvd_of_dvd_mul_right hr_dvd)
      exact Or.inl ((Nat.pow_dvd_pow q (by omega : β + 1 ≤ e)).trans hre)
    · exact Or.inr ⟨r, hr_mem,
        (((Nat.coprime_primes hq hr).mpr hqr).pow β (e - 1)).dvd_of_dvd_mul_left hr_dvd⟩

/-- Four-branch two-step prime-power divisibility classification for the iterated Carmichael
function: if $m \ne 0$, $q$ is prime, $\alpha \ge 1$, and $q^\alpha \mid \lambda(\lambda(m))$,
then $q^{\alpha + 2} \mid m$, or $\exists p \mid m$ prime with $q^{\alpha + 1} \mid p - 1$, or
$\exists p \mid m$ prime with $q^\alpha \mid p - 1$ and $p^2 \mid m$, or $\exists r \mid m$,
$p \mid r - 1$ primes with $q^\alpha \mid p - 1$. -/
theorem prime_pow_dvd_carmichael_carmichael_imp {m q α : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hα : 1 ≤ α) (hdvd : q ^ α ∣ carmichael (carmichael m)) :
    q ^ (α + 2) ∣ m ∨
      (∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1) ∨
      (∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m) ∨
      (∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1) := by
  have hc0 : carmichael m ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)).ne'
      (carmichael_dvd_totient m)
  rcases prime_pow_dvd_carmichael_imp hc0 hq hα hdvd with h1 | ⟨p, hp_mem, hqp⟩
  · exact (prime_pow_dvd_carmichael_imp hm hq (by omega : 1 ≤ α + 1) h1).elim Or.inl
      (Or.inr ∘ Or.inl)
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ^ 1 ∣ carmichael m := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
    rcases prime_pow_dvd_carmichael_imp hm hp le_rfl hp_dvd with hp2 | ⟨r, hr_mem, hpr⟩
    · exact Or.inr (Or.inr (Or.inl ⟨p, Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2, hm⟩, hqp, hp2⟩))
    · have hr_gt : 1 < r := (Nat.prime_of_mem_primeFactors hr_mem).one_lt
      exact Or.inr (Or.inr (Or.inr ⟨r, hr_mem, p, Nat.mem_primeFactors.mpr
        ⟨hp, by simpa using hpr, Nat.sub_ne_zero_of_lt hr_gt⟩, hqp⟩))

end ArithmeticFunction

namespace Nat

private lemma half_pow_le_totient_prime_pow {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α) :
    ((q ^ α : ℕ) : ℝ) / 2 ≤ ((q ^ α).totient : ℝ) := by
  rw [Nat.totient_prime_pow hq hα]
  have hq2 := hq.two_le
  have hnat_q : q ^ α ≤ 2 * (q ^ (α - 1) * (q - 1)) := by
    calc q ^ α = q ^ (α - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hα]
      _ ≤ q ^ (α - 1) * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (q ^ (α - 1) * (q - 1)) := by ring
  have hcast : ((q ^ α : ℕ) : ℝ) ≤ ((2 * (q ^ (α - 1) * (q - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat_q
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith

/-- Multiples bound $\#\{m \in [1, \lfloor x \rfloor_+] : d \mid m\} \le x / d$ for $d \ge 1$,
$x \ge 0$. -/
theorem card_filter_dvd_Icc_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card : ℝ) ≤ x / (d : ℝ) := by
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card ≤ ⌊x⌋₊ / d := by
    refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (⌊x⌋₊ / d)) (fun m ↦ m / d)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)).trans (by simp)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hm.2
      refine ⟨Nat.pos_of_ne_zero (fun h0 ↦ ?_), Nat.div_le_div_right hm.1.2⟩
      rw [h0, mul_zero] at hmul; omega
    · simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂; dsimp only at heq
      rw [← Nat.mul_div_cancel' hm₁.2, heq, Nat.mul_div_cancel' hm₂.2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_pos]
  calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card : ℝ) * (d : ℝ)
      ≤ ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) := by gcongr
    _ = (((⌊x⌋₊ / d) * d : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
    _ ≤ x := Nat.floor_le hx

/-- Finite reciprocal-square bound $\sum_{k=1}^N \frac{1}{k^2} \le 2$ for all $N \in \mathbb{N}$. -/
theorem sum_inv_sq_Icc_le_two (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) ^ 2))) ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.Icc 1 m, (1 / ((k : ℝ) ^ 2))) ≤ 2 - 1 / (m : ℝ) := by
    refine Nat.le_induction
      (by simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num) fun m hm ih ↦ ?_
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
      rw [hdiff]; refine one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) ?_
      push_cast; nlinarith
    linarith
  exact (hstrong N (Nat.one_le_iff_ne_zero.mpr hN0)).trans
    (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity])

/-- Upper bound for integers $m \in [1, \lfloor x \rfloor_+]$ divisible by $q^{\alpha + 2}$
($q$ prime, $x > e^e$). -/
theorem card_filter_pow_add_two_dvd_le {q α : ℕ} (hq : q.Prime) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ q ^ (α + 2) ∣ m)).card : ℝ) ≤
      x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hll : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx
  have hqα_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow α q hq.pos
  have hpow_le : ((q ^ α : ℕ) : ℝ) ≤ ((q ^ (α + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hq.pos (by omega)
  exact ((card_filter_dvd_Icc_le (Nat.one_le_pow (α + 2) q hq.pos) hx_pos.le).trans
    (div_le_div_of_nonneg_left hx_pos.le hqα_pos hpow_le)).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hx_pos.le (by nlinarith [hll])) hqα_pos.le)

/-- Upper bound for integers $m \in [1, \lfloor x \rfloor_+]$ having a prime factor $p \mid m$ with
$q^{\alpha + 1} \mid p - 1$ ($q$ prime, $x > e^e$). -/
theorem card_filter_exists_primeFactors_pow_succ_dvd_le {q α : ℕ} (hq : q.Prime) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ ∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1)).card : ℝ) ≤
      109 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hll : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx
  have hqα_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow α q hq.pos
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ ∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1) ⊆
      (primesCongrOne (q ^ (α + 1)) x).biUnion
        (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ∣ m)) := fun m hm ↦ by
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, p, hpm, hqp⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmx⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hpm
    have hp_dvd := Nat.dvd_of_mem_primeFactors hpm
    have hpx : (p : ℝ) ≤ x :=
      (Nat.le_floor_iff hx_pos.le).mp ((Nat.le_of_dvd hm1 hp_dvd).trans hmx)
    exact Finset.mem_biUnion.mpr ⟨p, mem_primesCongrOne_iff.mpr
      ⟨hp_prime, hpx, (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_prime, hqp⟩).modEq⟩,
      Finset.mem_filter.mpr ⟨hmIcc, hp_dvd⟩⟩
  have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1)).card : ℝ) ≤
      x * ∑ p ∈ primesCongrOne (q ^ (α + 1)) x, (1 / (p : ℝ)) := by
    have hnat_r : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ ∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1)).card : ℝ) ≤
        ∑ p ∈ primesCongrOne (q ^ (α + 1)) x,
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ∣ m)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hnat_r.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [← div_eq_mul_one_div]
    exact card_filter_dvd_Icc_le (mem_primesCongrOne_iff.mp hp).1.one_le hx_pos.le
  have hbt := sum_inv_primesCongrOne_le (Nat.one_le_pow (α + 1) q hq.pos) hx
  have htot_ge : ((q ^ α : ℕ) : ℝ) ≤ ((q ^ (α + 1)).totient : ℝ) := by
    rw [Nat.totient_prime_pow hq (Nat.succ_pos α), Nat.succ_sub_one]
    have hq2 := hq.two_le; exact_mod_cast Nat.le_mul_of_pos_right (q ^ α) (by omega)
  calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ ∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1)).card : ℝ)
      ≤ x * (109 * (Real.log (Real.log x) / ((q ^ (α + 1)).totient : ℝ))) :=
        hcard.trans (mul_le_mul_of_nonneg_left hbt hx_pos.le)
    _ = 109 * (x * Real.log (Real.log x) / ((q ^ (α + 1)).totient : ℝ)) := by ring
    _ ≤ 109 * (x * Real.log (Real.log x) / ((q ^ α : ℕ) : ℝ)) := by gcongr
    _ ≤ 109 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith [hll]) hx_pos.le) hqα_pos.le) (by norm_num)

/-- Upper bound for integers $m \in [1, \lfloor x \rfloor_+]$ having a prime factor $p \mid m$ with
$q^\alpha \mid p - 1$ and $p^2 \mid m$ ($q$ prime, $x > e^e$). -/
theorem card_filter_exists_primeFactors_sq_dvd_le {q α : ℕ} (hq : q.Prime) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m)).card : ℝ) ≤
      2 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hll : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx
  have hqα1 : 1 ≤ q ^ α := Nat.one_le_pow α q hq.pos
  have hqα_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := by exact_mod_cast hqα1
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m) ⊆
      (Finset.Icc 1 ⌊x⌋₊).biUnion
        (fun k ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ (k * q ^ α + 1) ^ 2 ∣ m)) := fun m hm ↦ by
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, p, hpm, ⟨k, hk⟩, hp2m⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmx⟩
    have hp2 := (Nat.prime_of_mem_primeFactors hpm).two_le
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega)
    have hp_eq : p = k * q ^ α + 1 := by
      have : p - 1 = k * q ^ α := by rw [hk, mul_comm]
      omega
    have hkx : k ≤ ⌊x⌋₊ := ((by nlinarith [hqα1] : k ≤ p).trans
      (Nat.le_self_pow (by decide) p)).trans ((Nat.le_of_dvd hm1 hp2m).trans hmx)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkx⟩,
      Finset.mem_filter.mpr ⟨hmIcc, hp_eq ▸ hp2m⟩⟩
  have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m)).card : ℝ) ≤
      (x / ((q ^ α : ℕ) : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 / ((k : ℝ) ^ 2)) := by
    have hnat_r : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ ∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m)).card : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ (k * q ^ α + 1) ^ 2 ∣ m)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hnat_r.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    refine (card_filter_dvd_Icc_le (Nat.one_le_pow 2 _ (Nat.succ_pos _)) hx_pos.le).trans ?_
    have hden : ((k : ℝ) * ((q ^ α : ℕ) : ℝ)) ^ 2 ≤ (((k * q ^ α + 1) ^ 2 : ℕ) : ℝ) := by
      have hle : (k * q ^ α) ^ 2 ≤ (k * q ^ α + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
      simpa [Nat.cast_pow, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hle
    exact (div_le_div_of_nonneg_left hx_pos.le (by positivity) hden).trans_eq (by ring)
  have hsq_ge : ((q ^ α : ℕ) : ℝ) ≤ ((q ^ α : ℕ) : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ (q ^ α : ℕ) by exact_mod_cast hqα1]
  calc (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ ∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m)).card : ℝ)
      ≤ (x / ((q ^ α : ℕ) : ℝ) ^ 2) * 2 :=
        hcard.trans (mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two ⌊x⌋₊) (by positivity))
    _ = 2 * (x / ((q ^ α : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ 2 * (x / ((q ^ α : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_pos.le hqα_pos hsq_ge) (by norm_num)
    _ ≤ 2 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hx_pos.le (by nlinarith [hll])) hqα_pos.le) (by norm_num)

/-- Upper bound for integers $m \in [1, \lfloor x \rfloor_+]$ admitting primes $r \mid m$ and
$p \mid r - 1$ with $q^\alpha \mid p - 1$ ($q$ prime, $\alpha \ge 1$, $x > e^e$). -/
theorem card_filter_exists_prime_chain_dvd_le {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1)).card : ℝ) ≤
      47524 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hll_pos : 0 < Real.log (Real.log x) :=
    zero_lt_one.trans (Real.one_lt_log_log_of_exp_exp_lt hx)
  have hqα1 : 1 ≤ q ^ α := Nat.one_le_pow α q hq.pos
  have hqα_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := by exact_mod_cast hqα1
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1) ⊆
      (primesCongrOne (q ^ α) x).biUnion (fun p ↦
        (primesCongrOne p x).biUnion (fun r ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ r ∣ m))) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, r, hrm, p, hpr_mem, hqp⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmx⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hpr_mem
    have hr_prime := Nat.prime_of_mem_primeFactors hrm
    have hr_dvd := Nat.dvd_of_mem_primeFactors hrm
    have hrx : (r : ℝ) ≤ x :=
      (Nat.le_floor_iff hx_pos.le).mp ((Nat.le_of_dvd hm1 hr_dvd).trans hmx)
    have hr_congr := isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr
      ⟨hr_prime, Nat.dvd_of_mem_primeFactors hpr_mem⟩
    have hp_lt_r : (p : ℝ) < (r : ℝ) := by exact_mod_cast hr_congr.lt
    have hp_congr := isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_prime, hqp⟩
    exact Finset.mem_biUnion.mpr ⟨p,
      mem_primesCongrOne_iff.mpr ⟨hp_prime, hp_lt_r.le.trans hrx, hp_congr.modEq⟩,
      Finset.mem_biUnion.mpr ⟨r, mem_primesCongrOne_iff.mpr ⟨hr_prime, hrx, hr_congr.modEq⟩,
        Finset.mem_filter.mpr ⟨hmIcc, hr_dvd⟩⟩⟩
  have hdouble : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ ∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1)).card : ℝ) ≤
      ∑ p ∈ primesCongrOne (q ^ α) x, ∑ r ∈ primesCongrOne p x, (x / (r : ℝ)) := by
    have hnat_r : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ ∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1)).card : ℝ) ≤
        ∑ p ∈ primesCongrOne (q ^ α) x, ∑ r ∈ primesCongrOne p x,
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ r ∣ m)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    exact hnat_r.trans (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ hr ↦
      card_filter_dvd_Icc_le (mem_primesCongrOne_iff.mp hr).1.one_le hx_pos.le)
  have hinner : ∀ p ∈ primesCongrOne (q ^ α) x,
      (∑ r ∈ primesCongrOne p x, (x / (r : ℝ))) ≤
        (218 * x * Real.log (Real.log x)) * (1 / (p : ℝ)) := fun p hp ↦ by
    have hp_prime := (mem_primesCongrOne_iff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hrew : (∑ r ∈ primesCongrOne p x, (x / (r : ℝ))) =
        x * ∑ r ∈ primesCongrOne p x, (1 / (r : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_one_div x _
    rw [hrew]
    have hbt_r := sum_inv_primesCongrOne_le hp_prime.one_le hx
    have htot_p : (p : ℝ) / 2 ≤ (p.totient : ℝ) := by
      simpa using half_pow_le_totient_prime_pow hp_prime le_rfl
    calc x * ∑ r ∈ primesCongrOne p x, (1 / (r : ℝ))
        ≤ x * (109 * (Real.log (Real.log x) / (p.totient : ℝ))) :=
          mul_le_mul_of_nonneg_left hbt_r hx_pos.le
      _ ≤ x * (109 * (Real.log (Real.log x) / ((p : ℝ) / 2))) := by gcongr
      _ = (218 * x * Real.log (Real.log x)) * (1 / (p : ℝ)) := by field_simp [hp_pos.ne']; ring
  have htot_qα := half_pow_le_totient_prime_pow hq hα
  have hbt_p := sum_inv_primesCongrOne_le hqα1 hx
  calc (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ ∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1)).card : ℝ)
      ≤ ∑ p ∈ primesCongrOne (q ^ α) x, ((218 * x * Real.log (Real.log x)) * (1 / (p : ℝ))) :=
        hdouble.trans (Finset.sum_le_sum hinner)
    _ = (218 * x * Real.log (Real.log x)) * ∑ p ∈ primesCongrOne (q ^ α) x, (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (218 * x * Real.log (Real.log x)) *
          (109 * (Real.log (Real.log x) / ((q ^ α).totient : ℝ))) :=
        mul_le_mul_of_nonneg_left hbt_p (by positivity)
    _ ≤ (218 * x * Real.log (Real.log x)) *
          (109 * (Real.log (Real.log x) / (((q ^ α : ℕ) : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    _ = 47524 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) := by
        field_simp [hqα_pos.ne']; ring

/-- Explicit Martin–Pomerance upper bound for iterated Carmichael prime-power divisibility: for
every prime $q$, exponent $\alpha \in \mathbb{N}$, and real cutoff $x > e^e$,
$\#\{1 \le m \le \lfloor x \rfloor_+ : q^\alpha \mid \lambda(\lambda(m))\} \le
47636 \frac{x (\log \log x)^2}{q^\alpha}$. -/
theorem card_filter_pow_dvd_carmichael_carmichael_le {q α : ℕ} (hq : q.Prime)
    {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ q ^ α ∣ ArithmeticFunction.carmichael (ArithmeticFunction.carmichael m))).card :
        ℝ) ≤
      47636 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [pow_zero, Nat.cast_one, div_one]
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
    have hll : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx
    have hcard_r : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ 1 ∣ ArithmeticFunction.carmichael (ArithmeticFunction.carmichael m))).card : ℝ) ≤
          (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hcard := hcard_r.trans (Nat.floor_le hx_pos.le)
    have hx_le : x ≤ x * (Real.log (Real.log x)) ^ 2 :=
      le_mul_of_one_le_right hx_pos.le (by nlinarith [hll])
    linarith
  have hα : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hα0
  let S₁ := (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ q ^ (α + 2) ∣ m)
  let S₂ := (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ ∃ p ∈ m.primeFactors, q ^ (α + 1) ∣ p - 1)
  let S₃ := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun m ↦ ∃ p ∈ m.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ m)
  let S₄ := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun m ↦ ∃ r ∈ m.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1)
  have hcov : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ q ^ α ∣ ArithmeticFunction.carmichael (ArithmeticFunction.carmichael m)) ⊆
      S₁ ∪ S₂ ∪ S₃ ∪ S₄ := fun m hm ↦ by
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hdvd⟩
    have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hmIcc).1
    rcases ArithmeticFunction.prime_pow_dvd_carmichael_carmichael_imp hm0 hq hα hdvd with
      h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hmIcc, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hmIcc, h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hmIcc, h3⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmIcc, h4⟩)
  have hunion : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun m ↦ q ^ α ∣ ArithmeticFunction.carmichael (ArithmeticFunction.carmichael m))).card :
        ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) + (S₄.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hb1 := card_filter_pow_add_two_dvd_le (α := α) hq hx
  have hb2 := card_filter_exists_primeFactors_pow_succ_dvd_le (α := α) hq hx
  have hb3 := card_filter_exists_primeFactors_sq_dvd_le (α := α) hq hx
  have hb4 : (S₄.card : ℝ) ≤ 47524 * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) := by
    simpa [S₄] using card_filter_exists_prime_chain_dvd_le hq hα hx
  linarith

/-- Existential Martin–Pomerance iterated Carmichael divisibility bound across all primes $q$,
exponents $\alpha \in \mathbb{N}$, and cutoffs $x > e^e$. -/
theorem exists_card_filter_pow_dvd_carmichael_carmichael_le :
    ∃ C > 0, ∀ (q α : ℕ), q.Prime → ∀ x : ℝ, Real.exp (Real.exp 1) < x →
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun m ↦ q ^ α ∣ ArithmeticFunction.carmichael (ArithmeticFunction.carmichael m))).card :
          ℝ) ≤ C * (x * (Real.log (Real.log x)) ^ 2 / ((q ^ α : ℕ) : ℝ)) :=
  ⟨47636, by norm_num, fun _ _ hq _ hx ↦ card_filter_pow_dvd_carmichael_carmichael_le hq hx⟩

end Nat
