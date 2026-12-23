module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.Sieve.BombieriVinogradov
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import PaperLib.NumberTheory.Sieve.LinearFormSieve
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Prime-Modulus Progression Equidistribution and Shifted Mertens Sums

Unconditional prime-modulus Bombieri–Vinogradov theorems for unweighted prime progression counts
$\pi(x; p, a)$ via discrete Abel summation from $\vartheta(x; p, a)$, its $1/p$-weighted dyadic
variant, short-range Brun–Titchmarsh bounds, explicit Mertens and shifted Mertens prime-reciprocal
bounds, and the full-range Siegel–Walfisz-free asymptotic
$\sum_{p \le Q} \pi(x; p, a_p) = \pi(x)\log\log Q + O(x(\log\log\log x + 1)/\log x)$ across
$(\log x)^B \le Q \le \sqrt{x} / (\log x)^B$.

## Main declarations

- `Nat.maxPrimeCountingModError`: maximum coprime residue-class error $E_\pi(x; q)$ for
  `Nat.primeCountingMod` relative to `Nat.primeCounting ⌊x⌋₊ / q.totient`.
- `Nat.sum_prime_Ioc_maxPrimeCountingModError_le`,
  `Nat.sum_prime_Ioc_maxPrimeCountingModError_div_le`: prime-modulus Bombieri–Vinogradov and
  $1/p$-weighted dyadic error bounds for `Nat.maxPrimeCountingModError`.
- `Nat.exists_abs_sum_prime_window_primeCountingMod_sub_le`,
  `Nat.exists_abs_sum_prime_window_primeCountingMod_div_sub_le`: middle-range polylogarithmic
  window asymptotics.
- `EulerProduct.abs_meisselMertensConstant_le_one`,
  `Nat.abs_sum_primesLE_one_div_sub_log_log_le`,
  `Nat.sum_primesLE_primeCountingMod_le_of_le_sqrt`,
  `Nat.abs_sum_primesLE_one_div_pred_sub_log_log_le`: explicit Meissel–Mertens bound, explicit
  Mertens second bound ($\le 23$ for $Q \ge 2$), short-range Brun–Titchmarsh bound, and shifted
  Mertens bound ($\le 24$ for $Q \ge 2$).
- `Nat.exists_abs_sum_primesLE_primeCountingMod_sub_mul_log_log_le`: full-range unconditional
  Siegel–Walfisz-free progression sum asymptotic.
-/

public section

open Finset Chebyshev LargeSieve

/-! ### Maximum prime-counting progression error and discrete Abel summation -/

/-- Maximum progression equidistribution error $E_\pi(x; q)$ for `Nat.primeCountingMod` over
reduced residue classes $0 \le a < q$ relative to $\pi(\lfloor x \rfloor_+) / \varphi(q)$. -/
noncomputable def Nat.maxPrimeCountingModError (x : ℝ) (q : ℕ) : ℝ :=
  ((((range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal |(Nat.primeCountingMod x q a : ℝ) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient| : NNReal) : ℝ)

/-- Definitional equation for `Nat.maxPrimeCountingModError`. -/
theorem Nat.maxPrimeCountingModError_def (x : ℝ) (q : ℕ) :
    Nat.maxPrimeCountingModError x q =
      ((((range q).filter (·.Coprime q)).sup fun a : ℕ ↦
        Real.toNNReal |(Nat.primeCountingMod x q a : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient| : NNReal) : ℝ) := by rfl

/-- At modulus $q = 0$, `Nat.maxPrimeCountingModError x 0` vanishes. -/
@[simp, grind =]
theorem Nat.maxPrimeCountingModError_zero_right (x : ℝ) :
    Nat.maxPrimeCountingModError x 0 = 0 := by simp [Nat.maxPrimeCountingModError_def]

/-- Nonnegativity of `Nat.maxPrimeCountingModError`. -/
@[simp]
theorem Nat.maxPrimeCountingModError_nonneg (x : ℝ) (q : ℕ) :
    0 ≤ Nat.maxPrimeCountingModError x q := by
  rw [Nat.maxPrimeCountingModError_def]; exact NNReal.coe_nonneg _

/-- Chebyshev upper bound $\pi(\lfloor x \rfloor_+) \le 8 x / \log x$ for $x \ge 4$. -/
theorem Nat.primeCounting_floor_le_mul_div_log {x : ℝ} (hx : 4 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 8 * x / Real.log x := by
  have hx1 : 1 < x := by linarith
  have hbt := Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log le_rfl 0 hx1
  rw [Nat.totient_one, Nat.cast_one] at hbt
  suffices hcard : Nat.primeCounting ⌊x⌋₊ ≤ Int.linearFormsPrimeCount 1 (fun _ ↦ 1) (fun _ ↦ 0) x by
    exact (Nat.cast_le.mpr hcard).trans (hbt.trans_eq (by ring))
  rw [Int.linearFormsPrimeCount_def, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero]
  exact Finset.card_le_card fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hI, hpr⟩; rcases mem_Ioc.mp hI with ⟨hp0, hpx⟩
    rw [Int.mem_linearFormsPrimeFinset_iff]; exact ⟨⟨hp0, hpx⟩, fun _ ↦ ⟨p, hpr, by simp⟩⟩

/-- Residue congruence invariance of `Nat.primeCountingMod`. -/
theorem Nat.primeCountingMod_congr (x : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    Nat.primeCountingMod x q a = Nat.primeCountingMod x q b := by
  rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def]; congr 1; ext p; simp only [mem_filter]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hab⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hab.symm⟩⟩

/-- Pointwise progression error bound for `Nat.primeCountingMod` when $q \ge 1$ and $a$ is coprime
to $q$ in $\mathbb{Z}$. -/
theorem Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError (x : ℝ) {q : ℕ}
    (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |(Nat.primeCountingMod x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient| ≤
      Nat.maxPrimeCountingModError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← Nat.primeCountingMod_congr x q hr_mod, Nat.maxPrimeCountingModError_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal
      |(Nat.primeCountingMod x q b : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient|) hr_mem)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Upper-bound criterion for `Nat.maxPrimeCountingModError`. -/
theorem Nat.maxPrimeCountingModError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (range q).filter (·.Coprime q),
      |(Nat.primeCountingMod x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient| ≤ B) :
    Nat.maxPrimeCountingModError x q ≤ B := by
  rw [Nat.maxPrimeCountingModError_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (h a ha)

/-- Discrete Abel summation bound from `Chebyshev.maxThetaModError` to
`Nat.maxPrimeCountingModError` for $x \ge 2$. -/
theorem Nat.maxPrimeCountingModError_le_thetaModError_abel {x : ℝ} (hx : 2 ≤ x) (q : ℕ) :
    Nat.maxPrimeCountingModError x q ≤
      maxThetaModError (⌊x⌋₊ : ℝ) q * (Real.log ⌊x⌋₊)⁻¹ +
        ∑ k ∈ Ico 2 ⌊x⌋₊, maxThetaModError (k : ℝ) q *
          ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
  let N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hB_nn : 0 ≤ maxThetaModError (N : ℝ) q * (Real.log N)⁻¹ +
      ∑ k ∈ Ico 2 N, maxThetaModError (k : ℝ) q *
        ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
    refine add_nonneg (mul_nonneg (maxThetaModError_nonneg _ _) (by positivity))
      (Finset.sum_nonneg fun k hk ↦ mul_nonneg (maxThetaModError_nonneg _ _) ?_)
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    exact sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
      (by exact_mod_cast Nat.le_succ k)))
  refine Nat.maxPrimeCountingModError_le hB_nn fun a ha ↦ ?_
  have hq1 : 1 ≤ q := by have := mem_range.mp (mem_filter.mp ha).1; omega
  have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (mem_filter.mp ha).2.isCoprime
  let Δ (k : ℕ) : ℝ := thetaIntMod (k : ℝ) q a - Chebyshev.theta (k : ℝ) / q.totient
  have hΔ1 : Δ 1 = 0 := by
    dsimp [Δ]; rw [thetaIntMod_def, Chebyshev.theta_eq_sum_Icc, Nat.cast_one, Nat.floor_one]
    have hemp1 : (Icc 0 1).filter Nat.Prime = ∅ := by decide
    have hemp2 : (Ioc 0 1).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q]) = ∅ := by
      ext p; simp only [mem_filter, mem_Ioc, notMem_empty, iff_false, not_and]
      rintro ⟨_, hp1⟩ hpr _; exact absurd hpr.two_le (by omega)
    rw [hemp1, hemp2]; simp
  let c (n : ℕ) : ℝ :=
    (if n.Prime ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD q] then (1 : ℝ) else 0) -
      (if n.Prime then (1 : ℝ) else 0) / q.totient
  have hc_step : ∀ n : ℕ, 2 ≤ n → c n = (Δ n - Δ (n - 1)) * (Real.log n)⁻¹ := fun n hn ↦ by
    have hθ_step : Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
        if n.Prime then Real.log n else 0 := by
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
        Nat.floor_natCast]
      have hsp : Icc 0 n = Icc 0 (n - 1) ∪ {n} := by
        ext m; simp only [mem_Icc, mem_union, mem_singleton]; omega
      rw [hsp, filter_union, sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        have := (mem_Icc.mp (mem_filter.mp h1).1).2
        have := mem_singleton.mp (mem_filter.mp h2).1; omega)]
      by_cases hpr : n.Prime <;> simp [filter_singleton, hpr]
    have hθm_step : thetaIntMod (n : ℝ) q a - thetaIntMod ((n - 1 : ℕ) : ℝ) q a =
        if n.Prime ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD q] then Real.log n else 0 := by
      rw [thetaIntMod_def, thetaIntMod_def, Nat.floor_natCast, Nat.floor_natCast]
      have hsp : Ioc 0 n = Ioc 0 (n - 1) ∪ {n} := by
        ext m; simp only [mem_Ioc, mem_union, mem_singleton]; omega
      rw [hsp, filter_union, sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        have := (mem_Ioc.mp (mem_filter.mp h1).1).2
        have := mem_singleton.mp (mem_filter.mp h2).1; omega)]
      simp only [filter_singleton]; split_ifs <;> simp
    have hΔ_diff : Δ n - Δ (n - 1) =
        (if n.Prime ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD q] then Real.log n else 0) -
          (if n.Prime then Real.log n else 0) / q.totient := by
      rw [← hθm_step, ← hθ_step]; dsimp [Δ]; ring
    have hln_ne : Real.log n ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [hΔ_diff]; dsimp [c]
    by_cases hpr : n.Prime
    · by_cases hmod : (n : ℤ) ≡ (a : ℤ) [ZMOD q] <;> simp only [hpr, hmod, and_self, and_false,
        ↓reduceIte, zero_sub] <;> field_simp
    · simp [hpr]
  have hpi_eq : (Nat.primeCountingMod x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient =
      ∑ n ∈ Icc 2 N, c n := by
    rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one]
    dsimp [c]; rw [sum_sub_distrib, ← sum_div]
    have hdom1 : (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q]) =
        (Icc 2 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q]) := by
      ext p; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨_, hpN⟩, hpr, hm⟩ ↦ ⟨⟨hpr.two_le, hpN⟩, hpr, hm⟩,
        fun ⟨⟨hp2, hpN⟩, hpr, hm⟩ ↦ ⟨⟨by omega, hpN⟩, hpr, hm⟩⟩
    have hdom2 : (Icc 1 N).filter Nat.Prime = (Icc 2 N).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨_, hpN⟩, hpr⟩ ↦ ⟨⟨hpr.two_le, hpN⟩, hpr⟩,
        fun ⟨⟨hp2, hpN⟩, hpr⟩ ↦ ⟨⟨by omega, hpN⟩, hpr⟩⟩
    rw [hdom1, hdom2, ← sum_filter, ← sum_filter]; simp
  have habel : ∀ K : ℕ, 2 ≤ K →
      (∑ n ∈ Icc 2 K, c n) =
        Δ K * (Real.log K)⁻¹ +
          ∑ k ∈ Ico 2 K, Δ k * ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Ico_self, sum_empty, add_zero]
      rw [hc_step 2 le_rfl]; simp [hΔ1]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), ih, Finset.sum_Ico_succ_top hk,
        hc_step (k + 1) (by omega), Nat.add_sub_cancel]; ring
  rw [hpi_eq, habel N hN2]
  have hΔ_le : ∀ k : ℕ, |Δ k| ≤ maxThetaModError (k : ℝ) q := fun k ↦
    abs_thetaIntMod_sub_le_maxThetaModError (k : ℝ) hq1 ha_cop
  calc |Δ N * (Real.log N)⁻¹ +
        ∑ k ∈ Ico 2 N, Δ k * ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)|
      ≤ |Δ N * (Real.log N)⁻¹| +
          ∑ k ∈ Ico 2 N, |Δ k * ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)| :=
        (abs_add_le _ _).trans (_root_.add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ maxThetaModError (N : ℝ) q * (Real.log N)⁻¹ +
          ∑ k ∈ Ico 2 N, maxThetaModError (k : ℝ) q *
            ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
        refine _root_.add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hlogN_pos)]
          exact mul_le_mul_of_nonneg_right (hΔ_le N) (by positivity)
        · have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hd_nn : 0 ≤ (Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ :=
            sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
              (by exact_mod_cast Nat.le_succ k)))
          rw [abs_mul, abs_of_nonneg hd_nn]
          exact mul_le_mul_of_nonneg_right (hΔ_le k) hd_nn

/-- Elementary progression cardinality bound on $(0, k]$: at most $\lfloor k / p \rfloor + 1$
elements are congruent to $a$ modulo $p \ge 1$. -/
theorem Nat.card_Ioc_filter_modEq_le {k p : ℕ} (hp : 1 ≤ p) (a : ℤ) :
    ((Ioc 0 k).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD p])).card ≤ k / p + 1 := by
  rw [← card_range (k / p + 1)]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n - 1) / p) ?_ ?_
  · intro n hn
    rcases mem_Ioc.mp (mem_filter.mp hn).1 with ⟨_, hnk⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro n₁ hn₁ n₂ hn₂ hdiv
    rcases mem_filter.mp hn₁ with ⟨hI1, hm1⟩; rcases mem_filter.mp hn₂ with ⟨hI2, hm2⟩
    have hn1_pos : 1 ≤ n₁ := (mem_Ioc.mp hI1).1; have hn2_pos : 1 ≤ n₂ := (mem_Ioc.mp hI2).1
    rcases Int.ModEq.dvd (hm2.trans hm1.symm) with ⟨c, hc⟩
    have hlt_p : |(n₁ : ℤ) - (n₂ : ℤ)| < p := by
      dsimp at hdiv; let q_div : ℕ := (n₂ - 1) / p
      have hq1 : p * q_div + (n₁ - 1) % p = n₁ - 1 := by
        dsimp only [q_div]; rw [← hdiv]; exact Nat.div_add_mod _ _
      have hq2 : p * q_div + (n₂ - 1) % p = n₂ - 1 := Nat.div_add_mod _ _
      have hr1 := Nat.mod_lt (n₁ - 1) hp; have hr2 := Nat.mod_lt (n₂ - 1) hp
      rw [abs_lt]; omega
    have hc0 : c = 0 := by
      by_contra hc_ne
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc_ne
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp
      have hge : (p : ℤ) ≤ |(n₁ : ℤ) - (n₂ : ℤ)| := by
        rw [hc, abs_mul, abs_of_pos hp_pos]; nlinarith
      linarith
    subst hc0; simp only [mul_zero] at hc; omega

/-- Trivial progression bound $E_\vartheta(k; p) \le 2 \sqrt{k} \log k$ for primes $p > \sqrt{k}$
with $k \ge 2$. -/
theorem Chebyshev.maxThetaModError_le_of_gt_sqrt {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hgt : Real.sqrt k < (p : ℝ)) :
    maxThetaModError (k : ℝ) p ≤ 2 * Real.sqrt k * Real.log k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog_nn : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hsqrt_ge1 : 1 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) hk_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ k)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hkp : (k : ℝ) / p ≤ Real.sqrt k := by
    rw [div_le_iff₀ hp_pos]
    calc (k : ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk_pos.le).symm
      _ ≤ Real.sqrt k * p := mul_le_mul_of_nonneg_left hgt.le (Real.sqrt_nonneg k)
  refine maxThetaModError_le (by positivity) fun a _ ↦ ?_
  have h1_nn : 0 ≤ thetaIntMod (k : ℝ) p a := by
    rw [thetaIntMod_def]; exact Finset.sum_nonneg fun q _ ↦ Real.log_natCast_nonneg q
  have h2_nn : 0 ≤ Chebyshev.theta (k : ℝ) / p.totient :=
    div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg _)
  have h1_le : thetaIntMod (k : ℝ) p a ≤ 2 * Real.sqrt k * Real.log k := by
    rw [thetaIntMod_def, Nat.floor_natCast]
    have hsub : (Ioc 0 k).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ (a : ℤ) [ZMOD p]) ⊆
        (Ioc 0 k).filter (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD p]) :=
      fun q hq ↦ mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
    calc (∑ q ∈ (Ioc 0 k).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ (a : ℤ) [ZMOD p]), Real.log q)
        ≤ ∑ _q ∈ (Ioc 0 k).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ (a : ℤ) [ZMOD p]),
            Real.log k := Finset.sum_le_sum fun q hq ↦ by
          rcases mem_Ioc.mp (mem_filter.mp hq).1 with ⟨hq0, hqk⟩
          exact Real.log_le_log (by exact_mod_cast hq0) (by exact_mod_cast hqk)
      _ = (((Ioc 0 k).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ (a : ℤ) [ZMOD p])).card : ℝ) *
            Real.log k := by simp
      _ ≤ (((k / p + 1 : ℕ) : ℝ)) * Real.log k := by
          have hc := (Finset.card_le_card hsub).trans (Nat.card_Ioc_filter_modEq_le hp.one_lt.le a)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog_nn
      _ ≤ 2 * Real.sqrt k * Real.log k := by
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          have hdiv : ((k / p : ℕ) : ℝ) ≤ (k : ℝ) / p := Nat.cast_div_le
          push_cast; linarith
  have h2_le : Chebyshev.theta (k : ℝ) / p.totient ≤ 2 * Real.sqrt k * Real.log k := by
    have hθ_le : Chebyshev.theta (k : ℝ) ≤ (k : ℝ) * Real.log k := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      have hsub_k : (Icc 0 k).filter Nat.Prime ⊆ Ioc 0 k := fun q hq ↦
        mem_Ioc.mpr ⟨(mem_filter.mp hq).2.pos, (mem_Icc.mp (mem_filter.mp hq).1).2⟩
      calc (∑ q ∈ (Icc 0 k).filter Nat.Prime, Real.log q)
          ≤ ∑ _q ∈ Ioc 0 k, Real.log k :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_k
              fun q _ _ ↦ Real.log_natCast_nonneg q).trans (Finset.sum_le_sum fun q hq ↦ by
                rcases mem_Ioc.mp hq with ⟨hq0, hqk⟩
                exact Real.log_le_log (by exact_mod_cast hq0) (by exact_mod_cast hqk))
        _ = (k : ℝ) * Real.log k := by simp
    have htot_ge : (p : ℝ) / 2 ≤ p.totient := by
      rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
    calc Chebyshev.theta (k : ℝ) / p.totient
        ≤ ((k : ℝ) * Real.log k) / ((p : ℝ) / 2) :=
          div_le_div₀ (by positivity) hθ_le (by positivity) htot_ge
      _ = (2 * ((k : ℝ) / p)) * Real.log k := by ring
      _ ≤ 2 * Real.sqrt k * Real.log k := by
          linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * ((k : ℝ) / p) ≤ 2 * Real.sqrt k)
            hlog_nn]
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### Prime-modulus Bombieri–Vinogradov for prime counts and $1/p$-weighted errors -/

private lemma sum_subset_gt_sqrt_maxThetaModError_le {x : ℝ} {P₀ Q₀ k : ℕ} (hk2 : 2 ≤ k)
    (hk_x : (k : ℝ) ≤ x) (hlog_7 : Real.log k ≤ (Real.log x) ^ 7)
    {S : Finset ℕ} (hS : S ⊆ (Ioc P₀ Q₀).filter Nat.Prime) (hgt : ∀ p ∈ S, Real.sqrt k < p) :
    (∑ p ∈ S, maxThetaModError (k : ℝ) p) ≤ 2 * (Q₀ : ℝ) * Real.sqrt x * (Real.log x) ^ 7 := by
  have hcard_Q : (((Ioc P₀ Q₀).filter Nat.Prime).card : ℝ) ≤ Q₀ := by
    exact_mod_cast (Finset.card_le_card ((filter_subset _ _).trans
      (Ioc_subset_Ioc_left (Nat.zero_le P₀)))).trans_eq (by simp)
  calc (∑ p ∈ S, maxThetaModError (k : ℝ) p)
      ≤ ∑ _p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (2 * Real.sqrt k * Real.log k) :=
        (Finset.sum_le_sum fun p hp ↦ maxThetaModError_le_of_gt_sqrt hk2
          (mem_filter.mp (hS hp)).2 (hgt p hp)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity)
    _ ≤ (Q₀ : ℝ) * (2 * Real.sqrt k * Real.log k) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_Q (by positivity)
    _ ≤ 2 * (Q₀ : ℝ) * Real.sqrt x * (Real.log x) ^ 7 := by
        have hprod := mul_le_mul (Real.sqrt_le_sqrt hk_x) hlog_7
          (Real.log_natCast_nonneg k) (Real.sqrt_nonneg x)
        linarith only [mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * Q₀)]

/-- Explicit unconditional prime-modulus Bombieri–Vinogradov mean-value bound for
`Nat.maxPrimeCountingModError` over $(P_0, Q_0]$. -/
theorem Nat.sum_prime_Ioc_maxPrimeCountingModError_le {x : ℝ} (hx : 3 ≤ x)
    {P₀ : ℕ} (hP₀ : 1 ≤ P₀) (Q₀ : ℕ) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, Nat.maxPrimeCountingModError x p) ≤
      (2 : ℝ) ^ 22 * (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) * (Real.log x) ^ 7 := by
  let N : ℕ := ⌊x⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  let M_rhs : ℝ := ((2 : ℝ) ^ 20 + 6) *
    (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) * (Real.log x) ^ 7
  have htheta_k : ∀ k : ℕ, 2 ≤ k → k ≤ N →
      (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxThetaModError (k : ℝ) p) ≤ M_rhs := by
    intro k hk2 hkN
    have hk_x : (k : ℝ) ≤ x := (Nat.cast_le.mpr hkN).trans hNx
    have hlogk_x : Real.log k ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hk_x
    have hlog_7 : Real.log k ≤ (Real.log x) ^ 7 := hlogk_x.trans (le_self_pow₀ hlog1 (by decide))
    have hnn_extra : 0 ≤ (x / P₀ + x ^ (19 / 20 : ℝ)) * (Real.log x) ^ 7 := by positivity
    by_cases hk3 : 3 ≤ k
    · let Q_k : ℕ := min Q₀ ⌊Real.sqrt k⌋₊
      have hQk_sqrt : (Q_k : ℝ) ≤ Real.sqrt k :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.sqrt_nonneg k))
      have hsp : (Ioc P₀ Q₀).filter Nat.Prime ⊆
          (Ioc P₀ Q_k).filter Nat.Prime ∪
            ((Ioc P₀ Q₀).filter Nat.Prime).filter (fun p ↦ ⌊Real.sqrt k⌋₊ < p) := fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hI, hpr⟩; rcases mem_Ioc.mp hI with ⟨hp1, hp2⟩
        exact if hp_fl : p ≤ ⌊Real.sqrt k⌋₊ then
          mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp1, le_min hp2 hp_fl⟩, hpr⟩))
        else mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, not_le.mp hp_fl⟩))
      have hpart1 : (∑ p ∈ (Ioc P₀ Q_k).filter Nat.Prime, maxThetaModError (k : ℝ) p) ≤
          ((2 : ℝ) ^ 20 + 4) * (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) *
            (Real.log x) ^ 7 := by
        refine (sum_prime_Ioc_maxThetaModError_le (x := (k : ℝ))
          (by exact_mod_cast hk3) hP₀ hQk_sqrt).trans ?_
        have hterm_le : (k : ℝ) / P₀ + (k : ℝ) ^ (19 / 20 : ℝ) + Q_k * Real.sqrt k ≤
            x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x := by
          have h1 : (k : ℝ) / P₀ ≤ x / P₀ := div_le_div_of_nonneg_right hk_x (Nat.cast_nonneg _)
          have h2 : (k : ℝ) ^ (19 / 20 : ℝ) ≤ x ^ (19 / 20 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) hk_x (by positivity)
          have h3 : (Q_k : ℝ) * Real.sqrt k ≤ (Q₀ : ℝ) * Real.sqrt x :=
            mul_le_mul (by exact_mod_cast min_le_left _ _) (Real.sqrt_le_sqrt hk_x)
              (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
          linarith only [h1, h2, h3]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hterm_le (by positivity))
          (pow_le_pow_left₀ (Real.log_natCast_nonneg k) hlogk_x 7)
          (pow_nonneg (Real.log_natCast_nonneg k) 7) (by positivity)
      have hpart2 := sum_subset_gt_sqrt_maxThetaModError_le hk2 hk_x hlog_7
        (filter_subset (fun p ↦ ⌊Real.sqrt k⌋₊ < p) ((Ioc P₀ Q₀).filter Nat.Prime))
        fun p hp ↦ (Nat.lt_floor_add_one (Real.sqrt k)).trans_le
          (by exact_mod_cast (mem_filter.mp hp).2)
      have hdisj : Disjoint ((Ioc P₀ Q_k).filter Nat.Prime)
          (((Ioc P₀ Q₀).filter Nat.Prime).filter (fun p ↦ ⌊Real.sqrt k⌋₊ < p)) :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          have := (mem_Ioc.mp (mem_filter.mp h1).1).2.trans (min_le_right _ _)
          have := (mem_filter.mp h2).2; omega
      refine ((Finset.sum_le_sum_of_subset_of_nonneg hsp
        fun p _ _ ↦ maxThetaModError_nonneg _ p).trans_eq (Finset.sum_union hdisj)).trans ?_
      dsimp [M_rhs]; linarith only [hnn_extra, _root_.add_le_add hpart1 hpart2]
    · have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have h2_bd := sum_subset_gt_sqrt_maxThetaModError_le hk2 hk_x hlog_7
        (Subset.refl ((Ioc P₀ Q₀).filter Nat.Prime)) fun p hp ↦ by
          have h1 : Real.sqrt (2 : ℕ) < 2 := by
            rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
          exact h1.trans_le (by exact_mod_cast (mem_filter.mp hp).2.two_le)
      refine h2_bd.trans ?_; dsimp [M_rhs]
      linarith only [hnn_extra, show 0 ≤ (Q₀ : ℝ) * Real.sqrt x * (Real.log x) ^ 7 by positivity]
  have htele_wt : (Real.log N)⁻¹ +
      (∑ k ∈ Ico 2 N, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) = (Real.log 2)⁻¹ := by
    have ht : ∀ K : ℕ, 2 ≤ K →
        (Real.log K)⁻¹ + (∑ k ∈ Ico 2 K, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) =
          (Real.log 2)⁻¹ := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ← ih]; ring
    exact ht N (by omega)
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) Real.half_le_log_two) (by norm_num)]
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le Real.half_le_log_two
  calc (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, Nat.maxPrimeCountingModError x p)
      ≤ ∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime,
          (maxThetaModError (N : ℝ) p * (Real.log N)⁻¹ +
            ∑ k ∈ Ico 2 N, maxThetaModError (k : ℝ) p *
              ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) :=
        Finset.sum_le_sum fun p _ ↦
          Nat.maxPrimeCountingModError_le_thetaModError_abel (by linarith) p
    _ = (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxThetaModError (N : ℝ) p) * (Real.log N)⁻¹ +
          ∑ k ∈ Ico 2 N, (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxThetaModError (k : ℝ) p) *
            ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)
    _ ≤ M_rhs * ((Real.log N)⁻¹ +
          ∑ k ∈ Ico 2 N, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) := by
        rw [mul_add, Finset.mul_sum]
        refine _root_.add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
        · have : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
          exact mul_le_mul_of_nonneg_right (htheta_k N (by omega) le_rfl) (by positivity)
        · rcases mem_Ico.mp hk with ⟨hk2, hkN⟩
          have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          exact mul_le_mul_of_nonneg_right (htheta_k k hk2 hkN.le)
            (sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
              (by exact_mod_cast Nat.le_succ k))))
    _ = M_rhs * (Real.log 2)⁻¹ := by rw [htele_wt]
    _ ≤ M_rhs * 2 := mul_le_mul_of_nonneg_left hlog2_inv (by dsimp [M_rhs]; positivity)
    _ ≤ (2 : ℝ) ^ 22 * (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) * (Real.log x) ^ 7 := by
        dsimp [M_rhs]
        have h22 : ((2 : ℝ) ^ 20 + 6) * 2 ≤ (2 : ℝ) ^ 22 := by norm_num
        have hfac : 0 ≤ (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) *
            (Real.log x) ^ 7 := by positivity
        linarith [mul_le_mul_of_nonneg_right h22 hfac]

/-- Existential prime-modulus Bombieri–Vinogradov bound for `Nat.maxPrimeCountingModError` over
primes $p \in (P_0, Q_0]$ with $Q_0 \le \sqrt{x}$. -/
theorem Nat.exists_sum_prime_Ioc_maxPrimeCountingModError_le :
    ∃ C > (0 : ℝ), ∀ (x : ℝ), 3 ≤ x → ∀ (P₀ Q₀ : ℕ), 1 ≤ P₀ → (Q₀ : ℝ) ≤ Real.sqrt x →
      (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, Nat.maxPrimeCountingModError x p) ≤
        C * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 :=
  ⟨2 ^ 22, by positivity,
    fun _ hx _ Q₀ hP _ ↦ Nat.sum_prime_Ioc_maxPrimeCountingModError_le hx hP Q₀⟩

/-- Polylogarithmic-window prime-modulus Bombieri–Vinogradov theorem for
`Nat.maxPrimeCountingModError`. -/
theorem Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
        Nat.maxPrimeCountingModError x p) ≤ C * x / (Real.log x) ^ A :=
  exists_sum_prime_rpow_window_le_of_sum_Ioc_le Nat.maxPrimeCountingModError_nonneg (by positivity)
    (fun _ hx _ Q₀ hP _ ↦ Nat.sum_prime_Ioc_maxPrimeCountingModError_le hx hP Q₀) A hA

/-- Dyadic $1 / p$-weighted prime-modulus Bombieri–Vinogradov bound for
`Nat.maxPrimeCountingModError` over $(P_0, Q_0]$. -/
theorem Nat.sum_prime_Ioc_maxPrimeCountingModError_div_le {x : ℝ} (hx : 3 ≤ x)
    {P₀ : ℕ} (hP₀ : 1 ≤ P₀) (Q₀ : ℕ) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, Nat.maxPrimeCountingModError x p / (p : ℝ)) ≤
      (2 : ℝ) ^ 24 * (x / (P₀ : ℝ) ^ 2 + x ^ (19 / 20 : ℝ) / P₀ +
        ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases Nat.eq_zero_or_pos Q₀ with rfl | hQ₀_pos
  · rw [Ioc_eq_empty (by omega), filter_empty, sum_empty]; positivity
  let L_Q : ℕ := Nat.log 2 Q₀ + 1
  let D (r : ℕ) : ℕ := 2 ^ r * P₀
  let E (r : ℕ) : ℕ := min Q₀ (2 ^ (r + 1) * P₀)
  have hcover : (Ioc P₀ Q₀).filter Nat.Prime ⊆
      (range L_Q).biUnion (fun r ↦ (Ioc (D r) (E r)).filter Nat.Prime) := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hI, hpr⟩
    have hQ_le : Q₀ ≤ 2 ^ L_Q * P₀ :=
      (Nat.lt_pow_succ_log_self (by decide) Q₀).le.trans (Nat.le_mul_of_pos_right _ hP₀)
    have hmem := biUnion_Ioc_pow_two_mul P₀ (Nat.log 2 Q₀) ▸ Ioc_subset_Ioc_right hQ_le hI
    rcases mem_biUnion.mp hmem with ⟨r, hr, hpI⟩
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hpI).1, le_min (mem_Ioc.mp hI).2 (mem_Ioc.mp hpI).2⟩, hpr⟩⟩
  have hdisj_shells : Set.PairwiseDisjoint (↑(range L_Q))
      (fun r ↦ (Ioc (D r) (E r)).filter Nat.Prime) := fun r₁ hr₁ r₂ hr₂ hne ↦
    (pairwiseDisjoint_Ioc_pow_two_mul P₀ (Nat.log 2 Q₀) hr₁ hr₂ hne).mono
      ((filter_subset _ _).trans (Ioc_subset_Ioc_right (min_le_right _ _)))
      ((filter_subset _ _).trans (Ioc_subset_Ioc_right (min_le_right _ _)))
  have hshell : ∀ r ∈ range L_Q,
      (∑ p ∈ (Ioc (D r) (E r)).filter Nat.Prime, Nat.maxPrimeCountingModError x p / (p : ℝ)) ≤
        (2 : ℝ) ^ 22 * ((4⁻¹ : ℝ) ^ r * (x / (P₀ : ℝ) ^ 2) +
          (2⁻¹ : ℝ) ^ r * (x ^ (19 / 20 : ℝ) / P₀) + 2 * Real.sqrt x) *
          (Real.log x) ^ 7 := by
    intro r _
    have hDr1 : 1 ≤ D r := Nat.mul_pos (by positivity) hP₀
    have hDr_pos : (0 : ℝ) < D r := by exact_mod_cast hDr1
    have hDr_eq : (D r : ℝ) = (2 : ℝ) ^ r * P₀ := by dsimp [D]; push_cast; rfl
    have hEr_le : (E r : ℝ) ≤ 2 * (D r : ℝ) :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans_eq (by dsimp [D]; push_cast; ring)
    calc (∑ p ∈ (Ioc (D r) (E r)).filter Nat.Prime, Nat.maxPrimeCountingModError x p / (p : ℝ))
        ≤ (∑ p ∈ (Ioc (D r) (E r)).filter Nat.Prime,
            Nat.maxPrimeCountingModError x p) / (D r : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun p hp ↦
            div_le_div_of_nonneg_left (Nat.maxPrimeCountingModError_nonneg x p) hDr_pos
              (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      _ ≤ ((2 : ℝ) ^ 22 * (x / D r + x ^ (19 / 20 : ℝ) + E r * Real.sqrt x) *
            (Real.log x) ^ 7) / (D r : ℝ) :=
          div_le_div_of_nonneg_right (Nat.sum_prime_Ioc_maxPrimeCountingModError_le hx hDr1 (E r))
            hDr_pos.le
      _ = (2 : ℝ) ^ 22 * ((x / (D r : ℝ) ^ 2) + (x ^ (19 / 20 : ℝ) / D r) +
            ((E r : ℝ) / D r) * Real.sqrt x) * (Real.log x) ^ 7 := by ring
      _ ≤ (2 : ℝ) ^ 22 * ((4⁻¹ : ℝ) ^ r * (x / (P₀ : ℝ) ^ 2) +
            (2⁻¹ : ℝ) ^ r * (x ^ (19 / 20 : ℝ) / P₀) + 2 * Real.sqrt x) *
            (Real.log x) ^ 7 := by
          have hpow4 : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by
            rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
          have ht1 : x / (D r : ℝ) ^ 2 = (4⁻¹ : ℝ) ^ r * (x / (P₀ : ℝ) ^ 2) := by
            rw [hDr_eq, mul_pow, hpow4, inv_pow]; ring
          have ht2 : x ^ (19 / 20 : ℝ) / (D r : ℝ) =
              (2⁻¹ : ℝ) ^ r * (x ^ (19 / 20 : ℝ) / P₀) := by
            rw [hDr_eq, div_mul_eq_div_div, div_eq_mul_inv, inv_pow]; ring
          have ht3 : ((E r : ℝ) / D r) * Real.sqrt x ≤ 2 * Real.sqrt x :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hDr_pos).mpr hEr_le) (Real.sqrt_nonneg x)
          rw [ht1, ht2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_right ht3 _) (by positivity)) (by positivity)
  have hgeom4 : (∑ r ∈ range L_Q, (4⁻¹ : ℝ) ^ r) ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    linarith only [show (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ L_Q by positivity]
  have hgeom2 : (∑ r ∈ range L_Q, (2⁻¹ : ℝ) ^ r) ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    linarith only [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ L_Q by positivity]
  calc (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, Nat.maxPrimeCountingModError x p / (p : ℝ))
      ≤ ∑ r ∈ range L_Q,
          ∑ p ∈ (Ioc (D r) (E r)).filter Nat.Prime, Nat.maxPrimeCountingModError x p / (p : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcover
          fun p _ _ ↦ div_nonneg (Nat.maxPrimeCountingModError_nonneg x p)
            (Nat.cast_nonneg p)).trans_eq (Finset.sum_biUnion hdisj_shells)
    _ ≤ ∑ r ∈ range L_Q,
          (2 : ℝ) ^ 22 * ((4⁻¹ : ℝ) ^ r * (x / (P₀ : ℝ) ^ 2) +
            (2⁻¹ : ℝ) ^ r * (x ^ (19 / 20 : ℝ) / P₀) + 2 * Real.sqrt x) *
            (Real.log x) ^ 7 := Finset.sum_le_sum hshell
    _ = (2 : ℝ) ^ 22 * ((∑ r ∈ range L_Q, (4⁻¹ : ℝ) ^ r) * (x / (P₀ : ℝ) ^ 2) +
          (∑ r ∈ range L_Q, (2⁻¹ : ℝ) ^ r) * (x ^ (19 / 20 : ℝ) / P₀) +
          2 * (L_Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 := by
        simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ 22 * (2 * (x / (P₀ : ℝ) ^ 2) + 2 * (x ^ (19 / 20 : ℝ) / P₀) +
          2 * (L_Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 := by
        have ht1 := mul_le_mul_of_nonneg_right hgeom4 (by positivity : 0 ≤ x / (P₀ : ℝ) ^ 2)
        have ht2 := mul_le_mul_of_nonneg_right hgeom2 (by positivity : 0 ≤ x ^ (19 / 20 : ℝ) / P₀)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) (by positivity)) (by positivity)
    _ ≤ (2 : ℝ) ^ 24 * (x / (P₀ : ℝ) ^ 2 + x ^ (19 / 20 : ℝ) / P₀ +
          (L_Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 := by
        have hfac : 0 ≤ (x / (P₀ : ℝ) ^ 2 + x ^ (19 / 20 : ℝ) / P₀ +
            (L_Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 := by positivity
        linarith [mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 23 ≤ (2 : ℝ) ^ 24) hfac]

/-! ### Explicit Mertens bounds and Siegel–Walfisz-free progression sum asymptotics -/

private lemma sum_inv_sq_Icc_two_le_one (N : ℕ) :
    (∑ k ∈ Icc 2 N, (1 / ((k : ℝ) ^ 2))) ≤ 1 := by
  by_cases hN : N < 2
  · rw [Icc_eq_empty (by omega)]; simp
  have h1 : (1 : ℝ) + ∑ k ∈ Icc 2 N, (1 / ((k : ℝ) ^ 2)) =
      ∑ k ∈ Icc 1 N, (1 / ((k : ℝ) ^ 2)) := by
    have hsp : Icc 1 N = insert 1 (Icc 2 N) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, sum_insert (by simp)]; norm_num
  linarith [Nat.sum_inv_sq_Icc_le_two N]

/-- Explicit bound $|B| \le 1$ on `EulerProduct.meisselMertensConstant`. -/
theorem EulerProduct.abs_meisselMertensConstant_le_one :
    |EulerProduct.meisselMertensConstant| ≤ 1 := by
  have hid := EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect
  have hγ0 : 0 < Real.eulerMascheroniConstant :=
    by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hγ1 : Real.eulerMascheroniConstant < 1 :=
    by linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hd_nn : 0 ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
    tsum_nonneg EulerProduct.primeLogDefect_nonneg
  have hd_le1 : (∑' p : ℕ, EulerProduct.primeLogDefect p) ≤ 1 := by
    refine EulerProduct.summable_primeLogDefect.tsum_le_of_sum_le fun s ↦ ?_
    let N : ℕ := s.sup id
    have hpt : ∀ p ∈ s, EulerProduct.primeLogDefect p ≤
        if 2 ≤ p then 1 / (p : ℝ) ^ 2 else 0 := fun p _ ↦ by
      by_cases hp : p.Prime
      · rw [EulerProduct.primeLogDefect_apply_of_prime hp, ite_eq_left hp.two_le]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hx_half : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
        calc -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)
            ≤ (1 / (p : ℝ)) ^ 2 / (2 * (1 - 1 / (p : ℝ))) :=
              Real.neg_log_one_sub_sub_le (by positivity) (by linarith)
          _ ≤ (1 / (p : ℝ)) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
          _ = 1 / (p : ℝ) ^ 2 := one_div_pow _ 2
      · rw [EulerProduct.primeLogDefect_apply_of_not_prime hp]
        split_ifs <;> positivity
    calc ∑ p ∈ s, EulerProduct.primeLogDefect p
        ≤ ∑ p ∈ s, (if 2 ≤ p then 1 / (p : ℝ) ^ 2 else 0) := Finset.sum_le_sum hpt
      _ = ∑ p ∈ s.filter (2 ≤ ·), (1 / (p : ℝ) ^ 2) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ p ∈ Icc 2 N, (1 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ mem_Icc.mpr ⟨(mem_filter.mp hp).2,
              Finset.le_sup (f := id) (mem_filter.mp hp).1⟩)
            (fun _ _ _ ↦ by positivity)
      _ ≤ 1 := sum_inv_sq_Icc_two_le_one N
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Explicit Mertens second bound on $Q \ge 2$:
$\bigl|\sum_{p \le Q} 1/p - \log\log Q\bigr| \le 23$. -/
theorem Nat.abs_sum_primesLE_one_div_sub_log_log_le {Q : ℝ} (hQ : 2 ≤ Q) :
    |(∑ p ∈ Nat.primesLE ⌊Q⌋₊, (1 / (p : ℝ))) - Real.log (Real.log Q)| ≤ 23 := by
  have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hQ
  rw [EulerProduct.mertensSecondSum_eq] at hm
  have hb := EulerProduct.abs_meisselMertensConstant_le_one
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlQ : Real.log 2 ≤ Real.log Q := Real.log_le_log two_pos hQ
  have h15 : 15 / Real.log Q ≤ 22 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [abs_le] at hm hb ⊢; exact ⟨by linarith, by linarith⟩

/-- Embedding of the truncated prime window $P < p \le Q$ into the Bombieri–Vinogradov prime
window $(\log x)^B < p \le \sqrt{x} / (\log x)^B$ when $(\log x)^B \le P$ and
$Q \le \sqrt{x} / (\log x)^B$. -/
theorem Nat.primesLE_filter_subset_Ioc_filter_rpow_window {x B P Q : ℝ} (hx : 3 ≤ x)
    (hB : 0 < B) (hBP : (Real.log x) ^ B ≤ P) (hQ : Q ≤ Real.sqrt x / (Real.log x) ^ B) :
    (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ)) ⊆
      (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B) := by
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow
    ((Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)) hB.le
  intro p hp
  rcases mem_filter.mp hp with ⟨hpQ, hgtP⟩
  have hpr : p.Prime := (Nat.mem_primesLE.mp hpQ).2
  have hQ_pos : 0 ≤ Q := by
    by_contra hc
    have hp0 : p ≤ 0 := Nat.floor_of_nonpos (not_le.mp hc).le ▸ (Nat.mem_primesLE.mp hpQ).1
    exact absurd hpr.pos (by omega)
  have hp_le_div : (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B :=
    ((Nat.cast_le.mpr (Nat.mem_primesLE.mp hpQ).1).trans (Nat.floor_le hQ_pos)).trans hQ
  have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt x :=
    hp_le_div.trans (_root_.div_le_self (Real.sqrt_nonneg x) hlogB_ge1)
  have hsqrt_le_x : Real.sqrt x ≤ x := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor (hp_le_sqrt.trans hsqrt_le_x)⟩,
    hpr, hBP.trans_lt hgtP, hp_le_div⟩

private lemma abs_sum_primesLE_filter_primeCountingMod_sub_le {x B P Q : ℝ} (hx : 3 ≤ x)
    (hB : 0 < B) (hBP : (Real.log x) ^ B ≤ P) (hQ : Q ≤ Real.sqrt x / (Real.log x) ^ B)
    {a : ℕ → ℤ} (ha : ∀ p : ℕ, p.Prime → IsCoprime (a p) (p : ℤ)) :
    |(∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ)),
        (Nat.primeCountingMod x p (a p) : ℝ)) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) *
        ∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ)), 1 / ((p - 1 : ℕ) : ℝ)| ≤
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
        Nat.maxPrimeCountingModError x p := by
  let W := (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ))
  have hsub := Nat.primesLE_filter_subset_Ioc_filter_rpow_window hx hB hBP hQ
  have hrew : (∑ p ∈ W, (Nat.primeCountingMod x p (a p) : ℝ)) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ W, 1 / ((p - 1 : ℕ) : ℝ)) =
      ∑ p ∈ W,
        ((Nat.primeCountingMod x p (a p) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Nat.totient_prime (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, mul_one_div]
  rw [hrew]
  exact ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ by
    have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError
      x hpr.one_lt.le (ha p hpr))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
      Nat.maxPrimeCountingModError_nonneg x p)

/-- Middle-range unweighted progression-reciprocal asymptotic: for any $A > 0$, there exist
$B, C > 0$ such that for all $x \ge 3$, $Q \le \sqrt{x} / (\log x)^B$, and coprime residue
assignments $a_p$, `Nat.primeCountingMod` summed over $(\log x)^B < p \le Q$ approximates
$\pi(\lfloor x \rfloor_+) \sum_{(\log x)^B < p \le Q} \frac{1}{p - 1}$ within $C x / (\log x)^A$. -/
theorem Nat.exists_abs_sum_prime_window_primeCountingMod_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      ∀ a : ℕ → ℤ, (∀ p : ℕ, p.Prime → IsCoprime (a p) (p : ℤ)) →
        |(∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ)),
              (Nat.primeCountingMod x p (a p) : ℝ)) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) *
            ∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ)),
              1 / ((p - 1 : ℕ) : ℝ)| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨B, hB, C, hC, hbv⟩ := Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le A hA
  exact ⟨B, hB, C, hC, fun x hx Q hQ a ha ↦
    (abs_sum_primesLE_filter_primeCountingMod_sub_le hx hB le_rfl hQ ha).trans (hbv x hx)⟩

/-- Middle-range $1 / p$-weighted progression-reciprocal asymptotic: for any $A > 0$, there exist
$B, C > 0$ such that for all $x \ge 3$, $Q \le \sqrt{x} / (\log x)^B$, and coprime residue
assignments $a_p$, `Nat.primeCountingMod` weighted by $1 / p$ over $(\log x)^B < p \le Q$
approximates $\pi(\lfloor x \rfloor_+) \sum_{(\log x)^B < p \le Q} \frac{1}{p(p - 1)}$ within
$C x / (\log x)^A$. -/
theorem Nat.exists_abs_sum_prime_window_primeCountingMod_div_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      ∀ a : ℕ → ℤ, (∀ p : ℕ, p.Prime → IsCoprime (a p) (p : ℤ)) →
        |(∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ)),
              (Nat.primeCountingMod x p (a p) : ℝ) / (p : ℝ)) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) *
            ∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ)),
              1 / ((p : ℝ) * (p - 1 : ℕ))| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨B, hB, C, hC, hbv⟩ := Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le A hA
  refine ⟨B, hB, C, hC, fun x hx Q hQ a ha ↦ ?_⟩
  let W := (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ))
  have hsub := Nat.primesLE_filter_subset_Ioc_filter_rpow_window hx hB le_rfl hQ
  have hrew : (∑ p ∈ W, (Nat.primeCountingMod x p (a p) : ℝ) / (p : ℝ)) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ W, 1 / ((p : ℝ) * (p - 1 : ℕ))) =
      ∑ p ∈ W,
        ((Nat.primeCountingMod x p (a p) : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient) / (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Nat.totient_prime (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2]; ring
  rw [hrew]
  calc |∑ p ∈ W,
          ((Nat.primeCountingMod x p (a p) : ℝ) -
            (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient) / (p : ℝ)|
      ≤ ∑ p ∈ W,
          |((Nat.primeCountingMod x p (a p) : ℝ) -
            (Nat.primeCounting ⌊x⌋₊ : ℝ) / p.totient) / (p : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ W, Nat.maxPrimeCountingModError x p := Finset.sum_le_sum fun p hp ↦ by
        have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
        rw [abs_div, abs_of_pos hp_pos]
        exact (_root_.div_le_self (abs_nonneg _) hp1).trans
          (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x hpr.one_lt.le (ha p hpr))
    _ ≤ ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
          Nat.maxPrimeCountingModError x p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          Nat.maxPrimeCountingModError_nonneg x p
    _ ≤ C * x / (Real.log x) ^ A := hbv x hx

/-- Short-range unconditional Brun–Titchmarsh progression sum bound: for $x \ge 16$, any
$2 \le P \le \sqrt{x}$, and any residue assignment $a_p$,
$\sum_{p \le P} \pi(x; p, a_p) \le \frac{36 x}{\log x} (\log\log P + 23)$. -/
theorem Nat.sum_primesLE_primeCountingMod_le_of_le_sqrt {x : ℝ} (hx : 16 ≤ x) {P : ℝ}
    (hP2 : 2 ≤ P) (hP_sqrt : P ≤ Real.sqrt x) (a : ℕ → ℤ) :
    (∑ p ∈ Nat.primesLE ⌊P⌋₊, (Nat.primeCountingMod x p (a p) : ℝ)) ≤
      36 * (x / Real.log x) * (Real.log (Real.log P) + 23) := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge4 : 4 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpt : ∀ p ∈ Nat.primesLE ⌊P⌋₊,
      (Nat.primeCountingMod x p (a p) : ℝ) ≤ 36 * (x / Real.log x) * (1 / (p : ℝ)) := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt x :=
      ((Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))).trans
        hP_sqrt
    have hp_lt_x : (p : ℝ) < x := by nlinarith [Real.mul_self_sqrt hx_pos.le]
    have hdiv_ge : Real.sqrt x ≤ x / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      exact (mul_le_mul_of_nonneg_left hp_le_sqrt (Real.sqrt_nonneg x)).trans_eq
        (Real.mul_self_sqrt hx_pos.le)
    have hlog_div : Real.log x / 2 ≤ Real.log (x / (p : ℝ)) := by
      rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (by positivity) hdiv_ge
    have htot_ge : (p : ℝ) / 2 ≤ p.totient := by
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
      linarith [show (2 : ℝ) ≤ p by exact_mod_cast hpr.two_le]
    calc (Nat.primeCountingMod x p (a p) : ℝ)
        ≤ 9 * (x / ((p.totient : ℝ) * Real.log (x / (p : ℝ)))) :=
          Nat.primeCountingMod_le_nine_mul_div hpr.one_lt.le (a p) hp_lt_x
      _ ≤ 9 * (x / (((p : ℝ) / 2) * (Real.log x / 2))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hx_pos.le (by positivity)
              (mul_le_mul htot_ge hlog_div (by positivity) (Nat.cast_nonneg _)))
            (by norm_num)
      _ = 36 * (x / Real.log x) * (1 / (p : ℝ)) := by ring
  calc (∑ p ∈ Nat.primesLE ⌊P⌋₊, (Nat.primeCountingMod x p (a p) : ℝ))
      ≤ ∑ p ∈ Nat.primesLE ⌊P⌋₊, 36 * (x / Real.log x) * (1 / (p : ℝ)) := Finset.sum_le_sum hpt
    _ = 36 * (x / Real.log x) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, (1 / (p : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 36 * (x / Real.log x) * (Real.log (Real.log P) + 23) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [(abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hP2)).2]

/-- Explicit Mertens second bound for shifted prime reciprocals on $Q \ge 2$:
$\bigl|\sum_{p \le Q} \frac{1}{p - 1} - \log\log Q\bigr| \le 24$. -/
theorem Nat.abs_sum_primesLE_one_div_pred_sub_log_log_le {Q : ℝ} (hQ : 2 ≤ Q) :
    |(∑ p ∈ Nat.primesLE ⌊Q⌋₊, 1 / ((p - 1 : ℕ) : ℝ)) - Real.log (Real.log Q)| ≤ 24 := by
  let N : ℕ := ⌊Q⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hQ
  have hdiff_nn : 0 ≤ (∑ p ∈ Nat.primesLE N, 1 / ((p - 1 : ℕ) : ℝ)) -
      ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := by
      have := hpr.two_le; exact_mod_cast (by omega : 0 < p - 1)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hp1_pos (by exact_mod_cast Nat.sub_le p 1))
  have hdiff_le1 : (∑ p ∈ Nat.primesLE N, 1 / ((p - 1 : ℕ) : ℝ)) -
      (∑ p ∈ Nat.primesLE N, (1 / (p : ℝ))) ≤ 1 := by
    rw [← Finset.sum_sub_distrib]
    have hsub : Nat.primesLE N ⊆ Icc 2 N := fun p hp ↦
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
    have htele : ∀ K : ℕ, 1 ≤ K →
        (∑ n ∈ Icc 2 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) = 1 - 1 / (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    calc (∑ p ∈ Nat.primesLE N, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)))
        ≤ ∑ n ∈ Icc 2 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ by
            have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
            have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hn1_pos
              (by exact_mod_cast Nat.sub_le n 1))
      _ = 1 - 1 / (N : ℝ) := htele N (by omega)
      _ ≤ 1 := sub_le_self 1 (by positivity)
  have hm := Nat.abs_sum_primesLE_one_div_sub_log_log_le hQ
  rw [abs_le] at hm ⊢
  exact ⟨by linarith only [hm.1, hdiff_nn], by linarith only [hm.2, hdiff_le1]⟩

/-- Full-range unconditional prime-modulus progression asymptotic (without Siegel–Walfisz):
combining short-range Brun–Titchmarsh with middle-range prime-modulus Bombieri–Vinogradov yields
$\sum_{p \le Q} \pi(x; p, a_p) = \pi(\lfloor x \rfloor_+) \log\log Q
  + O(x (\log\log\log x + 1) / \log x)$
uniformly across $(\log x)^B \le Q \le \sqrt{x} / (\log x)^B$ for $x \ge 21$. -/
theorem Nat.exists_abs_sum_primesLE_primeCountingMod_sub_mul_log_log_le :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 21 ≤ x → ∀ Q : ℝ,
      (Real.log x) ^ B ≤ Q → Q ≤ Real.sqrt x / (Real.log x) ^ B →
      ∀ a : ℕ → ℤ, (∀ p : ℕ, p.Prime → IsCoprime (a p) (p : ℤ)) →
        |(∑ p ∈ Nat.primesLE ⌊Q⌋₊, (Nat.primeCountingMod x p (a p) : ℝ)) -
            (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (Real.log Q)| ≤
          C * (x / Real.log x) * (Real.log (Real.log (Real.log x)) + 1) := by
  obtain ⟨B₀, hB₀, C₀, hC₀, hbv0⟩ :=
    Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le 1 zero_lt_one
  let B : ℝ := max B₀ 2
  have hB_pos : 0 < B := lt_max_of_lt_right zero_lt_two
  have hB_ge2 : 2 ≤ B := le_max_right _ _
  have hB_ge0 : B₀ ≤ B := le_max_left _ _
  let C_tot : ℝ := 44 * (Real.log B + 25) + C₀ + 8 * 24
  have hC_pos : 0 < C_tot := by
    have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    dsimp [C_tot]; positivity
  refine ⟨B, hB_pos, C_tot, hC_pos, fun x hx Q hQ_lo hQ_hi a ha ↦ ?_⟩
  have hx16 : 16 ≤ x := by linarith
  have hlog_ge3 : Real.exp 1 < Real.log x := by
    have he1 : Real.exp 1 ≤ (272 : ℝ) / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he3 : Real.exp 3 < 21 := by
      rw [show (3 : ℝ) = (1 : ℝ) + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hl3 : 3 < Real.log x :=
      (Real.log_exp 3).symm.trans_lt (Real.log_lt_log (Real.exp_pos 3) (he3.trans_le hx))
    linarith
  have hlog_pos : 0 < Real.log x := by linarith [Real.exp_pos 1]
  have hll_gt1 : 1 < Real.log (Real.log x) :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hlog_ge3)
  have hlll_nn : 0 ≤ Real.log (Real.log (Real.log x)) := Real.log_nonneg hll_gt1.le
  let P : ℝ := (Real.log x) ^ B
  have hP_ge2 : 2 ≤ P := by
    have hl2 : 2 ≤ Real.log x := by linarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      _ ≤ (Real.log x) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) hl2 2
      _ ≤ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hB_ge2
  have hQ_ge2 : 2 ≤ Q := hP_ge2.trans hQ_lo
  have hP_sqrt : P ≤ Real.sqrt x :=
    (hQ_lo.trans hQ_hi).trans (_root_.div_le_self (Real.sqrt_nonneg x) (by linarith))
  have hlog_P : Real.log (Real.log P) = Real.log B + Real.log (Real.log (Real.log x)) := by
    dsimp [P]; rw [Real.log_rpow hlog_pos, Real.log_mul hB_pos.ne' (by linarith)]
  have hsplit_filter : (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ ¬ (P < (p : ℝ))) =
      Nat.primesLE ⌊P⌋₊ := by
    ext p; simp only [mem_filter, Nat.mem_primesLE, not_lt]
    refine ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨Nat.le_floor hle, hpr⟩, fun ⟨hpP, hpr⟩ ↦ ?_⟩
    have hp_le_P : (p : ℝ) ≤ P := (Nat.cast_le.mpr hpP).trans (Nat.floor_le (by linarith))
    exact ⟨⟨Nat.le_floor (hp_le_P.trans hQ_lo), hpr⟩, hp_le_P⟩
  have hsum_pi := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊Q⌋₊)
    (fun p : ℕ ↦ P < (p : ℝ)) (fun p ↦ (Nat.primeCountingMod x p (a p) : ℝ))).symm
  have hsum_inv := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊Q⌋₊)
    (fun p : ℕ ↦ P < (p : ℝ)) (fun p ↦ 1 / ((p - 1 : ℕ) : ℝ))).symm
  rw [hsplit_filter] at hsum_pi hsum_inv
  have hshort_pi : (∑ p ∈ Nat.primesLE ⌊P⌋₊, (Nat.primeCountingMod x p (a p) : ℝ)) ≤
      36 * (x / Real.log x) * (Real.log B + 23 + Real.log (Real.log (Real.log x))) :=
    (Nat.sum_primesLE_primeCountingMod_le_of_le_sqrt hx16 hP_ge2 hP_sqrt a).trans_eq
      (by rw [hlog_P]; ring)
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 8 * (x / Real.log x) :=
    (Nat.primeCounting_floor_le_mul_div_log (by linarith)).trans_eq (by ring)
  have hshort_main :
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ Nat.primesLE ⌊P⌋₊, 1 / ((p - 1 : ℕ) : ℝ)) ≤
      8 * (x / Real.log x) * (Real.log B + 24 + Real.log (Real.log (Real.log x))) := by
    have hm := (abs_le.mp (Nat.abs_sum_primesLE_one_div_pred_sub_log_log_le hP_ge2)).2
    rw [hlog_P] at hm
    exact mul_le_mul hpi_le (by linarith only [hm])
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  let E_mid : ℝ := (∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ)),
      (Nat.primeCountingMod x p (a p) : ℝ)) -
    (Nat.primeCounting ⌊x⌋₊ : ℝ) *
      (∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ)), 1 / ((p - 1 : ℕ) : ℝ))
  let E_short : ℝ := (∑ p ∈ Nat.primesLE ⌊P⌋₊, (Nat.primeCountingMod x p (a p) : ℝ)) -
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ Nat.primesLE ⌊P⌋₊, 1 / ((p - 1 : ℕ) : ℝ))
  let E_mert : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ) *
      (∑ p ∈ Nat.primesLE ⌊Q⌋₊, 1 / ((p - 1 : ℕ) : ℝ)) -
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (Real.log Q)
  have hmid_err : |E_mid| ≤ C₀ * (x / Real.log x) := by
    have hB0_le_P : (Real.log x) ^ B₀ ≤ P :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9]) hB_ge0
    have hQ_hi0 : Q ≤ Real.sqrt x / (Real.log x) ^ B₀ :=
      hQ_hi.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
        (Real.rpow_pos_of_pos hlog_pos B₀) hB0_le_P)
    exact ((abs_sum_primesLE_filter_primeCountingMod_sub_le (by linarith) hB₀ hB0_le_P
      hQ_hi0 ha).trans (hbv0 x (by linarith))).trans_eq (by rw [Real.rpow_one]; ring)
  have hmert_err : |E_mert| ≤ (8 * 24) * (x / Real.log x) := by
    dsimp [E_mert]
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hpi_le (Nat.abs_sum_primesLE_one_div_pred_sub_log_log_le hQ_ge2)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hxl_nn : 0 ≤ x / Real.log x := by positivity
  have hshort_diff : |E_short| ≤ 44 * (x / Real.log x) *
      (Real.log B + 24 + Real.log (Real.log (Real.log x))) := by
    have hnn1 : 0 ≤ ∑ p ∈ Nat.primesLE ⌊P⌋₊, (Nat.primeCountingMod x p (a p) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnn2 : 0 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) *
        (∑ p ∈ Nat.primesLE ⌊P⌋₊, 1 / ((p - 1 : ℕ) : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hfac1 : 0 ≤ (x / Real.log x) *
        (Real.log B + 24 + Real.log (Real.log (Real.log x))) := by positivity
    dsimp [E_short]; rw [abs_le]
    exact ⟨by linarith only [hnn1, hshort_main, hfac1],
      by linarith only [hnn2, hshort_pi, hfac1, hxl_nn]⟩
  have hdecomp : (∑ p ∈ Nat.primesLE ⌊Q⌋₊, (Nat.primeCountingMod x p (a p) : ℝ)) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (Real.log Q) = E_mid + E_short + E_mert := by
    dsimp [E_mid, E_short, E_mert]; rw [hsum_pi, hsum_inv]; ring
  rw [hdecomp]
  have ht1 := abs_add_le (E_mid + E_short) E_mert
  have ht2 := abs_add_le E_mid E_short
  have hextra : 0 ≤ (44 * (Real.log B + 24) + C₀ + 8 * 24) * (x / Real.log x) *
      Real.log (Real.log (Real.log x)) := by positivity
  dsimp [C_tot]
  linarith only [ht1, ht2, hmid_err, hshort_diff, hmert_err, hxl_nn, hextra]
