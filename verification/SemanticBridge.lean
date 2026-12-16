/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000813
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import all JSP000813.LargeTail
import all PaperLib.NumberTheory.Sieve.ProgressionAsymptotic

/-!
# Independent Semantic Bridge for JSP-000813 (`[Er61e]`, `[El67b]`, `[MaPo11]`)

Verifies without custom project constants in theorem signatures that:
1. `Erdos980.erdos_980`, `Erdos980.erdos_980.variants.erdos_two`, and
   `Erdos980.leastNonresidue_two_three` match the verbatim definitions and theorem statements of
   `FormalConjectures/ErdosProblems/980.lean` (`rfl`).
2. Both theorems imply—with the **exact same positive constants**—the classical $p \le x$
   formulations (`Icc 1 ⌊x⌋₊`) as well as the prime-modulus mean-value formulations
   $\frac{1}{\pi(x; k, 1)} \sum_{p \le x,\, p \equiv 1 \pmod k} n_k(p) \to \mu_k > 0$
   (and $\to \sum_{i=0}^\infty p_i / 2^{i+1}$ for $k = 2$, matching `[MaPo11, (1.1)]`).
-/

@[expose] public section

namespace JSP000813Audit

open Asymptotics Finset Filter Real
open scoped Topology

/-- Verbatim definitional (`rfl`) check against `Erdos980.leastNonresidue_two_three` in
`FormalConjectures/ErdosProblems/980.lean` stated purely with `Mathlib` primitives. -/
theorem fc_leastNonresidue_two_three_defeq :
    sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} = 2 :=
  Erdos980.leastNonresidue_two_three

/-- Verbatim definitional (`rfl`) check against `Erdos980.erdos_980` in
`FormalConjectures/ErdosProblems/980.lean` stated purely with `Mathlib` primitives. -/
theorem fc_erdos_980_defeq :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ c > (0 : ℝ),
        (fun x : ℝ ↦
          ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1),
            ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ))
          ~[atTop] fun x ↦ c * x / Real.log x :=
  Erdos980.erdos_980

/-- Verbatim definitional (`rfl`) check against `Erdos980.erdos_980.variants.erdos_two` in
`FormalConjectures/ErdosProblems/980.lean` stated purely with `Mathlib` primitives. -/
theorem fc_erdos_980_two_defeq :
    (fun x : ℝ ↦
      ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ))
      ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x :=
  Erdos980.erdos_980.variants.erdos_two

/-- Pointwise Burgess bound $n_k(p) \le p^{26/100} + 1$ for sufficiently large primes
$p \equiv 1 \pmod k$ ($k \ge 2$). -/
private lemma exists_burgess_pointwise_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → p % k = 1 → P₀ ≤ p →
      (Erdos980.leastNonresidue k p : ℝ) ≤ (p : ℝ) ^ (26 / 100 : ℝ) + 1 := by
  obtain ⟨P₀, hburg⟩ := JSP000813.exists_burgess_leastNonresidue_bound
  set ℓ := k.minFac
  have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ k := Nat.minFac_dvd k
  refine ⟨P₀, fun p hp hmodk hpP₀ ↦ ?_⟩
  obtain ⟨hmodℓ, hle_nr⟩ :=
    JSP000813.mod_eq_one_and_leastNonresidue_le_of_dvd hℓ_pr.two_le hℓ_dvd hp hmodk
  exact (Nat.cast_le.mpr hle_nr).trans (hburg hℓ_pr hp hmodℓ hpP₀)

/-- Transfer from `Nat.primesBelow ⌈x⌉₊` (`p < x`) to `Finset.Icc 1 ⌊x⌋₊` (`p ≤ x`). -/
private lemma tendsto_primesLe_of_primesBelow {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ Erdos980.residueSum k x * Real.log x / x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
        (Erdos980.leastNonresidue k p : ℝ)) * Real.log x / x) atTop (𝓝 c) := by
  obtain ⟨P₀, hburg⟩ := exists_burgess_pointwise_bound k hk
  have herr : Tendsto (fun x : ℝ ↦
      ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          (Erdos980.leastNonresidue k p : ℝ)) - Erdos980.residueSum k x) *
        Real.log x / x) atTop (𝓝 0) := by
    have hub : Tendsto (fun x : ℝ ↦
        (Real.log x / x) + Real.log x / x ^ (74 / 100 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (74 / 100 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (r := 74 / 100) (by norm_num)).tendsto_div_nhds_zero
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [eventually_ge_atTop (max (P₀ : ℝ) 4)] with x hx
    have hxP : (P₀ : ℝ) ≤ x := (le_max_left _ _).trans hx
    have hx4 : (4 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    set A := (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1)
    set B := (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)
    have hAB : A ⊆ B := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_bel, hmod⟩
      rcases Nat.mem_primesBelow.mp hp_bel with ⟨hlt, hpr⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor (Nat.lt_ceil.mp hlt).le⟩, hpr, hmod⟩
    have hBA_sub : B \ A ⊆ {⌊x⌋₊} := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpB, hp_notA⟩
      rcases Finset.mem_filter.mp hpB with ⟨hp_Icc, hpr, hmod⟩
      have hp_le_fl : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hp_Icc).2
      have hp_ge_ceil : ⌈x⌉₊ ≤ p := by
        by_contra! hlt
        exact hp_notA (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt, hpr⟩, hmod⟩)
      have heq : (p : ℝ) = x := le_antisymm
        ((Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le hx_pos.le))
        ((Nat.le_ceil x).trans (by exact_mod_cast hp_ge_ceil))
      exact Finset.mem_singleton.mpr (by rw [← heq, Nat.floor_natCast])
    have hdiff_eq :
        (∑ p ∈ B, (Erdos980.leastNonresidue k p : ℝ)) - Erdos980.residueSum k x =
          ∑ p ∈ B \ A, (Erdos980.leastNonresidue k p : ℝ) := by
      change (∑ p ∈ B, _) - (∑ p ∈ A, _) = _
      rw [← Finset.sum_sdiff hAB]
      ring
    have hdiff_nn : 0 ≤ ∑ p ∈ B \ A, (Erdos980.leastNonresidue k p : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hdiff_le : ∑ p ∈ B \ A, (Erdos980.leastNonresidue k p : ℝ) ≤
        x ^ (26 / 100 : ℝ) + 1 := by
      have hpt : ∀ p ∈ B \ A, (Erdos980.leastNonresidue k p : ℝ) ≤ x ^ (26 / 100 : ℝ) + 1 := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpB, hp_notA⟩
        rcases Finset.mem_filter.mp hpB with ⟨hp_Icc, hpr, hmod⟩
        have hp_ge_ceil : ⌈x⌉₊ ≤ p := by
          by_contra! hlt
          exact hp_notA (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt, hpr⟩, hmod⟩)
        have heq : (p : ℝ) = x := le_antisymm
          ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans (Nat.floor_le hx_pos.le))
          ((Nat.le_ceil x).trans (by exact_mod_cast hp_ge_ceil))
        have hpP₀ : P₀ ≤ p := by exact_mod_cast (heq.symm ▸ hxP)
        have hb := hburg p hpr hmod hpP₀
        rwa [heq] at hb
      calc
        ∑ p ∈ B \ A, (Erdos980.leastNonresidue k p : ℝ)
          ≤ ∑ _p ∈ B \ A, (x ^ (26 / 100 : ℝ) + 1) := Finset.sum_le_sum hpt
        _ = ((B \ A).card : ℝ) * (x ^ (26 / 100 : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (x ^ (26 / 100 : ℝ) + 1) := by
            have hc1 : (B \ A).card ≤ 1 := (Finset.card_le_card hBA_sub).trans (by simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (by positivity)
        _ = x ^ (26 / 100 : ℝ) + 1 := one_mul _
    rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hdiff_nn,
      abs_of_pos hlog_pos, abs_of_pos hx_pos]
    have hx_split : x ^ (26 / 100 : ℝ) / x = 1 / x ^ (74 / 100 : ℝ) := by
      rw [div_eq_div_iff hx_pos.ne' (by positivity), one_mul, ← Real.rpow_add hx_pos]
      norm_num
    calc
      (∑ p ∈ B \ A, (Erdos980.leastNonresidue k p : ℝ)) * Real.log x / x
        ≤ (x ^ (26 / 100 : ℝ) + 1) * Real.log x / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_le hlog_pos.le) hx_pos.le
      _ = (Real.log x / x) + Real.log x * (x ^ (26 / 100 : ℝ) / x) := by ring
      _ = (Real.log x / x) + Real.log x / x ^ (74 / 100 : ℝ) := by
          rw [hx_split, mul_one_div]
  have hsum := hlim.add herr
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring

/-- Prime Number Theorem in arithmetic progression $p \equiv 1 \pmod k$ ($k \ge 2$):
`#{p ≤ x : p.Prime ∧ p % k = 1} * log x / x → 1 / φ(k)`. -/
private lemma tendsto_primesModOneLe_mul_log_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)).card : ℝ) *
        Real.log x / x) atTop (𝓝 (1 / (Nat.totient k : ℝ))) := by
  obtain ⟨c₃, hc₃_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, _, hpi_li⟩ := hsw 1 zero_lt_one
  have hcard_eq : ∀ x : ℝ, (k : ℝ) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)).card : ℝ) =
        (Nat.primeCountingMod x k 1 : ℝ) := by
    intro x _
    rw [Nat.primeCountingMod_def]
    congr 2
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [Int.ModEq, ← Int.natCast_emod,
      show (1 : ℤ) % (k : ℤ) = ((1 % k : ℕ) : ℤ) from (Int.natCast_emod 1 k).symm,
      Int.natCast_inj, Nat.mod_eq_of_lt hk]
  have herr : Tendsto (fun x : ℝ ↦
      ((Nat.primeCountingMod x k 1 : ℝ) - TauCeti.Real.logIntegral x / (Nat.totient k : ℝ)) *
        Real.log x / x) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun x : ℝ ↦
        C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ ↦ C * u ^ 2 * Real.exp (-c₃ * u)) atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop hc₃_pos tendsto_id)
        have h2 := h1.const_mul (C / c₃ ^ 2)
        rw [mul_zero] at h2
        refine h2.congr fun u ↦ ?_
        dsimp only [Function.comp_def, id_eq]
        have hc0 : c₃ ≠ 0 := hc₃_pos.ne'
        field_simp
      refine (hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      dsimp only [Function.comp_def]
      rw [Real.sq_sqrt (Real.log_nonneg hx1)]
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (max 3 (Real.exp (k : ℝ)))] with x hx
    have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
    have hx_exp : Real.exp (k : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_ge_k : (k : ℝ) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlog_ge_k
    have hk1 : 1 ≤ k := by omega
    have hbd := hpi_li x (by linarith) k hk1 (by simpa using hlog_ge_k) 1
      isCoprime_one_left
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlog_pos, abs_of_pos hx_pos,
      div_le_iff₀ hx_pos]
    calc
      |(Nat.primeCountingMod x k 1 : ℝ) - TauCeti.Real.logIntegral x / (Nat.totient k : ℝ)| *
          Real.log x
        ≤ (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) * Real.log x :=
          mul_le_mul_of_nonneg_right hbd hlog_pos.le
      _ = C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x)) * x := by ring
  have hmain : Tendsto (fun x : ℝ ↦
      (TauCeti.Real.logIntegral x / (Nat.totient k : ℝ)) * Real.log x / x)
      atTop (𝓝 (1 / (Nat.totient k : ℝ))) := by
    have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
    have h1 := hli.const_mul (1 / (Nat.totient k : ℝ))
    rw [mul_one] at h1
    exact h1.congr fun x ↦ by ring
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (k : ℝ)] with x hxk
  rw [hcard_eq x hxk]
  ring

/-- **Classical Elliott Theorem (`[El67b]`): $p \le x$ sum asymptotic** stated purely with
`Mathlib` primitives. -/
theorem elliott_classical_primes_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ))
        ~[atTop] fun x ↦ c * x / Real.log x := by
  obtain ⟨c, _, hc_pos, hlim⟩ := JSP000813.exists_tendsto_residueSum_mul_log_div k hk
  exact ⟨c, hc_pos, JSP000813.isEquivalent_of_tendsto_mul_log_div hc_pos.ne'
    (tendsto_primesLe_of_primesBelow hk hlim)⟩

/-- **Classical Erdős $k = 2$ Theorem (`[Er61e]`, `[MaPo11]`): odd primes $p \le x$ sum asymptotic**
stated purely with `Mathlib` primitives. -/
theorem erdos_two_classical_odd_primes_le :
    (fun x : ℝ ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ))
      ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x :=
  JSP000813.isEquivalent_of_tendsto_mul_log_div JSP000813.erdos_two_const_pos.ne'
    (tendsto_primesLe_of_primesBelow le_rfl JSP000813.tendsto_residueSum_two_mul_log_div)

/-- **Catalog `JSP-000813` Mean-Value Formulation (`∀ k ≥ 2`)**: the average least $k$-th power
nonresidue over prime moduli $p \le x$ with $p \equiv 1 \pmod k$ converges to a positive limit
$\mu_k = \varphi(k) c_k > 0$. -/
theorem elliott_average_over_prime_moduli (k : ℕ) (hk : 2 ≤ k) :
    ∃ μ > (0 : ℝ),
      Tendsto (fun x : ℝ ↦
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ)) /
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)).card : ℝ))
        atTop (𝓝 μ) := by
  obtain ⟨c, _, hc_pos, hlim⟩ := JSP000813.exists_tendsto_residueSum_mul_log_div k hk
  have hnum := tendsto_primesLe_of_primesBelow hk hlim
  have hden := tendsto_primesModOneLe_mul_log_div hk
  have htot_pos : (0 : ℝ) < (Nat.totient k : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hden_ne : (1 / (Nat.totient k : ℝ)) ≠ 0 := one_div_ne_zero htot_pos.ne'
  refine ⟨c / (1 / (Nat.totient k : ℝ)), by positivity, ?_⟩
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  change (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
      (Erdos980.leastNonresidue k p : ℝ)) * Real.log x / x /
    ((((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)).card : ℝ) *
      Real.log x / x) = _
  field_simp [hx0, hlog0]
  rfl

/-- **Catalog `JSP-000813` Explicit $k = 2$ Mean-Value Formulation (`[Er61e]`, `[MaPo11, (1.1)]`)**:
the average least quadratic nonresidue over odd prime moduli $p \le x$ converges to
$\sum_{i=0}^\infty p_i / 2^{i+1}$. -/
theorem erdos_two_average_over_odd_primes :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ)) /
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1)).card : ℝ))
      atTop (𝓝 (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1))) := by
  have hnum := tendsto_primesLe_of_primesBelow le_rfl JSP000813.tendsto_residueSum_two_mul_log_div
  have hden := tendsto_primesModOneLe_mul_log_div (show 2 ≤ 2 from le_rfl)
  rw [Nat.totient_two, Nat.cast_one, div_one] at hden
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  change (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
      (Erdos980.leastNonresidue 2 p : ℝ)) * Real.log x / x /
    ((((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1)).card : ℝ) *
      Real.log x / x) = _
  field_simp [hx0, hlog0]
  rfl

/-- info: 'JSP000813Audit.fc_leastNonresidue_two_three_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_leastNonresidue_two_three_defeq

/-- info: 'JSP000813Audit.fc_erdos_980_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_erdos_980_defeq

/-- info: 'JSP000813Audit.fc_erdos_980_two_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_erdos_980_two_defeq

/-- info: 'JSP000813Audit.elliott_classical_primes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elliott_classical_primes_le

/-- info: 'JSP000813Audit.erdos_two_classical_odd_primes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_two_classical_odd_primes_le

/-- info: 'JSP000813Audit.elliott_average_over_prime_moduli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elliott_average_over_prime_moduli

/-- info: 'JSP000813Audit.erdos_two_average_over_odd_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_two_average_over_odd_primes

end JSP000813Audit
