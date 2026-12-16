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

public import JSP000813.Defs
import all PaperLib.NumberTheory.LFunctions.BurgessPrimeBound
import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
import all PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi

/-!
# Large-Nonresidue Tail Bound for JSP-000813 (Erdős Problem #980)

Proves the uniform large-tail estimate `JSP000813.tendsto_large_nonresidue_tail_zero`:
for every prime $\ell$, the contribution to $\sum_{p < x,\, p \equiv 1 \pmod \ell} n_\ell(p)$
from primes with $n_\ell(p) > (\log x)^4$ is $o(x / \log x)$ as $x \to \infty$.

The proof combines three unconditional ingredients:
1. Burgess's sub-quarter character sum power-saving bound (`n_ℓ(p) ≤ p^{26/100} + 1` for
   sufficiently large primes $p \equiv 1 \pmod \ell$).
2. An elementary tuple-counting lower bound $\Psi(\lceil x \rceil_+^2, \lfloor (\log x)^4 \rfloor_+)
   \ge x^{7/5}$ for $(\log x)^4$-smooth numbers via the Prime Number Theorem.
3. The multiplicative large sieve (`LargeSieve.multiplicative_large_sieve`) applied to primitive
   order-$\ell$ characters modulo exceptional primes, bounding the number of primes $p < x$ with
   $p \equiv 1 \pmod \ell$ and $n_\ell(p) > (\log x)^4$ by $O(x^{3/5})$.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology DirichletCharacter

namespace JSP000813

/-! ### 1. Pointwise Burgess sub-quarter bound on `leastNonresidue` -/

private theorem exists_burgess_leastNonresidue_bound :
    ∃ P₀ : ℕ, ∀ {ℓ p : ℕ}, ℓ.Prime → p.Prime → p % ℓ = 1 → P₀ ≤ p →
      (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (p : ℝ) ^ (26 / 100 : ℝ) + 1 := by
  obtain ⟨_, _, η, hη_pos, C₁, _, hburg⟩ :=
    BurgessPrimeBound.exists_burgess_nat_dirichletCharacter_subquarter_power_saving
      (δ := 1 / 100) (by norm_num)
  have hburg_lim : Tendsto (fun t : ℝ ↦ C₁ * t ^ (-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη_pos).const_mul C₁
  obtain ⟨P_burg, hP_burg⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hburg_lim).2 (1 / 2) (by norm_num))
  let P₀ : ℕ := max 9 ⌈P_burg⌉₊
  refine ⟨P₀, fun {ℓ p} hℓ hp hmod hp_ge ↦ ?_⟩
  have hp9 : 9 ≤ p := (le_max_left 9 ⌈P_burg⌉₊).trans hp_ge
  have hp_real9 : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp9
  have hp_ge_burg : P_burg ≤ (p : ℝ) :=
    (Nat.le_ceil P_burg).trans (by exact_mod_cast (le_max_right 9 ⌈P_burg⌉₊).trans hp_ge)
  have hC_lt : C₁ * (p : ℝ) ^ (-η) < 1 / 2 := hP_burg (p : ℝ) hp_ge_burg
  let N : ℕ := ⌊(p : ℝ) ^ (26 / 100 : ℝ)⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hN_ge : (p : ℝ) ^ ((1 / 4 : ℝ) + 1 / 100) ≤ (N : ℝ) := by
    rw [show (1 / 4 : ℝ) + 1 / 100 = 26 / 100 by norm_num]
    have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (26 / 100 : ℝ))
    exact_mod_cast hlt.le
  have hN_le : (N : ℝ) ≤ (p : ℝ) ^ (26 / 100 : ℝ) + 1 := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (26 / 100 : ℝ))]
  have hN_lt_p : N < p := by
    have hrpow_half : (p : ℝ) ^ (26 / 100 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsqrt_le : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) / 3 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hlt_real : (N : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hlt_real
  suffices hle_nat : Erdos980.leastNonresidue ℓ p ≤ N by
    exact (show (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (N : ℝ) by
      exact_mod_cast hle_nat).trans hN_le
  by_contra! hgt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ, _, hχ_ne1, _, hχ_det⟩ := exists_primitive_order_dirichletCharacter hℓ hp hmod
  have hsum_eq : ∑ n ∈ Finset.Ioc 0 (0 + N), χ (n : ZMod p) = (N : ℂ) := by
    have hterm : ∀ n ∈ Finset.Ioc 0 (0 + N), χ (n : ZMod p) = 1 := by
      intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨hn0, hnN⟩
      rw [zero_add] at hnN
      have hnp : ¬ (p ∣ n) := Nat.not_dvd_of_pos_of_lt hn0 (hnN.trans_lt hN_lt_p)
      exact (hχ_det n hnp).mp (exists_pow_eq_of_lt_leastNonresidue hn0 (hnN.trans_lt hgt))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc, zero_add, Nat.sub_zero,
      nsmul_eq_mul, mul_one]
  have hnorm_eq : ‖∑ n ∈ Finset.Ioc 0 (0 + N), χ (n : ZMod p)‖ = (N : ℝ) := by
    rw [hsum_eq, Complex.norm_natCast]
  have hb := hburg p χ hχ_ne1 0 N hN_ge
  rw [hnorm_eq] at hb
  have hstrict : C₁ * (N : ℝ) * (p : ℝ) ^ (-η) < (N : ℝ) := by
    calc
      C₁ * (N : ℝ) * (p : ℝ) ^ (-η) = (C₁ * (p : ℝ) ^ (-η)) * (N : ℝ) := by ring
      _ < (1 / 2) * (N : ℝ) := mul_lt_mul_of_pos_right hC_lt hN_pos
      _ < (N : ℝ) := by linarith
  linarith

/-! ### 2. Prime Number Theorem and smooth-number lower bound -/

private theorem tendsto_primeCounting_floor_mul_log_div_atTop :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      atTop (𝓝 1) := by
  obtain ⟨c₃, hc₃_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, _, hpi_li⟩ := hsw 1 zero_lt_one
  have hpi_eq : ∀ x : ℝ, 2 ≤ x →
      Nat.primeCountingMod x 1 0 = Nat.primeCounting ⌊x⌋₊ := by
    intro x _
    rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_one, Int.modEq_one, and_true]
  have herr : Tendsto (fun x : ℝ ↦
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x) * Real.log x / x)
      atTop (𝓝 0) := by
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
      have hcomp := hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      dsimp only [Function.comp_def]
      rw [Real.sq_sqrt (Real.log_nonneg hx1)]
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hx2 : (2 : ℝ) ≤ x := by linarith
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog1 : (1 : ℝ) ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have hbd := hpi_li x hx2 1 le_rfl (by simpa using hlog1) 0 (isCoprime_zero_left.mpr isUnit_one)
    rw [hpi_eq x hx2, Nat.totient_one, Nat.cast_one, div_one] at hbd
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.log x),
      abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    calc
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| * Real.log x
        ≤ (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) * Real.log x :=
          mul_le_mul_of_nonneg_right hbd (by linarith)
      _ = C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x)) * x := by ring
  have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
  have hsum := hli.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  ring

private lemma prime_dvd_finset_prod_exists {ι : Type*} (s : Finset ι) (g : ι → ℕ) {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, q ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private lemma card_image_prod_primes_mul_pow_ge (P_y : Finset ℕ) (hP : ∀ q ∈ P_y, q.Prime)
    (k₀ : ℕ) :
    P_y.card ^ k₀ ≤
      (Finset.univ.image (fun f : Fin k₀ → ↥P_y ↦ ∏ i : Fin k₀, (f i).1)).card *
        k₀ ^ k₀ := by
  classical
  let prodTuple : (Fin k₀ → ↥P_y) → ℕ := fun f ↦ ∏ i : Fin k₀, (f i).1
  let S_smooth : Finset ℕ := Finset.univ.image prodTuple
  have huniv_card : (Finset.univ : Finset (Fin k₀ → ↥P_y)).card = P_y.card ^ k₀ := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin k₀ → ↥P_y)), prodTuple f ∈ S_smooth :=
    fun f hf ↦ Finset.mem_image_of_mem prodTuple hf
  have hfiber : ∀ n ∈ S_smooth,
      (Finset.univ.filter (fun f : Fin k₀ → ↥P_y ↦ prodTuple f = n)).card ≤
        k₀ ^ k₀ := by
    intro n hn
    obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp hn
    let Im₀ : Finset ↥P_y := Finset.univ.image f₀
    have hsub :
        Finset.univ.filter (fun f : Fin k₀ → ↥P_y ↦ prodTuple f = prodTuple f₀) ⊆
          Fintype.piFinset (fun _ : Fin k₀ ↦ Im₀) := by
      intro f hf
      have heq : prodTuple f = prodTuple f₀ := (Finset.mem_filter.mp hf).2
      rw [Fintype.mem_piFinset]
      intro j
      have hqj_pr : (f j).1.Prime := hP (f j).1 (f j).2
      have hdvd_f : (f j).1 ∣ ∏ i : Fin k₀, (f i).1 :=
        Finset.dvd_prod_of_mem (fun i : Fin k₀ ↦ (f i).1) (Finset.mem_univ j)
      rw [show (∏ i : Fin k₀, (f i).1) = ∏ i : Fin k₀, (f₀ i).1 from heq] at hdvd_f
      obtain ⟨i, _, hdvd_i⟩ :=
        prime_dvd_finset_prod_exists Finset.univ (fun i : Fin k₀ ↦ (f₀ i).1) hqj_pr hdvd_f
      have hfi_pr : (f₀ i).1.Prime := hP (f₀ i).1 (f₀ i).2
      have hval_eq : (f j).1 = (f₀ i).1 :=
        ((Nat.dvd_prime hfi_pr).mp hdvd_i).resolve_left hqj_pr.ne_one
      have hsub_eq : f j = f₀ i := Subtype.ext hval_eq
      rw [hsub_eq]
      exact Finset.mem_image_of_mem f₀ (Finset.mem_univ i)
    have hcard_pi : (Fintype.piFinset (fun _ : Fin k₀ ↦ Im₀)).card = Im₀.card ^ k₀ := by
      rw [Fintype.piFinset, Finset.card_map, Finset.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hIm_le : Im₀.card ≤ k₀ :=
      Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    exact (Finset.card_le_card hsub).trans (hcard_pi.trans_le (Nat.pow_le_pow_left hIm_le k₀))
  calc
    P_y.card ^ k₀ = (Finset.univ : Finset (Fin k₀ → ↥P_y)).card := huniv_card.symm
    _ = ∑ n ∈ S_smooth,
          (Finset.univ.filter (fun f : Fin k₀ → ↥P_y ↦ prodTuple f = n)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _n ∈ S_smooth, k₀ ^ k₀ := Finset.sum_le_sum hfiber
    _ = S_smooth.card * k₀ ^ k₀ := by rw [Finset.sum_const, smul_eq_mul]

private theorem eventually_smooth_set_exists :
    ∀ᶠ x : ℝ in atTop,
      ∃ S_smooth : Finset ℕ,
        (∀ n ∈ S_smooth, 1 ≤ n ∧ n ≤ ⌈x⌉₊ ^ 2) ∧
        (∀ n ∈ S_smooth, ∀ {ℓ p : ℕ}, ℓ.Prime → p.Prime → p % ℓ = 1 →
          (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ) →
          ∀ (χ : DirichletCharacter ℂ p),
          (∀ m : ℕ, ¬ (p ∣ m) →
            ((∃ w : ZMod p, w ^ ℓ = (m : ZMod p)) ↔ χ (m : ZMod p) = 1)) →
          χ (n : ZMod p) = 1) ∧
        x ^ (7 / 5 : ℝ) ≤ (S_smooth.card : ℝ) := by
  have hlog4_atTop : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (4 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have hpnt4 :=
    (tendsto_order.mp (tendsto_primeCounting_floor_mul_log_div_atTop.comp hlog4_atTop)).1
      (1 / 2) (by norm_num)
  have hloglog_atTop : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdiv_zero : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    exact h0.comp Real.tendsto_log_atTop
  have hdiv_small := (tendsto_order.mp hdiv_zero).2 (1 / 116) (by norm_num)
  filter_upwards [eventually_ge_atTop (3 : ℝ), hpnt4,
    hloglog_atTop.eventually_ge_atTop (max 1 (10 * Real.log 4)), hdiv_small] with
    x hx3 hpnt hll_ge hratio
  dsimp only [Function.comp_def] at hpnt
  have hx_pos : (0 : ℝ) < x := by linarith
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log x) := (le_max_left _ _).trans hll_ge
  have hll_pos : (0 : ℝ) < Real.log (Real.log x) := by linarith
  have hll_log4 : 10 * Real.log 4 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hll_ge
  have hlogx_gt2 : (2 : ℝ) < Real.log x := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have hle : Real.exp 1 ≤ Real.log x := by
      simpa [Real.exp_log (Real.log_pos (by linarith : (1 : ℝ) < x))] using
        Real.exp_le_exp.mpr hll_ge1
    linarith
  have hlogx_pos : (0 : ℝ) < Real.log x := by linarith
  let y : ℕ := ⌊(Real.log x) ^ (4 : ℕ)⌋₊
  let Q : ℕ := ⌈x⌉₊
  let k₀ : ℕ := ⌊Real.log x / (2 * Real.log (Real.log x))⌋₊
  let P_y : Finset ℕ := (Finset.Icc 1 y).filter Nat.Prime
  let prodTuple : (Fin k₀ → ↥P_y) → ℕ := fun f ↦ ∏ i : Fin k₀, (f i).1
  let S_smooth : Finset ℕ := Finset.univ.image prodTuple
  have hy_le : (y : ℝ) ≤ (Real.log x) ^ (4 : ℕ) := Nat.floor_le (by positivity)
  have hy_ge2 : 2 ≤ y := Nat.le_floor <|
    (show ((2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ zero_le_two hlogx_gt2.le 4)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by
    have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge2
    linarith
  have hk_ratio_ge : (58 : ℝ) ≤ Real.log x / (2 * Real.log (Real.log x)) := by
    have h1 : Real.log (Real.log x) < (1 / 116) * Real.log x :=
      (div_lt_iff₀ hlogx_pos).mp hratio
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hk0_ge1 : 1 ≤ k₀ := Nat.le_floor (by linarith)
  have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0_le : (k₀ : ℝ) ≤ Real.log x / (2 * Real.log (Real.log x)) :=
    Nat.floor_le (by positivity)
  have hk0_ge_frac :
      (57 / 58 : ℝ) * (Real.log x / (2 * Real.log (Real.log x))) ≤ (k₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log x / (2 * Real.log (Real.log x)))
    linarith
  -- Bound 1: `1 ≤ n ∧ n ≤ Q ^ 2` for every `n ∈ S_smooth`
  have hS_range : ∀ n ∈ S_smooth, 1 ≤ n ∧ n ≤ Q ^ 2 := by
    intro n hn
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hn
    have h1 : 1 ≤ ∏ i : Fin k₀, (f i).1 :=
      Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ ↦
        ((Finset.mem_filter.mp (f i).2).2).ne_zero
    have hprod_le_yk : (∏ i : Fin k₀, (f i).1) ≤ y ^ k₀ := by
      calc
        (∏ i : Fin k₀, (f i).1) ≤ ∏ _i : Fin k₀, y :=
          Finset.prod_le_prod fun i _ ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (f i).2).1).2
        _ = y ^ k₀ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hyk_le_Q2 : y ^ k₀ ≤ Q ^ 2 := by
      have hlogy : Real.log (y : ℝ) ≤ 4 * Real.log (Real.log x) := by
        calc
          Real.log (y : ℝ) ≤ Real.log ((Real.log x) ^ (4 : ℕ)) := Real.log_le_log hy_pos hy_le
          _ = 4 * Real.log (Real.log x) := by rw [Real.log_pow]; norm_num
      have hlogy_nn : 0 ≤ Real.log (y : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
      have hklogy : (k₀ : ℝ) * Real.log (y : ℝ) ≤ 2 * Real.log x := by
        calc
          (k₀ : ℝ) * Real.log (y : ℝ)
            ≤ (Real.log x / (2 * Real.log (Real.log x))) * (4 * Real.log (Real.log x)) :=
              mul_le_mul hk0_le hlogy hlogy_nn (by positivity)
          _ = 2 * Real.log x := by field_simp; ring
      have hyk_real : ((y ^ k₀ : ℕ) : ℝ) ≤ ((Q ^ 2 : ℕ) : ℝ) := by
        push_cast
        have hy_exp : (y : ℝ) ^ k₀ = Real.exp ((k₀ : ℝ) * Real.log (y : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hy_pos]
        have hx2_exp : Real.exp (2 * Real.log x) = x ^ 2 := by
          rw [show (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num,
            Real.exp_nat_mul, Real.exp_log hx_pos]
        have hx_le_Q : x ≤ (Q : ℝ) := Nat.le_ceil x
        calc
          (y : ℝ) ^ k₀ = Real.exp ((k₀ : ℝ) * Real.log (y : ℝ)) := hy_exp
          _ ≤ Real.exp (2 * Real.log x) := Real.exp_le_exp.mpr hklogy
          _ = x ^ 2 := hx2_exp
          _ ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le_Q 2
      exact_mod_cast hyk_real
    exact ⟨h1, hprod_le_yk.trans hyk_le_Q2⟩
  -- Bound 2: character evaluation `χ n = 1` on `S_smooth`
  have hS_char : ∀ n ∈ S_smooth, ∀ {ℓ p : ℕ}, ℓ.Prime → p.Prime → p % ℓ = 1 →
      (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ) →
      ∀ (χ : DirichletCharacter ℂ p),
      (∀ m : ℕ, ¬ (p ∣ m) →
        ((∃ w : ZMod p, w ^ ℓ = (m : ZMod p)) ↔ χ (m : ZMod p) = 1)) →
      χ (n : ZMod p) = 1 := by
    intro n hn ℓ p hℓ hp hmod hgt χ hχ_det
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hn
    dsimp only [prodTuple]
    rw [Nat.cast_prod, map_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases Finset.mem_filter.mp (f i).2 with ⟨hi_Icc, hi_pr⟩
    have hqi_le_y : (f i).1 ≤ y := (Finset.mem_Icc.mp hi_Icc).2
    have hqi_lt_nr : (f i).1 < Erdos980.leastNonresidue ℓ p := by
      have hreal_lt : ((f i).1 : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) :=
        ((show ((f i).1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hqi_le_y).trans hy_le).trans_lt hgt
      exact_mod_cast hreal_lt
    have hnr_lt_p : Erdos980.leastNonresidue ℓ p < p :=
      leastNonresidue_lt_prime hℓ.two_le hp hmod
    have hnp : ¬ (p ∣ (f i).1) :=
      Nat.not_dvd_of_pos_of_lt hi_pr.pos (hqi_lt_nr.trans hnr_lt_p)
    exact (hχ_det (f i).1 hnp).mp (exists_pow_eq_of_lt_leastNonresidue hi_pr.pos hqi_lt_nr)
  -- Bound 3: `(S_smooth.card : ℝ) ≥ x ^ (7 / 5)`
  have hPy_card_eq : P_y.card = Nat.primeCounting y := by
    dsimp [P_y]
    rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  have hPy_lower : ((Real.log x) ^ (3 : ℕ) / 4) * (k₀ : ℝ) ≤ (P_y.card : ℝ) := by
    rw [hPy_card_eq]
    change (1 / 2 : ℝ) < (Nat.primeCounting y : ℝ) * Real.log ((Real.log x) ^ (4 : ℕ)) /
      (Real.log x) ^ (4 : ℕ) at hpnt
    rw [Real.log_pow] at hpnt
    have hpnt' : (1 / 2 : ℝ) * (Real.log x) ^ (4 : ℕ) <
        (Nat.primeCounting y : ℝ) * ((4 : ℕ) * Real.log (Real.log x)) :=
      (lt_div_iff₀ (by positivity)).mp hpnt
    have h1 : (Real.log x) ^ (4 : ℕ) / (8 * Real.log (Real.log x)) ≤
        (Nat.primeCounting y : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      push_cast at hpnt'
      linarith
    have h2 : ((Real.log x) ^ (3 : ℕ) / 4) * (k₀ : ℝ) ≤
        (Real.log x) ^ (4 : ℕ) / (8 * Real.log (Real.log x)) := by
      calc
        ((Real.log x) ^ (3 : ℕ) / 4) * (k₀ : ℝ)
          ≤ ((Real.log x) ^ (3 : ℕ) / 4) * (Real.log x / (2 * Real.log (Real.log x))) :=
            mul_le_mul_of_nonneg_left hk0_le (by positivity)
        _ = (Real.log x) ^ (4 : ℕ) / (8 * Real.log (Real.log x)) := by ring
    exact h2.trans h1
  have hfiber_nat := card_image_prod_primes_mul_pow_ge P_y
    (fun _ hq ↦ (Finset.mem_filter.mp hq).2) k₀
  have hS_ge_pow : ((Real.log x) ^ (3 : ℕ) / 4) ^ k₀ ≤ (S_smooth.card : ℝ) := by
    have hfiber_real : (P_y.card : ℝ) ^ k₀ ≤ (S_smooth.card : ℝ) * (k₀ : ℝ) ^ k₀ := by
      exact_mod_cast hfiber_nat
    have hpow_le : (((Real.log x) ^ (3 : ℕ) / 4) * (k₀ : ℝ)) ^ k₀ ≤
        (S_smooth.card : ℝ) * (k₀ : ℝ) ^ k₀ :=
      (pow_le_pow_left₀ (by positivity) hPy_lower k₀).trans hfiber_real
    rw [mul_pow] at hpow_le
    exact le_of_mul_le_mul_right hpow_le (pow_pos hk0_pos k₀)
  have hpow_ge_x75 : x ^ (7 / 5 : ℝ) ≤ ((Real.log x) ^ (3 : ℕ) / 4) ^ k₀ := by
    have hbase_pos : 0 < (Real.log x) ^ (3 : ℕ) / 4 := by positivity
    have hlog_base : (29 / 10 : ℝ) * Real.log (Real.log x) ≤
        Real.log ((Real.log x) ^ (3 : ℕ) / 4) := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      push_cast
      linarith
    have hexp_ge : (7 / 5 : ℝ) * Real.log x ≤
        (k₀ : ℝ) * Real.log ((Real.log x) ^ (3 : ℕ) / 4) := by
      calc
        (7 / 5 : ℝ) * Real.log x ≤ (57 / 40 : ℝ) * Real.log x := by linarith
        _ = ((57 / 58 : ℝ) * (Real.log x / (2 * Real.log (Real.log x)))) *
              ((29 / 10 : ℝ) * Real.log (Real.log x)) := by
            field_simp; ring
        _ ≤ (k₀ : ℝ) * Real.log ((Real.log x) ^ (3 : ℕ) / 4) :=
            mul_le_mul hk0_ge_frac hlog_base (by positivity) hk0_pos.le
    calc
      x ^ (7 / 5 : ℝ) = Real.exp ((7 / 5 : ℝ) * Real.log x) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      _ ≤ Real.exp ((k₀ : ℝ) * Real.log ((Real.log x) ^ (3 : ℕ) / 4)) :=
          Real.exp_le_exp.mpr hexp_ge
      _ = ((Real.log x) ^ (3 : ℕ) / 4) ^ k₀ := by
          rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
  exact ⟨S_smooth, hS_range, hS_char, hpow_ge_x75.trans hS_ge_pow⟩

/-! ### 3. Multiplicative large sieve bound on exceptional primes -/

private theorem eventually_card_large_nonresidue_le (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∀ᶠ x : ℝ in atTop,
      (((primesCongruentOneBelow ℓ x).filter
        (fun p ↦ (Real.log x) ^ (4 : ℕ) <
          (Erdos980.leastNonresidue ℓ p : ℝ))).card : ℝ) ≤
          20 * x ^ (3 / 5 : ℝ) := by
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_smooth_set_exists] with
    x hx3 ⟨S_smooth, hS_range, hS_char, hS_card⟩
  let Q : ℕ := ⌈x⌉₊
  let N : ℕ := Q ^ 2
  have hx_pos : (0 : ℝ) < x := by linarith
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  let bad : Finset ℕ := (primesCongruentOneBelow ℓ x).filter
    (fun p ↦ (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ))
  let a : ℤ → ℂ := fun z ↦ if 0 < z ∧ z.toNat ∈ S_smooth then 1 else 0
  have hS_sub : S_smooth ⊆ Finset.Icc 1 N := fun n hn ↦
    Finset.mem_Icc.mpr (hS_range n hn)
  have ha_L2 :
      ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), ‖a z‖ ^ 2 =
        (S_smooth.card : ℝ) := by
    have hbij : ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), ‖a z‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, (if n ∈ S_smooth then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
        (fun n hn ↦ by
          rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun z hz ↦ by
          rcases Finset.mem_Ioc.mp hz with ⟨h1, h2⟩
          exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Int.toNat_of_nonneg (by omega)⟩)
        (fun n hn ↦ by
          have hn_pos : (0 : ℤ) < (n : ℤ) := by
            exact_mod_cast (Finset.mem_Icc.mp hn).1
          simp only [a, Int.toNat_natCast, hn_pos, true_and]
          by_cases hm : n ∈ S_smooth <;> simp [hm])
    rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hS_sub, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbad_sub : bad ⊆ Finset.Icc 1 Q := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_cong, _⟩
    rcases Finset.mem_filter.mp hp_cong with ⟨hp_below, _⟩
    rcases Nat.mem_primesBelow.mp hp_below with ⟨hp_lt, hp_pr⟩
    exact Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, hp_lt.le⟩
  have hbad_term : ∀ p ∈ bad,
      (S_smooth.card : ℝ) ^ 2 ≤
        ((p : ℝ) / p.totient) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
            ‖∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ z‖ ^ 2 := by
    intro p hp_bad
    rcases Finset.mem_filter.mp hp_bad with ⟨hp_cong, hgt⟩
    rcases Finset.mem_filter.mp hp_cong with ⟨hp_below, hmod⟩
    rcases Nat.mem_primesBelow.mp hp_below with ⟨_, hp_pr⟩
    obtain ⟨χ_p, hχ_prim, _, _, hχ_det⟩ :=
      exists_primitive_order_dirichletCharacter hℓ hp_pr hmod
    have hsum_char :
        ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ_p z =
          (S_smooth.card : ℂ) := by
      have hbij : ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ_p z =
          ∑ n ∈ Finset.Icc 1 N, (if n ∈ S_smooth then χ_p (n : ZMod p) else 0) := by
        symm
        refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
          (fun n hn ↦ by
            rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h ↦ Int.ofNat.inj h)
          (fun z hz ↦ by
            rcases Finset.mem_Ioc.mp hz with ⟨h1, h2⟩
            exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Int.toNat_of_nonneg (by omega)⟩)
          (fun n hn ↦ by
            have hn_pos : (0 : ℤ) < (n : ℤ) := by
              exact_mod_cast (Finset.mem_Icc.mp hn).1
            simp only [a, Int.toNat_natCast, Int.cast_natCast, hn_pos, true_and]
            by_cases hm : n ∈ S_smooth <;> simp [hm])
      rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hS_sub]
      have hones : ∀ n ∈ S_smooth, χ_p (n : ZMod p) = 1 :=
        fun n hn ↦ hS_char n hn hℓ hp_pr hmod hgt χ_p hχ_det
      rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hχ_mem :
        χ_p ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ_prim⟩
    have hsingle : (S_smooth.card : ℝ) ^ 2 ≤
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
          ‖∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ z‖ ^ 2 := by
      have hval : ‖∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ_p z‖ ^ 2 =
          (S_smooth.card : ℝ) ^ 2 := by
        rw [hsum_char, Complex.norm_natCast]
      rw [← hval]
      exact Finset.single_le_sum
        (f := fun χ : DirichletCharacter ℂ p ↦
          ‖∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ z‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hχ_mem
    have htot_pos : (0 : ℝ) < p.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hp_pr.pos)
    have hweight : (1 : ℝ) ≤ (p : ℝ) / p.totient :=
      (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le p))
    exact (one_mul ((S_smooth.card : ℝ) ^ 2)).symm.trans_le
      (mul_le_mul hweight hsingle (sq_nonneg _) (by positivity))
  have hls := LargeSieve.multiplicative_large_sieve hQ1 a 0 hN1
  rw [ha_L2] at hls
  have hsum_bad : (bad.card : ℝ) * (S_smooth.card : ℝ) ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (S_smooth.card : ℝ) := by
    calc
      (bad.card : ℝ) * (S_smooth.card : ℝ) ^ 2
        = ∑ _p ∈ bad, (S_smooth.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ bad, ((p : ℝ) / p.totient) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.IsPrimitive),
              ‖∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ z‖ ^ 2 :=
          Finset.sum_le_sum hbad_term
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
              ‖∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), a z * χ z‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun q _ _ ↦
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (S_smooth.card : ℝ) := hls
  have hQN_le : (Q : ℝ) ^ 2 + Real.pi * (N : ℝ) ≤ 20 * x ^ 2 := by
    have hQ_le : (Q : ℝ) ≤ 2 * x := by
      have h1 : (Q : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
      linarith
    have hQ2_le : (Q : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have hN_eq : (N : ℝ) = (Q : ℝ) ^ 2 := by dsimp [N]; push_cast; rfl
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    rw [hN_eq]
    nlinarith [sq_nonneg (Q : ℝ)]
  have hS_pos : 0 < (S_smooth.card : ℝ) :=
    (Real.rpow_pos_of_pos hx_pos (7 / 5)).trans_le hS_card
  have h1 : (bad.card : ℝ) * (S_smooth.card : ℝ) ≤ 20 * x ^ 2 := by
    have h2 : ((bad.card : ℝ) * (S_smooth.card : ℝ)) * (S_smooth.card : ℝ) ≤
        (20 * x ^ 2) * (S_smooth.card : ℝ) := by
      calc
        ((bad.card : ℝ) * (S_smooth.card : ℝ)) * (S_smooth.card : ℝ)
          = (bad.card : ℝ) * (S_smooth.card : ℝ) ^ 2 := by ring
        _ ≤ ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (S_smooth.card : ℝ) := hsum_bad
        _ ≤ (20 * x ^ 2) * (S_smooth.card : ℝ) :=
            mul_le_mul_of_nonneg_right hQN_le hS_pos.le
    exact le_of_mul_le_mul_right h2 hS_pos
  have hx2_split : x ^ 2 = x ^ (3 / 5 : ℝ) * x ^ (7 / 5 : ℝ) := by
    rw [← Real.rpow_add hx_pos, show (3 / 5 : ℝ) + 7 / 5 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h3 :
      (bad.card : ℝ) * x ^ (7 / 5 : ℝ) ≤
        (20 * x ^ (3 / 5 : ℝ)) * x ^ (7 / 5 : ℝ) := by
    calc
      (bad.card : ℝ) * x ^ (7 / 5 : ℝ)
        ≤ (bad.card : ℝ) * (S_smooth.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS_card (Nat.cast_nonneg _)
      _ ≤ 20 * x ^ 2 := h1
      _ = (20 * x ^ (3 / 5 : ℝ)) * x ^ (7 / 5 : ℝ) := by rw [hx2_split]; ring
  exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hx_pos (7 / 5))

/-! ### 4. Main large-nonresidue tail theorem -/

/-- Uniform large-nonresidue tail bound (`n_ℓ(p) > (Real.log x) ^ 4`):
for every prime `ℓ`, the contribution to
`∑ p ∈ primesCongruentOneBelow ℓ x, leastNonresidue ℓ p` from primes with
`(Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ)` is `o(x / Real.log x)`. -/
theorem tendsto_large_nonresidue_tail_zero (ℓ : ℕ) (hℓ : ℓ.Prime) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
        (fun p ↦ (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ)),
          (Erdos980.leastNonresidue ℓ p : ℝ)) * Real.log x / x)
      atTop (𝓝 0) := by
  obtain ⟨P₀, hP₀_bound⟩ := exists_burgess_leastNonresidue_bound
  let C₀ : ℝ := ((P₀ ^ 2 : ℕ) : ℝ)
  have hlim1 : Tendsto (fun x : ℝ ↦ C₀ * (Real.log x / x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simpa using h0.const_mul C₀
  have hlim2 :
      Tendsto (fun x : ℝ ↦ 40 * (Real.log x / x ^ (14 / 100 : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (14 / 100 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (r := 14 / 100) (by norm_num)).tendsto_div_nhds_zero
    simpa using h0.const_mul 40
  have hupper_lim : Tendsto
      (fun x : ℝ ↦ C₀ * (Real.log x / x) + 40 * (Real.log x / x ^ (14 / 100 : ℝ)))
      atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Real.log_nonneg hx1)) (by linarith)
  · filter_upwards [eventually_ge_atTop (3 : ℝ),
        eventually_card_large_nonresidue_le ℓ hℓ] with
      x hx3 hcard_bad
    let bad : Finset ℕ := (primesCongruentOneBelow ℓ x).filter
      (fun p ↦ (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ))
    have hx_pos : (0 : ℝ) < x := by linarith
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hsplit : ∑ p ∈ bad, (Erdos980.leastNonresidue ℓ p : ℝ) =
        (∑ p ∈ bad.filter (· < P₀), (Erdos980.leastNonresidue ℓ p : ℝ)) +
          ∑ p ∈ bad.filter (fun p ↦ ¬ p < P₀), (Erdos980.leastNonresidue ℓ p : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not bad (· < P₀)
        (fun p ↦ (Erdos980.leastNonresidue ℓ p : ℝ))).symm
    have hsmall_le :
        ∑ p ∈ bad.filter (· < P₀), (Erdos980.leastNonresidue ℓ p : ℝ) ≤ C₀ := by
      have hsub : bad.filter (· < P₀) ⊆ Finset.range P₀ := fun p hp ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      calc
        ∑ p ∈ bad.filter (· < P₀), (Erdos980.leastNonresidue ℓ p : ℝ)
          ≤ ∑ _p ∈ bad.filter (· < P₀), (P₀ : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rcases Finset.mem_filter.mp hp with ⟨hp_bad, hp_lt_P0⟩
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp_bad).1 with ⟨hp_below, hmod⟩
            have hp_pr : p.Prime := (Nat.mem_primesBelow.mp hp_below).2
            have hnr_lt : Erdos980.leastNonresidue ℓ p < p :=
              leastNonresidue_lt_prime hℓ.two_le hp_pr hmod
            exact_mod_cast (hnr_lt.trans hp_lt_P0).le
        _ = ((bad.filter (· < P₀)).card : ℝ) * (P₀ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P₀ : ℝ) * (P₀ : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hcard_le : (bad.filter (· < P₀)).card ≤ P₀ :=
              (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
            exact_mod_cast hcard_le
        _ = C₀ := by dsimp [C₀]; push_cast; ring
    have hlarge_le :
        ∑ p ∈ bad.filter (fun p ↦ ¬ p < P₀), (Erdos980.leastNonresidue ℓ p : ℝ) ≤
          40 * x ^ (86 / 100 : ℝ) := by
      calc
        ∑ p ∈ bad.filter (fun p ↦ ¬ p < P₀), (Erdos980.leastNonresidue ℓ p : ℝ)
          ≤ ∑ _p ∈ bad.filter (fun p ↦ ¬ p < P₀), (2 * x ^ (26 / 100 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rcases Finset.mem_filter.mp hp with ⟨hp_bad, hp_nlt⟩
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp_bad).1 with ⟨hp_below, hmod⟩
            rcases Nat.mem_primesBelow.mp hp_below with ⟨hp_lt_ceil, hp_pr⟩
            have hp_le_x : (p : ℝ) ≤ x := (Nat.lt_ceil.mp hp_lt_ceil).le
            have hburg_p := hP₀_bound hℓ hp_pr hmod (not_lt.mp hp_nlt)
            have hp_rpow : (p : ℝ) ^ (26 / 100 : ℝ) ≤ x ^ (26 / 100 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_x (by norm_num)
            have h1_rpow : (1 : ℝ) ≤ x ^ (26 / 100 : ℝ) :=
              Real.one_le_rpow hx1 (by norm_num)
            linarith
        _ = ((bad.filter (fun p ↦ ¬ p < P₀)).card : ℝ) * (2 * x ^ (26 / 100 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (bad.card : ℝ) * (2 * x ^ (26 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
        _ ≤ (20 * x ^ (3 / 5 : ℝ)) * (2 * x ^ (26 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_bad (by positivity)
        _ = 40 * (x ^ (3 / 5 : ℝ) * x ^ (26 / 100 : ℝ)) := by ring
        _ = 40 * x ^ (86 / 100 : ℝ) := by
            rw [← Real.rpow_add hx_pos]
            norm_num
    have hsum_le : ∑ p ∈ bad, (Erdos980.leastNonresidue ℓ p : ℝ) ≤
        C₀ + 40 * x ^ (86 / 100 : ℝ) := by
      rw [hsplit]
      exact add_le_add hsmall_le hlarge_le
    have hx_split : x = x ^ (86 / 100 : ℝ) * x ^ (14 / 100 : ℝ) := by
      rw [← Real.rpow_add hx_pos, show (86 / 100 : ℝ) + 14 / 100 = 1 by norm_num, Real.rpow_one]
    have hx86_ne : x ^ (86 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    calc
      (∑ p ∈ bad, (Erdos980.leastNonresidue ℓ p : ℝ)) * Real.log x / x
        ≤ (C₀ + 40 * x ^ (86 / 100 : ℝ)) * Real.log x / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le hlog_nn) hx_pos.le
      _ = C₀ * (Real.log x / x) + (40 * x ^ (86 / 100 : ℝ)) * Real.log x / x := by ring
      _ = C₀ * (Real.log x / x) + 40 * (Real.log x / x ^ (14 / 100 : ℝ)) := by
          congr 1
          have hdenom : (40 * x ^ (86 / 100 : ℝ)) * Real.log x / x =
              (40 * x ^ (86 / 100 : ℝ)) * Real.log x /
                (x ^ (86 / 100 : ℝ) * x ^ (14 / 100 : ℝ)) :=
            congrArg ((40 * x ^ (86 / 100 : ℝ)) * Real.log x / ·) hx_split
          rw [hdenom]
          field_simp [hx86_ne]

end JSP000813
