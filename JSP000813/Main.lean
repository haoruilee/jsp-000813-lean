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
public import JSP000813.LargeTail
public import JSP000813.MediumTail
public import JSP000813.TruncatedMain

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Main Theorems for JSP-000813 (Erdős Problem #980)

Combines the truncated complete-splitting main term (`JSP000813.TruncatedMain`),
the medium-window fourth-moment tail bound (`JSP000813.MediumTail`), and the large-sieve +
Burgess tail bound (`JSP000813.LargeTail`) via prime-divisor monotonicity $\ell = k.\mathrm{minFac}$
to prove:

1. `Erdos980.erdos_980` (`∀ k ≥ 2`, Elliott 1967 `[El67b]`):
   $\exists c > 0,\ \mathrm{residueSum}\ k \sim c x / \log x$.
2. `Erdos980.erdos_980.variants.erdos_two` ($k = 2$, Erdős 1961 `[Er61e]`):
   $\mathrm{residueSum}\ 2 \sim \left(\sum_{i=0}^\infty p_i / 2^{i+1}\right) x / \log x$.
-/

@[expose] public section

open Filter Asymptotics Finset
open scoped Topology

namespace JSP000813

/-- Combined uniform tail bound for arbitrary $k \ge 2$: for every $\varepsilon > 0$, there exists
$R_0 : \mathbb{N}$ such that for all $R \ge R_0$, eventually as $x \to \infty$,
`0 ≤ (Erdos980.residueSum k x - truncatedResidueSum k R x) * Real.log x / x ≤ ε`. -/
theorem exists_uniform_tail_residueSum (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ᶠ x : ℝ in atTop,
      0 ≤ (Erdos980.residueSum k x - truncatedResidueSum k R x) * Real.log x / x ∧
        (Erdos980.residueSum k x - truncatedResidueSum k R x) * Real.log x / x ≤ ε := by
  set ℓ := k.minFac
  have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ k := Nat.minFac_dvd k
  obtain ⟨Y₀, hmed⟩ := exists_medium_nonresidue_tail_le ℓ hℓ_pr (half_pos hε)
  have hlarge := tendsto_large_nonresidue_tail_zero ℓ hℓ_pr
  have hlarge_ev : ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
        (fun p ↦ (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ)),
          (Erdos980.leastNonresidue ℓ p : ℝ)) * Real.log x / x < ε / 2 :=
    (tendsto_order.mp hlarge).2 (ε / 2) (half_pos hε)
  have hnth_ge : ∀ R : ℕ, R ≤ Nat.nth Nat.Prime R :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le
  refine ⟨Y₀, fun R hR ↦ ?_⟩
  have hY : Y₀ ≤ Nat.nth Nat.Prime R := le_trans hR (hnth_ge R)
  filter_upwards [hmed (Nat.nth Nat.Prime R) hY, hlarge_ev,
    eventually_gt_atTop (1 : ℝ)] with x hmed_x hlarge_x hx1
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  obtain ⟨hsub_nn, hsub_le⟩ := residueSum_sub_truncatedResidueSum_bounds k R x
  refine ⟨div_nonneg (mul_nonneg hsub_nn hlog_pos.le) hx_pos.le, ?_⟩
  have hdom_le :
      (∑ p ∈ (primesCongruentOneBelow k x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue k p : ℝ)),
          (Erdos980.leastNonresidue k p : ℝ)) ≤
        ∑ p ∈ (primesCongruentOneBelow ℓ x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ)),
          (Erdos980.leastNonresidue ℓ p : ℝ) := by
    have hsub_set :
        (primesCongruentOneBelow k x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue k p : ℝ)) ⊆
        (primesCongruentOneBelow ℓ x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpk, hgt⟩
      rcases Finset.mem_filter.mp hpk with ⟨hp_below, hmodk⟩
      have hp_pr : p.Prime := (Nat.mem_primesBelow.mp hp_below).2
      obtain ⟨hmodℓ, hle_nr⟩ :=
        mod_eq_one_and_leastNonresidue_le_of_dvd hℓ_pr.two_le hℓ_dvd hp_pr hmodk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hp_below, hmodℓ⟩,
          hgt.trans_le (by exact_mod_cast hle_nr)⟩
    calc
      ∑ p ∈ (primesCongruentOneBelow k x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue k p : ℝ)),
          (Erdos980.leastNonresidue k p : ℝ)
        ≤ ∑ p ∈ (primesCongruentOneBelow k x).filter
            (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue k p : ℝ)),
            (Erdos980.leastNonresidue ℓ p : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hp_below, hmodk⟩
          have hp_pr : p.Prime := (Nat.mem_primesBelow.mp hp_below).2
          exact_mod_cast
            (mod_eq_one_and_leastNonresidue_le_of_dvd hℓ_pr.two_le hℓ_dvd hp_pr hmodk).2
      _ ≤ ∑ p ∈ (primesCongruentOneBelow ℓ x).filter
            (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ)),
            (Erdos980.leastNonresidue ℓ p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ ↦ Nat.cast_nonneg _
  set S_all := (primesCongruentOneBelow ℓ x).filter
    (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ))
  have hsplit :
      (∑ p ∈ S_all, (Erdos980.leastNonresidue ℓ p : ℝ)) ≤
        (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) ∧
            (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ)),
          (Erdos980.leastNonresidue ℓ p : ℝ)) +
        (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
          (fun p ↦ (Real.log x) ^ (4 : ℕ) < (Erdos980.leastNonresidue ℓ p : ℝ)),
          (Erdos980.leastNonresidue ℓ p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_all
      (fun p ↦ (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ))]
    refine add_le_add ?_ ?_
    · apply le_of_eq
      congr 1; ext p
      simp only [S_all, Finset.mem_filter, and_assoc]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ Nat.cast_nonneg _)
      rcases Finset.mem_filter.mp hp with ⟨hpS, hnot⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1, lt_of_not_ge hnot⟩
  have hmed_norm :
      (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
        (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) ∧
          (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ)),
        (Erdos980.leastNonresidue ℓ p : ℝ)) * Real.log x / x ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hmed_x (div_nonneg hlog_pos.le hx_pos.le)
    have hrhs : ε / 2 * (x / Real.log x) * (Real.log x / x) = ε / 2 := by
      field_simp [hx_pos.ne', hlog_pos.ne']
    calc
      _ = (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
            (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) ∧
              (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ)),
            (Erdos980.leastNonresidue ℓ p : ℝ)) * (Real.log x / x) := by ring
      _ ≤ ε / 2 := hmul.trans_eq hrhs
  have htot_le := (hsub_le.trans hdom_le).trans hsplit
  have htot_div := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right htot_le hlog_pos.le) hx_pos.le
  rw [add_mul, add_div] at htot_div
  linarith

/-- Normalized limit form of `Erdos980.erdos_980`: for every $k \ge 2$, there exists
$c \ge 2 / \varphi(k) > 0$ such that `Erdos980.residueSum k x * Real.log x / x → c`. -/
theorem exists_tendsto_residueSum_mul_log_div (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 2 / (Nat.totient k : ℝ) ≤ c ∧ 0 < c ∧
      Tendsto (fun x : ℝ ↦ Erdos980.residueSum k x * Real.log x / x) atTop (𝓝 c) := by
  let cSeq : ℕ → ℝ := fun R ↦ Classical.choose (exists_tendsto_truncatedResidueSum k hk R)
  have hc_ge : ∀ R : ℕ, 2 / (Nat.totient k : ℝ) ≤ cSeq R :=
    fun R ↦ (Classical.choose_spec (exists_tendsto_truncatedResidueSum k hk R)).1
  have hc_lim : ∀ R : ℕ,
      Tendsto (fun x : ℝ ↦ truncatedResidueSum k R x * Real.log x / x) atTop (𝓝 (cSeq R)) :=
    fun R ↦ (Classical.choose_spec (exists_tendsto_truncatedResidueSum k hk R)).2
  have hcauchy : CauchySeq cSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R₀, htail⟩ := exists_uniform_tail_residueSum k hk (show 0 < ε / 4 by positivity)
    refine ⟨R₀, fun R₁ hR₁ R₂ hR₂ ↦ ?_⟩
    have ht1 := (tendsto_order.mp (hc_lim R₁)).1 (cSeq R₁ - ε / 8) (by linarith)
    have ht1' := (tendsto_order.mp (hc_lim R₁)).2 (cSeq R₁ + ε / 8) (by linarith)
    have ht2 := (tendsto_order.mp (hc_lim R₂)).1 (cSeq R₂ - ε / 8) (by linarith)
    have ht2' := (tendsto_order.mp (hc_lim R₂)).2 (cSeq R₂ + ε / 8) (by linarith)
    obtain ⟨x, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, ⟨hu1_nn, hu1_le⟩, ⟨hu2_nn, hu2_le⟩⟩ :=
      (((ht1.and ht1').and (ht2.and ht2')).and
        ((htail R₁ hR₁).and (htail R₂ hR₂))).exists
    rw [Real.dist_eq, abs_lt]
    have hdecomp :
        (Erdos980.residueSum k x - truncatedResidueSum k R₁ x) * Real.log x / x -
          (Erdos980.residueSum k x - truncatedResidueSum k R₂ x) * Real.log x / x =
        truncatedResidueSum k R₂ x * Real.log x / x -
          truncatedResidueSum k R₁ x * Real.log x / x := by ring
    constructor <;> linarith
  obtain ⟨c, hc_conv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hc_low : 2 / (Nat.totient k : ℝ) ≤ c :=
    ge_of_tendsto' hc_conv hc_ge
  have htot_pos : (0 : ℝ) < (Nat.totient k : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  refine ⟨c, hc_low, lt_of_lt_of_le (by positivity) hc_low, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, htail⟩ := exists_uniform_tail_residueSum k hk (show 0 < ε / 3 by positivity)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hc_conv) (ε / 3) (by positivity))
  let R := max R₀ R₁
  have hcR_dist : |cSeq R - c| < ε / 3 := by
    simpa [Real.dist_eq] using hR₁ R (le_max_right R₀ R₁)
  filter_upwards [htail R (le_max_left R₀ R₁),
    (Metric.tendsto_nhds.mp (hc_lim R)) (ε / 3) (by positivity)] with x ⟨ht_nn, ht_le⟩ hxR
  rw [Real.dist_eq] at hxR ⊢
  rw [abs_lt] at hcR_dist hxR ⊢
  have hadd :
      Erdos980.residueSum k x * Real.log x / x =
        truncatedResidueSum k R x * Real.log x / x +
          (Erdos980.residueSum k x - truncatedResidueSum k R x) * Real.log x / x := by ring
  constructor <;> linarith

/-- Normalized limit form of `Erdos980.erdos_980.variants.erdos_two`. -/
theorem tendsto_residueSum_two_mul_log_div :
    Tendsto (fun x : ℝ ↦ Erdos980.residueSum 2 x * Real.log x / x) atTop
      (𝓝 (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, htail⟩ := exists_uniform_tail_residueSum 2 le_rfl (show 0 < ε / 3 by positivity)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp tendsto_erdos_two_truncated_const) (ε / 3) (by positivity))
  let R := max R₀ R₁
  have hcR_dist := hR₁ R (le_max_right R₀ R₁)
  rw [Real.dist_eq, abs_lt] at hcR_dist
  filter_upwards [htail R (le_max_left R₀ R₁),
    (Metric.tendsto_nhds.mp (tendsto_truncatedResidueSum_two R)) (ε / 3) (by positivity)]
    with x ⟨ht_nn, ht_le⟩ hxR
  rw [Real.dist_eq, abs_lt] at hxR ⊢
  have hadd :
      Erdos980.residueSum 2 x * Real.log x / x =
        truncatedResidueSum 2 R x * Real.log x / x +
          (Erdos980.residueSum 2 x - truncatedResidueSum 2 R x) * Real.log x / x := by ring
  constructor <;> linarith

/-- Helper converting `Tendsto (fun x ↦ f x * Real.log x / x) atTop (𝓝 c)` with `c ≠ 0`
into `f ~[atTop] fun x ↦ c * x / Real.log x`. -/
theorem isEquivalent_of_tendsto_mul_log_div {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun x : ℝ ↦ f x * Real.log x / x) atTop (𝓝 c)) :
    f ~[atTop] fun x ↦ c * x / Real.log x := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hdiv : Tendsto (fun x : ℝ ↦ (f x * Real.log x / x) / c) atTop (𝓝 (c / c)) :=
    h.div_const c
  rw [div_self hc] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  dsimp
  field_simp [hc, hx0, hlog0]

/-- Positivity of Erdős's explicit $k = 2$ series $\sum_{i=0}^\infty p_i / 2^{i+1} > 0$. -/
theorem erdos_two_const_pos :
    0 < ∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1) := by
  have h0 : (0 : ℝ) < (Nat.nth Nat.Prime 0 : ℝ) / 2 ^ (0 + 1) := by
    have hp0 : 0 < Nat.nth Nat.Prime 0 := (Nat.prime_nth_prime 0).pos
    positivity
  exact lt_of_lt_of_le h0 (summable_erdos_two_series.le_tsum 0 fun i _ ↦ by positivity)

end JSP000813

namespace Erdos980

/--
Let $k\geq 2$ and $n_k(p)$ denote the least $k$th power nonresidue of $p$. Is it true that
$$\sum_{p<x} n_k(p)\sim c_k \frac{x}{\log x}$$
for some constant $c_k>0$?

Erdős [Er65b] asked this; it is true, and was proved by Elliott [El67b]. As in [El67b], the sum
is over the primes $p \equiv 1 \pmod k$ (for each of which a $k$th power nonresidue exists).
-/
theorem erdos_980 (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ), residueSum k ~[atTop] fun x ↦ c * x / Real.log x := by
  obtain ⟨c, _, hc_pos, hlim⟩ := JSP000813.exists_tendsto_residueSum_mul_log_div k hk
  exact ⟨c, hc_pos, JSP000813.isEquivalent_of_tendsto_mul_log_div hc_pos.ne' hlim⟩

/--
Erdős [Er61e] proved this when $k=2$, with
$$c_2=\sum_{k=1}^\infty \frac{p_k}{2^k},$$
where $p_k$ is the $k$th prime; the sum is over the odd primes $p < x$ [MaPo11, (1.1)].
-/
theorem erdos_980.variants.erdos_two :
    residueSum 2 ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x :=
  JSP000813.isEquivalent_of_tendsto_mul_log_div
    JSP000813.erdos_two_const_pos.ne'
    JSP000813.tendsto_residueSum_two_mul_log_div

end Erdos980
