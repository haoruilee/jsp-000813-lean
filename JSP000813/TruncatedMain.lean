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
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.WeakPNT
import PaperLib.NumberTheory.Prime.PowerResidueDensity.RelativePrimeDensity
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Truncated Main Term and Complete-Splitting Densities for JSP-000813 (Erdős Problem #980)

Defines the $p_R$-truncated nonresidue sum `truncatedResidueSum k R x` over primes
$p < \lceil x \rceil_+$ with $p \equiv 1 \pmod k$ and proves:

1. `residueSum_sub_truncatedResidueSum_bounds`: pointwise nonnegativity and tail-sum upper bound
   for `Erdos980.residueSum k x - truncatedResidueSum k R x`.
2. `exists_tendsto_truncatedResidueSum`: for every $k \ge 2$ and $R \in \mathbb{N}$,
   `truncatedResidueSum k R x * log x / x` converges as $x \to \infty$ to a constant
   $c_{k, R} \ge 2 / \varphi(k)$, via complete-splitting natural density in the splitting field of
   $f_{k, j}(X) = (X^k - 1)\prod_{i < j} (X^k - p_i)$.
3. `summable_erdos_two_series`, `tendsto_erdos_two_truncated_const`, and
   `tendsto_truncatedResidueSum_two`: summability of Erdős's $k = 2$ constant
   $\sum_{i=0}^\infty p_i / 2^{i+1}$ and exact evaluation of the $k = 2$ truncated limit via the
   prime-radicand multiquadratic Galois group $\mathrm{Gal}(\mathbb{Q}(\sqrt{p_0}, \dots,
   \sqrt{p_{j-1}})/\mathbb{Q}) \simeq (\mathbb{Z}/2\mathbb{Z})^j$.
-/

@[expose] public section

open Asymptotics Filter Finset Polynomial NumberField
open scoped Topology symmDiff NumberField Pointwise
open IsDedekindDomain (HeightOneSpectrum)

namespace JSP000813

/-- Truncated nonresidue sum `∑_{p < ⌈x⌉₊, p ≡ 1 (mod k)} min (n_k(p)) (p_R)`,
where `p_R = Nat.nth Nat.Prime R` (with `p_0 = 2, p_1 = 3, ...`). -/
noncomputable def truncatedResidueSum (k R : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ primesCongruentOneBelow k x,
    ((min (Erdos980.leastNonresidue k p) (Nat.nth Nat.Prime R) : ℕ) : ℝ)

/-- Pointwise decomposition of `Erdos980.residueSum k x - truncatedResidueSum k R x`
showing it is nonnegative and bounded above by the unclipped tail sum over
`Erdos980.leastNonresidue k p > Nat.nth Nat.Prime R`. -/
theorem residueSum_sub_truncatedResidueSum_bounds (k R : ℕ) (x : ℝ) :
    0 ≤ Erdos980.residueSum k x - truncatedResidueSum k R x ∧
      Erdos980.residueSum k x - truncatedResidueSum k R x ≤
        ∑ p ∈ (primesCongruentOneBelow k x).filter
          (fun p ↦ (Nat.nth Nat.Prime R : ℝ) < (Erdos980.leastNonresidue k p : ℝ)),
          (Erdos980.leastNonresidue k p : ℝ) := by
  rw [residueSum_eq, truncatedResidueSum, ← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun p _ ↦ ?_
    have hle : min (Erdos980.leastNonresidue k p) (Nat.nth Nat.Prime R) ≤
        Erdos980.leastNonresidue k p := min_le_left _ _
    have hle' : ((min (Erdos980.leastNonresidue k p) (Nat.nth Nat.Prime R) : ℕ) : ℝ) ≤
        (Erdos980.leastNonresidue k p : ℝ) := Nat.cast_le.mpr hle
    linarith
  · rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with hgt
    · have hnn : (0 : ℝ) ≤ ((min (Erdos980.leastNonresidue k p) (Nat.nth Nat.Prime R) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · have hle : Erdos980.leastNonresidue k p ≤ Nat.nth Nat.Prime R := by
        exact_mod_cast not_lt.mp hgt
      rw [min_eq_left hle, sub_self]

/-! ### Telescoping identity along prime thresholds -/

private lemma le_nth_prime_of_prime_lt_succ {n R : ℕ} (hn : n.Prime)
    (hlt : n < Nat.nth Nat.Prime (R + 1)) : n ≤ Nat.nth Nat.Prime R := by
  have hstrict := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcnt_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime n) = n := Nat.nth_count hn
  rw [← hcnt_eq] at hlt ⊢
  have hcnt_lt : Nat.count Nat.Prime n < R + 1 := hstrict.lt_iff_lt.mp hlt
  exact hstrict.monotone (Nat.lt_succ_iff.mp hcnt_lt)

private lemma min_prime_nth_eq_telescoping {n : ℕ} (hn : n.Prime) (R : ℕ) :
    ((min n (Nat.nth Nat.Prime R) : ℕ) : ℝ) =
      2 + ∑ j ∈ Finset.Icc 1 R,
        if Nat.nth Nat.Prime j ≤ n then
          ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ))
        else 0 := by
  induction R with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero, Nat.nth_prime_zero_eq_two, min_eq_right hn.two_le]
    norm_num
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ R + 1), ← add_assoc, ← ih]
    simp only [Nat.add_sub_cancel]
    by_cases hle : Nat.nth Nat.Prime (R + 1) ≤ n
    · have hleR : Nat.nth Nat.Prime R ≤ n :=
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self R)).le.trans hle
      simp only [hle, ↓reduceIte, min_eq_right hle, min_eq_right hleR]
      ring
    · have hlt : n < Nat.nth Nat.Prime (R + 1) := not_le.mp hle
      have hleR : n ≤ Nat.nth Nat.Prime R := le_nth_prime_of_prime_lt_succ hn hlt
      simp only [hle, ↓reduceIte, add_zero, min_eq_left hlt.le, min_eq_left hleR]

private def tailPrimeSet (k j : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ p % k = 1 ∧ Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue k p}

private lemma truncatedResidueSum_eq_telescoping {k : ℕ} (hk : 2 ≤ k) (R : ℕ) (x : ℝ) :
    truncatedResidueSum k R x =
      2 * ((primesCongruentOneBelow k x).card : ℝ) +
        ∑ j ∈ Finset.Icc 1 R,
          ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) *
            (((Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
              Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue k p)).card : ℝ) := by
  rw [truncatedResidueSum]
  have hpoint : ∀ p ∈ primesCongruentOneBelow k x,
      ((min (Erdos980.leastNonresidue k p) (Nat.nth Nat.Prime R) : ℕ) : ℝ) =
        2 + ∑ j ∈ Finset.Icc 1 R,
          if Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue k p then
            ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ))
          else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_below, hmod⟩
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp_below).2
    exact min_prime_nth_eq_telescoping (prime_leastNonresidue hk hpp hmod) R
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ (2 : ℝ), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [primesCongruentOneBelow, Finset.filter_filter]

/-! ### Relative prime density to `Nat.primesBelow ⌈x⌉₊` asymptotics -/

private lemma abs_card_primesBelow_ceil_sub_Icc_floor_le (S : Set ℕ) [DecidablePred (· ∈ S)]
    {x : ℝ} (hx : 1 ≤ x) :
    |(((Nat.primesBelow ⌈x⌉₊).filter (· ∈ S)).card : ℝ) -
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ)| ≤ 1 := by
  set A := (Nat.primesBelow ⌈x⌉₊).filter (· ∈ S)
  set B := (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)
  have hx0 : 0 ≤ x := by linarith
  have hsub : A ⊆ B := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_below, hpS⟩
    rcases Nat.mem_primesBelow.mp hp_below with ⟨hlt_ceil, hpp⟩
    have hlt_x : (p : ℝ) < x := Nat.lt_ceil.mp hlt_ceil
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, (Nat.le_floor_iff hx0).mpr hlt_x.le⟩, hpS, hpp⟩
  have hdiff_sub : B \ A ⊆ {⌊x⌋₊} := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpA⟩
    rcases Finset.mem_filter.mp hpB with ⟨hpIcc, hpS, hpp⟩
    have hle_fl : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hpIcc).2
    have hnot_lt_ceil : ¬ (p < ⌈x⌉₊) := fun hlt ↦
      hpA (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt, hpp⟩, hpS⟩)
    have hge_x : x ≤ (p : ℝ) := not_lt.mp (mt Nat.lt_ceil.mpr hnot_lt_ceil)
    have hfl_le : ⌊x⌋₊ ≤ p := by
      have : (⌊x⌋₊ : ℝ) ≤ (p : ℝ) := (Nat.floor_le hx0).trans hge_x
      exact_mod_cast this
    exact Finset.mem_singleton.mpr (le_antisymm hle_fl hfl_le)
  have hle1 : A.card ≤ B.card := Finset.card_le_card hsub
  have hle2 : B.card ≤ A.card + 1 := by
    have hsdiff : (B \ A).card ≤ 1 := (Finset.card_le_card hdiff_sub).trans (by simp)
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have h1' : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hle1
  have h2' : (B.card : ℝ) ≤ (A.card : ℝ) + 1 := by exact_mod_cast hle2
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_primeCounting_floor_mul_log_div :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have heq := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne')).mp Nat.isEquivalent_primeCounting
  refine heq.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  rw [Pi.div_apply, div_div_eq_mul_div]

private lemma tendsto_primesBelow_ceil_of_hasRelativePrimeDensity {S : Set ℕ}
    [DecidablePred (· ∈ S)] {δ : ℝ} (hS : PaperLib.Nat.HasRelativePrimeDensity S δ) :
    Tendsto (fun x : ℝ ↦ (((Nat.primesBelow ⌈x⌉₊).filter (· ∈ S)).card : ℝ) * Real.log x / x)
      atTop (𝓝 δ) := by
  rw [PaperLib.Nat.hasRelativePrimeDensity_def] at hS
  have hfl : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun x hx ↦ Nat.le_floor hx⟩
  have hratio_raw := hS.comp hfl
  have hratio : Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ) /
          (Nat.primeCounting ⌊x⌋₊ : ℝ))
      atTop (𝓝 δ) := by
    refine hratio_raw.congr fun x ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    · congr 2; ext p; simp only [Finset.mem_filter]
    · rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  have hprod := hratio.mul tendsto_primeCounting_floor_mul_log_div
  rw [mul_one] at hprod
  have hIcc : Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ) * Real.log x / x)
      atTop (𝓝 δ) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx2
    have hpi_pos : (0 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
      exact_mod_cast PaperLib.Nat.one_le_card_filter_prime_Icc hfl2
    field_simp
  have hlog_zero : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have herr : Tendsto
      (fun x : ℝ ↦
        ((((Nat.primesBelow ⌈x⌉₊).filter (· ∈ S)).card : ℝ) -
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S ∧ p.Prime)).card : ℝ)) * Real.log x / x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog_zero
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have habs := abs_card_primesBelow_ceil_sub_Icc_floor_le S hx1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlog_pos, abs_of_pos hx_pos]
    refine div_le_div_of_nonneg_right ?_ hx_pos.le
    nlinarith
  have hsum := hIcc.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  ring

private lemma tendsto_primesCongruentOneBelow_mul_log_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦ ((primesCongruentOneBelow k x).card : ℝ) * Real.log x / x)
      atTop (𝓝 (1 / (Nat.totient k : ℝ))) := by
  have : NeZero k := ⟨by omega⟩
  have hmod := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := k) (a := 1)
    (Nat.coprime_one_left k)
  let S₀ : Set ℕ := {p : ℕ | p % k = 1}
  have hIcc_eq : ∀ x : ℝ,
      (Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD k]) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S₀ ∧ p.Prime) := by
    intro x
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, S₀, Set.mem_ofPred_eq,
      Nat.ModEq, Nat.mod_eq_of_lt hk]
    exact ⟨fun ⟨⟨h1, h2⟩, hp, hm⟩ ↦ ⟨⟨by omega, h2⟩, hm, hp⟩,
      fun ⟨⟨h1, h2⟩, hm, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp, hm⟩⟩
  have hIcc : Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S₀ ∧ p.Prime)).card : ℝ) * Real.log x / x)
      atTop (𝓝 (1 / (Nat.totient k : ℝ))) := by
    rw [one_div]
    exact hmod.congr fun x ↦ by rw [hIcc_eq x]
  have hlog_zero : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have herr : Tendsto
      (fun x : ℝ ↦
        ((((Nat.primesBelow ⌈x⌉₊).filter (· ∈ S₀)).card : ℝ) -
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ S₀ ∧ p.Prime)).card : ℝ)) * Real.log x / x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog_zero
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have habs := abs_card_primesBelow_ceil_sub_Icc_floor_le S₀ hx1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlog_pos, abs_of_pos hx_pos]
    refine div_le_div_of_nonneg_right ?_ hx_pos.le
    nlinarith
  have hsum := hIcc.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  have hpb : (Nat.primesBelow ⌈x⌉₊).filter (· ∈ S₀) = primesCongruentOneBelow k x := rfl
  rw [hpb]
  ring

/-! ### Complete-splitting natural density in Galois number fields over `ℚ` -/

private lemma hasNaturalDensity_frobeniusPrimeSet_one_rat (L : Type*) [Field L] [NumberField L]
    [Algebra ℚ L] [IsGalois ℚ L] :
    NumberField.Set.HasNaturalDensity (NumberField.Chebotarev.frobeniusPrimeSet ℚ L 1)
      (1 / (Module.finrank ℚ L : ℝ)) := by
  have hmaps : ∀ 𝔓 ∈ (Set.univ : Set (HeightOneSpectrum (𝓞 L))),
      𝔓.asIdeal.inertiaDeg (𝓞 ℚ) = 1 →
        𝔓.under (𝓞 ℚ) ∉ (NumberField.Chebotarev.ramifiedPrimes ℚ L :
          Set (HeightOneSpectrum (𝓞 ℚ))) →
        𝔓.under (𝓞 ℚ) ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L 1 := by
    intro 𝔓 _ hdeg hram
    rw [Finset.mem_coe, NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hram
    exact (NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one hram
      𝔓.asIdeal).mpr hdeg
  have hfiber : ∀ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L 1 \
        (NumberField.Chebotarev.ramifiedPrimes ℚ L : Set (HeightOneSpectrum (𝓞 ℚ))),
      Nat.card {𝔓 : HeightOneSpectrum (𝓞 L) //
        𝔓.under (𝓞 ℚ) = 𝔭 ∧ 𝔓 ∈ (Set.univ : Set (HeightOneSpectrum (𝓞 L))) ∧
          𝔓.asIdeal.inertiaDeg (𝓞 ℚ) = 1} = Module.finrank ℚ L := by
    intro 𝔭 h𝔭
    have hdiv : ∀ 𝔓 : HeightOneSpectrum (𝓞 L),
        (𝔓.under (𝓞 ℚ) = 𝔭 ∧ 𝔓 ∈ (Set.univ : Set (HeightOneSpectrum (𝓞 L))) ∧
          𝔓.asIdeal.inertiaDeg (𝓞 ℚ) = 1) ↔
        𝔓.asIdeal ∣ Ideal.map (algebraMap (𝓞 ℚ) (𝓞 L)) 𝔭.asIdeal := by
      intro 𝔓
      simp only [Set.mem_univ, true_and]
      rw [← Ideal.liesOver_iff_dvd_map 𝔓.isPrime.ne_top, ← HeightOneSpectrum.under_eq_iff_liesOver]
      refine and_iff_left_of_imp ?_
      rintro rfl
      exact NumberField.Chebotarev.inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one h𝔭.1 𝔓.asIdeal
    rw [Nat.card_congr ((Equiv.subtypeEquivRight hdiv).trans
      (HeightOneSpectrum.equivPrimesOver (𝓞 L) 𝔭.ne_bot)), Nat.card_coe_set_eq]
    exact NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp h𝔭.1
  exact (NumberField.Set.hasNaturalDensity_contraction (K := ℚ) (E := L) (T := Set.univ)
    (NumberField.Set.hasNaturalDensity_of_finite
      (NumberField.Chebotarev.ramifiedPrimes ℚ L).finite_toSet)
    hmaps Module.finrank_pos.ne' hfiber).mp NumberField.Set.hasNaturalDensity_univ

private def splitsInFieldSet (L : Type*) [Field L] [Algebra ℚ L] : Set ℕ :=
  {p : ℕ | p.Prime ∧ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = Module.finrank ℚ L}

private lemma hasRelativePrimeDensity_splitsInFieldSet (L : Type*) [Field L] [NumberField L]
    [Algebra ℚ L] [IsGalois ℚ L] :
    PaperLib.Nat.HasRelativePrimeDensity (splitsInFieldSet L)
      (1 / (Module.finrank ℚ L : ℝ)) := by
  rw [PaperLib.Nat.hasRelativePrimeDensity_iff_hasNaturalDensity_rat]
  have hset : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ splitsInFieldSet L} =
      NumberField.Chebotarev.frobeniusPrimeSet ℚ L 1 := by
    rw [NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank]
    ext v
    simp only [Set.mem_ofPred_eq, splitsInFieldSet]
    have hv_pr : (Ideal.absNorm v.asIdeal).Prime :=
      (Rat.HeightOneSpectrum.absNorm_asIdeal v).symm ▸ Rat.HeightOneSpectrum.prime_natGenerator v
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
    have := hQp
    have := hQo
    have : Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) :=
      Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
    have hpo : v.asIdeal.primesOver (𝓞 L) =
        (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 L) := by
      have h1 := Ideal.primesOver_under_ringOfIntegers_rat_eq (S := 𝓞 L)
        (p := Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) Q
      rwa [← Q.over_def v.asIdeal] at h1
    rw [hpo]
    exact ⟨And.right, fun h ↦ ⟨hv_pr, h⟩⟩
  rw [hset]
  exact hasNaturalDensity_frobeniusPrimeSet_one_rat L

/-! ### Complete splitting of binomial-product splitting fields -/

private noncomputable def binomProdRat (k : ℕ) (s : Finset ℤ) : ℚ[X] :=
  ∏ c ∈ s, (X ^ k - C (c : ℚ))

private lemma separable_binomProdRat {k : ℕ} (hk : 1 ≤ k) {s : Finset ℤ}
    (hs0 : ∀ c ∈ s, c ≠ 0) : (binomProdRat k s).Separable := by
  refine Polynomial.separable_prod' (fun c₁ _ c₂ _ hne ↦ ?_) (fun c hc ↦ ?_)
  · have hd : (c₂ : ℚ) - (c₁ : ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne (Int.cast_injective h.symm)
    refine ⟨C ((c₂ : ℚ) - (c₁ : ℚ))⁻¹, -C ((c₂ : ℚ) - (c₁ : ℚ))⁻¹, ?_⟩
    have hcalc : C ((c₂ : ℚ) - (c₁ : ℚ))⁻¹ * (X ^ k - C (c₁ : ℚ)) +
        -C ((c₂ : ℚ) - (c₁ : ℚ))⁻¹ * (X ^ k - C (c₂ : ℚ)) =
        C ((c₂ : ℚ) - (c₁ : ℚ))⁻¹ * (C (c₂ : ℚ) - C (c₁ : ℚ)) := by ring
    rw [hcalc, ← C_sub, ← C_mul, inv_mul_cancel₀ hd, C_1]
  · exact Polynomial.separable_X_pow_sub_C (c : ℚ) (Nat.cast_ne_zero.mpr (by omega))
      (Int.cast_ne_zero.mpr (hs0 c hc))

private lemma sub_mul_geom_sum {D : Type*} [CommRing D] (a b : D) :
    ∀ k : ℕ, (a - b) * (∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) = a ^ k - b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ', mul_add]
    have hshift : ∑ x ∈ Finset.range k, a ^ (x + 1) * b ^ (k + 1 - 1 - (x + 1)) =
        a * ∑ x ∈ Finset.range k, a ^ x * b ^ (k - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub : k + 1 - 1 - (x + 1) = k - 1 - x := by omega
      rw [hsub, pow_succ']
      ring
    rw [hshift, ← mul_assoc, mul_comm (a - b) a, mul_assoc, sub_mul_geom_sum a b k]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, pow_succ']
    ring

private lemma eq_of_pow_eq_of_sub_mem_ideal {D : Type*} [CommRing D] [IsDomain D]
    {Q : Ideal D} {k : ℕ} (hk : 1 ≤ k) {c : ℤ} {y₁ y₂ : D}
    (hy₁ : y₁ ^ k = (c : D)) (hy₂ : y₂ ^ k = (c : D))
    (hdiff : y₁ - y₂ ∈ Q) (hkc : (((k : ℤ) * c : ℤ) : D) ∉ Q) : y₁ = y₂ := by
  by_contra hne
  have hprod0 : (y₁ - y₂) * (∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j)) = 0 := by
    rw [sub_mul_geom_sum, hy₁, hy₂, sub_self]
  have hsum0 : ∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j) = 0 :=
    (mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr hne)
  let π : D →+* D ⧸ Q := Ideal.Quotient.mk Q
  have hπ_eq : π y₂ = π y₁ := (Ideal.Quotient.eq.mpr hdiff).symm
  have hπ0 := congrArg π hsum0
  rw [map_zero, map_sum] at hπ0
  have hterms : ∀ j ∈ Finset.range k,
      π (y₁ ^ j * y₂ ^ (k - 1 - j)) = (π y₁) ^ (k - 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, map_pow, map_pow, hπ_eq, ← pow_add, show j + (k - 1 - j) = k - 1 by omega]
  rw [Finset.sum_congr rfl hterms, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hπ0
  have hmul : π (((k : ℤ) * c : ℤ) : D) = 0 := by
    have h0 := congrArg (· * π y₁) hπ0
    simp only [zero_mul] at h0
    have hrw : (k : D ⧸ Q) * (π y₁) ^ (k - 1) * π y₁ = π (((k : ℤ) * c : ℤ) : D) := by
      rw [mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega, ← map_pow, hy₁]
      push_cast
      rfl
    rw [← hrw, h0]
  exact hkc (Ideal.Quotient.eq_zero_iff_mem.mp hmul)

private lemma X_pow_sub_C_zmod_eq_prod_of_card_eq {k p : ℕ} (hk : 1 ≤ k) [Fact p.Prime]
    (a : ZMod p) (hcard : (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = a)).card = k) :
    (X ^ k - C a : (ZMod p)[X]) =
      ∏ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ k = a), (X - C x) := by
  set F := Finset.univ.filter (fun x : ZMod p ↦ x ^ k = a)
  have hdvd : (∏ x ∈ F, (X - C x)) ∣ (X ^ k - C a : (ZMod p)[X]) := by
    refine F.prod_dvd_of_coprime (fun x₁ _ x₂ _ hne ↦ ?_) (fun x hx ↦ ?_)
    · have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨C (x₂ - x₁)⁻¹, -C (x₂ - x₁)⁻¹, ?_⟩
      have hcalc : C (x₂ - x₁)⁻¹ * (X - C x₁) + -C (x₂ - x₁)⁻¹ * (X - C x₂) =
          C (x₂ - x₁)⁻¹ * (C x₂ - C x₁) := by ring
      rw [hcalc, ← C_sub, ← C_mul, inv_mul_cancel₀ hd, C_1]
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        (Finset.mem_filter.mp hx).2, sub_self]
  have hP_mon : (∏ x ∈ F, (X - C x)).Monic :=
    monic_prod_of_monic F _ fun x _ ↦ monic_X_sub_C x
  have hP_deg : (∏ x ∈ F, (X - C x)).natDegree = k := by
    rw [natDegree_prod_of_monic F _ (fun x _ ↦ monic_X_sub_C x)]
    simp [hcard]
  have hL_mon : (X ^ k - C a : (ZMod p)[X]).Monic := monic_X_pow_sub_C a (by omega)
  have hL_deg : (X ^ k - C a : (ZMod p)[X]).natDegree = k := Polynomial.natDegree_X_pow_sub_C a
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun h0 ↦ hL_mon.ne_zero (by rw [hq, h0, mul_zero])
  have hdeg_add : k = k + q.natDegree := by
    conv_lhs => rw [← hL_deg, hq, natDegree_mul hP_mon.ne_zero hq_ne, hP_deg]
  have hq_deg0 : q.natDegree = 0 := by omega
  have hq_eq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  have hlc : (1 : ZMod p) = 1 * q.coeff 0 := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hL_mon.leadingCoeff, leadingCoeff_mul, hP_mon.leadingCoeff, hq_eq, leadingCoeff_C] at h1
    exact h1
  rw [one_mul] at hlc
  rw [hq, hq_eq, ← hlc, C_1, mul_one]

private lemma aeval_mem_of_map_zmod_eq_zero {L : Type*} [Field L]
    {p : ℕ} {Q : Ideal (𝓞 L)} [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {H : ℤ[X]} (hH : H.map (Int.castRingHom (ZMod p)) = 0) (R : 𝓞 L) :
    Polynomial.aeval R H ∈ Q := by
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← Q.over_def (Ideal.span {(p : ℤ)})]
      exact Ideal.subset_span (Set.mem_singleton _)
    simpa using (hmem : ((p : ℤ) : 𝓞 L) ∈ Q)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Q.sum_mem fun m _ ↦ ?_
  have hcm0 : (H.coeff m : ZMod p) = 0 := by
    have := congrArg (fun P : (ZMod p)[X] ↦ P.coeff m) hH
    simpa [Polynomial.coeff_map] using this
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (H.coeff m) p).mp hcm0
  rw [hd]
  push_cast
  rw [mul_assoc]
  exact Q.mul_mem_right _ hpQ

private lemma exists_mem_ideal_of_prod_mem {D : Type*} [CommRing D] {Q : Ideal D} [Q.IsPrime]
    {ι : Type*} (F : Finset ι) (f : ι → D) (hmem : (∏ i ∈ F, f i) ∈ Q) :
    ∃ i ∈ F, f i ∈ Q := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hmem
    exact absurd (Q.eq_top_iff_one.mpr hmem) ‹Q.IsPrime›.ne_top
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hmem
    rcases ‹Q.IsPrime›.mem_or_mem hmem with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, hi, hfi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private lemma splitsInFieldSet_binomProdRat_iff {k p : ℕ} (hk : 2 ≤ k) [Fact p.Prime]
    {s : Finset ℤ} (hs0 : ∀ c ∈ s, c ≠ 0)
    (hpk : ¬ (p : ℤ) ∣ (k : ℤ)) (hpc : ∀ c ∈ s, ¬ (p : ℤ) ∣ c) :
    p ∈ splitsInFieldSet (binomProdRat k s).SplittingField ↔
      ∀ c ∈ s, (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p))).card = k := by
  classical
  have hp : p.Prime := Fact.out
  set g := binomProdRat k s
  set L := g.SplittingField
  have hg_sep : g.Separable := separable_binomProdRat (by omega) hs0
  have hg_ne : g ≠ 0 := hg_sep.ne_zero
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hg_sep
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L g
  have : NumberField L := ⟨⟩
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)))
  have := hQp
  have := hQo
  have hkc_not_mem : ∀ c ∈ s, (((k : ℤ) * c : ℤ) : 𝓞 L) ∉ Q := by
    intro c hc hmem
    have hunder : ((k : ℤ) * c : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      rw [Q.over_def (Ideal.span {(p : ℤ)})]
      exact hmem
    rw [Ideal.mem_span_singleton] at hunder
    have hp_int : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_mul.mp hunder with hdk | hdc
    · exact hpk hdk
    · exact hpc c hc hdc
  dsimp only [splitsInFieldSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hsplit⟩ c hc
    have hupper : (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p))).card ≤ k := by
      have heq : Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p)) =
          (X ^ k - C (c : ZMod p) : (ZMod p)[X]).roots.toFinset := by
        ext x
        rw [Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (c : ZMod p))]
        simp [Polynomial.IsRoot.def, sub_eq_zero]
      rw [heq]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_X_pow_sub_C (c : ZMod p)))
    have hdvd_g : X ^ k - C (c : ℚ) ∣ g := Finset.dvd_prod_of_mem _ hc
    have hsp_c : ((X ^ k - C (c : ℚ)).map (algebraMap ℚ L)).Splits :=
      (SplittingField.splits g).of_dvd (Polynomial.map_ne_zero hg_ne)
        (Polynomial.map_dvd (algebraMap ℚ L) hdvd_g)
    have hmap_c : (X ^ k - C (c : ℚ)).map (algebraMap ℚ L) = (X ^ k - C (c : L) : L[X]) := by
      simp
    rw [hmap_c] at hsp_c
    have hsep_c : (X ^ k - C (c : L) : L[X]).Separable :=
      Polynomial.separable_X_pow_sub_C (c : L) (Nat.cast_ne_zero.mpr (by omega))
        (Int.cast_ne_zero.mpr (hs0 c hc))
    set R_L : Finset L := (X ^ k - C (c : L) : L[X]).roots.toFinset
    have hRL_card : R_L.card = k := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_c),
        ← hsp_c.natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_C (c : L)]
    have hRL_pow : ∀ r ∈ R_L, r ^ k = (c : L) := by
      intro r hr
      have hroot := (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (c : L))).mp
        (Multiset.mem_toFinset.mp hr)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hroot
      exact hroot
    have hRL_int : ∀ r ∈ R_L, IsIntegral ℤ r := fun r hr ↦
      ⟨X ^ k - C c, monic_X_pow_sub_C c (by omega), by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hRL_pow r hr]
        simp⟩
    have hbij := Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank Q hsplit
    let e_quot : (𝓞 L ⧸ Q) ≃+* ZMod p :=
      (RingEquiv.ofBijective _ hbij).symm.trans (Int.quotientSpanNatEquivZMod p)
    let ψ : 𝓞 L →+* ZMod p := e_quot.toRingHom.comp (Ideal.Quotient.mk Q)
    let liftEmb : {r : L // r ∈ R_L} ↪ 𝓞 L :=
      ⟨fun r ↦ ⟨r.1, hRL_int r.1 r.2⟩,
        fun a b h ↦ Subtype.ext (congrArg (algebraMap (𝓞 L) L) h)⟩
    let R_O : Finset (𝓞 L) := R_L.attach.map liftEmb
    have hRO_card : R_O.card = k := by
      rw [Finset.card_map, Finset.card_attach, hRL_card]
    have hRO_pow : ∀ y ∈ R_O, y ^ k = (c : 𝓞 L) := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨⟨r, hr⟩, _, rfl⟩
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      rw [map_pow, map_intCast]
      exact hRL_pow r hr
    have hinj : Set.InjOn ψ (R_O : Set (𝓞 L)) := by
      intro y₁ hy₁ y₂ hy₂ hfeq
      rw [Finset.mem_coe] at hy₁ hy₂
      have hdiff_Q : y₁ - y₂ ∈ Q := by
        have hψ0 : ψ (y₁ - y₂) = 0 := by rw [map_sub, hfeq, sub_self]
        dsimp only [ψ, RingHom.comp_apply] at hψ0
        have hmk0 : Ideal.Quotient.mk Q (y₁ - y₂) = 0 :=
          e_quot.injective (hψ0.trans (map_zero e_quot).symm)
        exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      exact eq_of_pow_eq_of_sub_mem_ideal (by omega)
        (hRO_pow y₁ hy₁) (hRO_pow y₂ hy₂) hdiff_Q (hkc_not_mem c hc)
    have hsub : R_O.image ψ ⊆
        Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, hRO_pow y hy, map_intCast]
    have hlower : k ≤ (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p))).card := by
      calc
        k = R_O.card := hRO_card.symm
        _ = (R_O.image ψ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p))).card :=
            Finset.card_le_card hsub
    exact le_antisymm hupper hlower
  · intro hall
    refine ⟨hp, ?_⟩
    rw [NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ L
      (Ideal.span {(p : ℤ)}) Q, eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    have hfix_root : ∀ r ∈ g.rootSet L, σ r = r := by
      intro r hr
      have haeval0 : Polynomial.aeval r g = 0 := (Polynomial.mem_rootSet.mp hr).2
      dsimp only [g, binomProdRat] at haeval0
      rw [map_prod, Finset.prod_eq_zero_iff] at haeval0
      obtain ⟨c, hc, hrc⟩ := haeval0
      simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hrc
      have hr_int : IsIntegral ℤ r :=
        ⟨X ^ k - C c, monic_X_pow_sub_C c (by omega), by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hrc]
          simp⟩
      let R : 𝓞 L := ⟨r, hr_int⟩
      have hRk : R ^ k = (c : 𝓞 L) := by
        apply FaithfulSMul.algebraMap_injective (𝓞 L) L
        rw [map_pow, map_intCast]
        change r ^ k = (c : L)
        simpa using hrc
      set F_c := Finset.univ.filter (fun x : ZMod p ↦ x ^ k = (c : ZMod p))
      let H : ℤ[X] := (X ^ k - C c) - ∏ x ∈ F_c, (X - C (x.val : ℤ))
      have hH_mod : H.map (Int.castRingHom (ZMod p)) = 0 := by
        dsimp only [H]
        rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, Polynomial.map_prod, eq_intCast,
          X_pow_sub_C_zmod_eq_prod_of_card_eq (by omega) (c : ZMod p) (hall c hc)]
        have hprod_eq :
            (∏ x ∈ F_c, Polynomial.map (Int.castRingHom (ZMod p)) (X - C (x.val : ℤ))) =
              ∏ x ∈ F_c, (X - C x) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          simp
        rw [hprod_eq, sub_self]
      have hH_Q : Polynomial.aeval R H ∈ Q := aeval_mem_of_map_zmod_eq_zero hH_mod R
      have hprod_Q : (∏ x ∈ F_c, (R - ((x.val : ℤ) : 𝓞 L))) ∈ Q := by
        dsimp only [H] at hH_Q
        have heval : Polynomial.aeval R ((X ^ k - C c) - ∏ x ∈ F_c, (X - C (x.val : ℤ))) =
            (R ^ k - (c : 𝓞 L)) - ∏ x ∈ F_c, (R - ((x.val : ℤ) : 𝓞 L)) := by
          rw [map_sub, map_sub, map_pow, aeval_X, aeval_C, eq_intCast, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          rw [map_sub, aeval_X, aeval_C, eq_intCast]
        rw [heval, hRk, sub_self, zero_sub, neg_mem_iff] at hH_Q
        exact hH_Q
      obtain ⟨x₀, _, hx₀_Q⟩ := exists_mem_ideal_of_prod_mem F_c _ hprod_Q
      have hσQ : ∀ z ∈ Q, σ • z ∈ Q := fun z hz ↦ by
        rw [← MulAction.mem_stabilizer_iff.mp hσ]
        exact Ideal.smul_mem_pointwise_smul σ z Q hz
      have hσ_sub : σ • (R - ((x₀.val : ℤ) : 𝓞 L)) ∈ Q := hσQ _ hx₀_Q
      have hσ_const : σ • ((x₀.val : ℤ) : 𝓞 L) = ((x₀.val : ℤ) : 𝓞 L) := by
        apply FaithfulSMul.algebraMap_injective (𝓞 L) L
        rw [NumberField.algebraMap_smul_eq_apply, map_intCast, Int.cast_natCast, map_natCast]
      rw [smul_sub, hσ_const] at hσ_sub
      have hdiff_Q : σ • R - R ∈ Q := by
        have := Q.sub_mem hσ_sub hx₀_Q
        convert this using 1
        abel
      have hσRk : (σ • R) ^ k = (c : 𝓞 L) := by
        apply FaithfulSMul.algebraMap_injective (𝓞 L) L
        rw [map_pow, NumberField.algebraMap_smul_eq_apply, ← map_pow]
        change σ (r ^ k) = (algebraMap (𝓞 L) L) (c : 𝓞 L)
        rw [hrc]
        simp
      have hR_eq : σ • R = R :=
        eq_of_pow_eq_of_sub_mem_ideal (by omega) hσRk hRk hdiff_Q (hkc_not_mem c hc)
      exact congrArg (algebraMap (𝓞 L) L) hR_eq
    refine AlgEquiv.ext fun x ↦ ?_
    rw [AlgEquiv.one_apply]
    have hx_top : x ∈ (⊤ : Subalgebra ℚ L) := Algebra.mem_top
    rw [← SplittingField.adjoin_rootSet (f := g)] at hx_top
    induction hx_top using Algebra.adjoin_induction with
    | mem y hy => exact hfix_root y hy
    | algebraMap q => exact σ.commutes q
    | add u v _ _ hu hv => rw [map_add, hu, hv]
    | mul u v _ _ hu hv => rw [map_mul, hu, hv]

/-! ### Modular `k`-th power root counts and `tailPrimeSet` -/

private lemma card_pow_eq_one_zmod_iff {k p : ℕ} (hk : 2 ≤ k) [Fact p.Prime] :
    (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1)).card = k ↔ p % k = 1 := by
  constructor
  · intro hcard
    let H : Subgroup (ZMod p)ˣ := (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).ker
    have hH_card : Nat.card H = k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_bij (fun (u : (ZMod p)ˣ) _ ↦ (u : ZMod p))
        (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Units.ext h) (fun x hx ↦ ?_)).trans hcard
      · have huk : u ^ k = 1 := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← Units.val_pow_eq_pow_val, huk, Units.val_one]
      · have hxk : x ^ k = 1 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 ↦
          one_ne_zero (by rw [← hxk, h0, zero_pow (by omega)] : (1 : ZMod p) = 0)
        refine ⟨Units.mk0 x hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change (Units.mk0 x hx0) ^ k = 1
        exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using hxk)
    have hdvd : Nat.card H ∣ Nat.card (ZMod p)ˣ := Subgroup.card_subgroup_dvd_card H
    rw [hH_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out] at hdvd
    obtain ⟨m, hm⟩ := hdvd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp_eq : p = k * m + 1 := by omega
    rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · intro hmod
    have hupper : (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1)).card ≤ k := by
      have heq : Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1) =
          (X ^ k - C (1 : ZMod p) : (ZMod p)[X]).roots.toFinset := by
        ext x
        rw [Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (Nat.zero_lt_two.trans_le hk)
            (1 : ZMod p))]
        simp [Polynomial.IsRoot.def, sub_eq_zero]
      rw [heq]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_X_pow_sub_C (1 : ZMod p)))
    obtain ⟨_, m, hm⟩ := lt_and_dvd_sub_one_of_prime_mod_eq_one hk Fact.out hmod
    have hm_pos : 0 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm; omega
      · exact Nat.pos_of_ne_zero hm0
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    have hcard_u : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    rw [hcard_u] at hg
    let f : ℕ → ZMod p := fun r ↦ (((g ^ m) ^ r : (ZMod p)ˣ) : ZMod p)
    have hinj : Set.InjOn f (Finset.range k : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hueq : g ^ (m * r₁) = g ^ (m * r₂) := by
        rw [pow_mul, pow_mul]
        exact Units.ext hfeq
      rw [pow_eq_pow_iff_modEq, hg, hm, Nat.ModEq,
        Nat.mod_eq_of_lt (by nlinarith : m * r₁ < k * m),
        Nat.mod_eq_of_lt (by nlinarith : m * r₂ < k * m)] at hueq
      exact Nat.eq_of_mul_eq_mul_left hm_pos hueq
    have hsub : (Finset.range k).image f ⊆
        Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
        show m * (r * k) = (k * m) * r by ring, ← hm, ← hg, pow_mul,
        pow_orderOf_eq_one, one_pow, Units.val_one]
    have hlower : k ≤ (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1)).card := by
      calc
        k = (Finset.range k).card := (Finset.card_range k).symm
        _ = ((Finset.range k).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1)).card := Finset.card_le_card hsub
    exact le_antisymm hupper hlower

private lemma card_pow_eq_zmod_iff_exists {k p : ℕ} (hk : 2 ≤ k) [Fact p.Prime]
    {a : ZMod p} (ha : a ≠ 0)
    (h1 : (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1)).card = k) :
    (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = a)).card = k ↔
      ∃ x : ZMod p, x ^ k = a := by
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = a)).card)
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x₀, hx₀⟩
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ ha (by rw [← hx₀, h0, zero_pow (by omega)])
    refine (Finset.card_bij (fun y _ ↦ y * x₀)
      (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ mul_right_cancel₀ hx₀_ne h)
      (fun z hz ↦ ?_)).symm.trans h1
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, (Finset.mem_filter.mp hy).2, hx₀, one_mul]
    · refine ⟨z * x₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        inv_mul_cancel_right₀ hx₀_ne z⟩
      rw [mul_pow, (Finset.mem_filter.mp hz).2, inv_pow, hx₀, mul_inv_cancel₀ ha]

private lemma nth_prime_le_leastNonresidue_iff {k p j : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hmod : p % k = 1) :
    Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue k p ↔
      ∀ i ∈ Finset.range j, ∃ x : ZMod p, x ^ k = (Nat.nth Nat.Prime i : ZMod p) := by
  have hstrict := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro hle i hi
    rw [Finset.mem_range] at hi
    exact exists_pow_eq_of_lt_leastNonresidue (Nat.prime_nth_prime i).pos
      ((hstrict hi).trans_le hle)
  · intro hall
    by_contra! hlt
    have hq_pr : (Erdos980.leastNonresidue k p).Prime := prime_leastNonresidue hk hp hmod
    set i := Nat.count Nat.Prime (Erdos980.leastNonresidue k p)
    have hi_eq : Nat.nth Nat.Prime i = Erdos980.leastNonresidue k p := Nat.nth_count hq_pr
    have hi_lt : i < j := hstrict.lt_iff_lt.mp (hi_eq.symm ▸ hlt)
    obtain ⟨x, hx⟩ := hall i (Finset.mem_range.mpr hi_lt)
    rw [hi_eq] at hx
    exact (leastNonresidue_spec hk hp hmod).2 ⟨x, hx⟩

private noncomputable def erdosSplitPolyRat (k j : ℕ) : ℚ[X] :=
  binomProdRat k (insert 1 ((Finset.range j).image (fun i ↦ (Nat.nth Nat.Prime i : ℤ))))

private lemma splitsInFieldSet_erdosSplitPolyRat_iff_of_gt {k j p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hgt : max k (Nat.nth Nat.Prime j) < p) :
    p ∈ splitsInFieldSet (erdosSplitPolyRat k j).SplittingField ↔ p ∈ tailPrimeSet k j := by
  have : Fact p.Prime := ⟨hp⟩
  have hkp : k < p := (le_max_left _ _).trans_lt hgt
  have hjp : Nat.nth Nat.Prime j < p := (le_max_right _ _).trans_lt hgt
  have hpk : ¬ (p : ℤ) ∣ (k : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hkp
  set s := insert (1 : ℤ) ((Finset.range j).image (fun i ↦ (Nat.nth Nat.Prime i : ℤ)))
  have hs0 : ∀ c ∈ s, c ≠ 0 := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact one_ne_zero
    · rcases Finset.mem_image.mp hc' with ⟨i, _, rfl⟩
      exact Int.natCast_ne_zero.mpr (Nat.prime_nth_prime i).ne_zero
  have hndvd_c : ∀ c ∈ s, ¬ (p : ℤ) ∣ c := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · intro hd
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
        (show (p : ℤ) ∣ ((1 : ℕ) : ℤ) from hd)))
    · rcases Finset.mem_image.mp hc' with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (Nat.prime_nth_prime i).pos
        (((Nat.nth_strictMono Nat.infinite_setOfPred_prime) hi).trans hjp)
  have hnz_c : ∀ i ∈ Finset.range j, ((Nat.nth Nat.Prime i : ℕ) : ZMod p) ≠ 0 := by
    intro i hi
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.prime_nth_prime i).pos
      (((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Finset.mem_range.mp hi)).trans hjp)
  rw [erdosSplitPolyRat, splitsInFieldSet_binomProdRat_iff hk hs0 hpk hndvd_c,
    Finset.forall_mem_insert]
  simp only [Int.cast_one, Finset.forall_mem_image, Int.cast_natCast, tailPrimeSet,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcard1, hcardi⟩
    have hmod : p % k = 1 := (card_pow_eq_one_zmod_iff hk).mp hcard1
    refine ⟨hp, hmod, (nth_prime_le_leastNonresidue_iff hk hp hmod).mpr fun i hi ↦ ?_⟩
    exact (card_pow_eq_zmod_iff_exists hk (hnz_c i hi) hcard1).mp (hcardi hi)
  · rintro ⟨_, hmod, hle⟩
    have hcard1 : (Finset.univ.filter (fun x : ZMod p ↦ x ^ k = 1)).card = k :=
      (card_pow_eq_one_zmod_iff hk).mpr hmod
    refine ⟨hcard1, fun i hi ↦ (card_pow_eq_zmod_iff_exists hk (hnz_c i hi) hcard1).mpr ?_⟩
    exact (nth_prime_le_leastNonresidue_iff hk hp hmod).mp hle i hi

private lemma exists_hasRelativePrimeDensity_tailPrimeSet {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ PaperLib.Nat.HasRelativePrimeDensity (tailPrimeSet k j) δ := by
  set g := erdosSplitPolyRat k j
  have hs0 : ∀ c ∈ insert (1 : ℤ) ((Finset.range j).image (fun i ↦ (Nat.nth Nat.Prime i : ℤ))),
      c ≠ 0 := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact one_ne_zero
    · rcases Finset.mem_image.mp hc' with ⟨i, _, rfl⟩
      exact Int.natCast_ne_zero.mpr (Nat.prime_nth_prime i).ne_zero
  have hg_sep : g.Separable := separable_binomProdRat (by omega) hs0
  have : IsGalois ℚ g.SplittingField := IsGalois.of_separable_splitting_field hg_sep
  have : FiniteDimensional ℚ g.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional g.SplittingField g
  have : NumberField g.SplittingField := ⟨⟩
  have hdens := hasRelativePrimeDensity_splitsInFieldSet g.SplittingField
  have hsymm :
      (((splitsInFieldSet g.SplittingField ∆ tailPrimeSet k j) ∩ {p : ℕ | p.Prime})).Finite := by
    refine (Finset.Icc 0 (max k (Nat.nth Nat.Prime j))).finite_toSet.subset fun p hp ↦ ?_
    rcases hp with ⟨hsd, hpp⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨Nat.zero_le p, ?_⟩
    by_contra! hgt
    have hiff := splitsInFieldSet_erdosSplitPolyRat_iff_of_gt hk hpp hgt
    rw [Set.mem_symmDiff] at hsd
    tauto
  have htail := (PaperLib.Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime hsymm _).mp hdens
  exact ⟨_, htail.nonneg, htail⟩

private lemma tendsto_finset_sum_atTop_real {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (l : ι → ℝ) (h : ∀ i ∈ S, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ S, g i x) atTop (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For every `k ≥ 2` and every prime index `R : ℕ`, `truncatedResidueSum k R x * log x / x`
converges as `x → ∞` to a constant `c_{k, R} ≥ 2 / (Nat.totient k : ℝ)`. -/
theorem exists_tendsto_truncatedResidueSum (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    ∃ cR : ℝ, 2 / (Nat.totient k : ℝ) ≤ cR ∧
      Tendsto (fun x : ℝ ↦ truncatedResidueSum k R x * Real.log x / x) atTop (𝓝 cR) := by
  classical
  choose δ hδ_nn hδ_dens using fun j : ℕ ↦ exists_hasRelativePrimeDensity_tailPrimeSet hk j
  let cR : ℝ := 2 * (1 / (Nat.totient k : ℝ)) +
    ∑ j ∈ Finset.Icc 1 R,
      ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) * δ j
  have hcR_ge : 2 / (Nat.totient k : ℝ) ≤ cR := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 R,
        ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) * δ j := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hlt : Nat.nth Nat.Prime (j - 1) < Nat.nth Nat.Prime j :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
      have hdiff_nn : (0 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)
      exact mul_nonneg hdiff_nn (hδ_nn j)
    dsimp only [cR]
    linarith [show 2 * (1 / (Nat.totient k : ℝ)) = 2 / (Nat.totient k : ℝ) by ring]
  refine ⟨cR, hcR_ge, ?_⟩
  have h0 := (tendsto_primesCongruentOneBelow_mul_log_div hk).const_mul 2
  have hsum_lim : Tendsto
      (fun x : ℝ ↦
        ∑ j ∈ Finset.Icc 1 R,
          ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) *
            ((((Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
              Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue k p)).card : ℝ) *
              Real.log x / x))
      atTop
      (𝓝 (∑ j ∈ Finset.Icc 1 R,
        ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) * δ j)) := by
    refine tendsto_finset_sum_atTop_real (Finset.Icc 1 R) _ _ fun j _ ↦ ?_
    have hj_lim := tendsto_primesBelow_ceil_of_hasRelativePrimeDensity (hδ_dens j)
    have hfilt : ∀ x : ℝ,
        (Nat.primesBelow ⌈x⌉₊).filter (· ∈ tailPrimeSet k j) =
          (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
            Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue k p) := by
      intro x; ext p
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primesBelow]
      dsimp only [tailPrimeSet, Set.mem_ofPred_eq]
      tauto
    exact (hj_lim.congr fun x ↦ by rw [hfilt x]).const_mul _
  refine (h0.add hsum_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [truncatedResidueSum_eq_telescoping hk R x, add_mul, add_div, Finset.sum_mul, Finset.sum_div]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Explicit `k = 2` Erdős series and multiquadratic evaluation -/

/-- Summability of Erdős's `k = 2` series `∑_{i=0}^∞ p_i / 2^{i+1}`. -/
theorem summable_erdos_two_series :
    Summable (fun i : ℕ ↦ (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) :=
    fun n ↦ Nat.cast_pos.mpr (Nat.prime_nth_prime n).pos
  have hratio_one : Tendsto
      (fun n : ℕ ↦ (Nat.nth Nat.Prime (n + 1) : ℝ) / (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ (hpos n).ne')).mp
      Nat.isEquivalent_nth_prime_succ
  have hratio_half : Tendsto
      (fun n : ℕ ↦ ((Nat.nth Nat.Prime (n + 1) : ℝ) / (Nat.nth Nat.Prime n : ℝ)) / 2)
      atTop (𝓝 (1 / 2 : ℝ)) :=
    hratio_one.div_const 2
  have hev := (tendsto_order.mp hratio_half).2 (3 / 4 : ℝ) (by norm_num)
  refine summable_of_ratio_norm_eventually_le (r := (3 / 4 : ℝ)) (by norm_num) ?_
  filter_upwards [hev] with n hn
  have hnn1 : 0 ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) / 2 ^ (n + 1 + 1) := by positivity
  have hnn0 : 0 < (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1) := div_pos (hpos n) (by positivity)
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn0.le, ← div_le_iff₀ hnn0]
  have hsimp : ((Nat.nth Nat.Prime (n + 1) : ℝ) / 2 ^ (n + 1 + 1)) /
      ((Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)) =
      ((Nat.nth Nat.Prime (n + 1) : ℝ) / (Nat.nth Nat.Prime n : ℝ)) / 2 := by
    rw [pow_succ (2 : ℝ) (n + 1)]
    have hp0 : (Nat.nth Nat.Prime n : ℝ) ≠ 0 := (hpos n).ne'
    have h20 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
  rw [hsimp]
  exact hn.le

/-- As `R → ∞`, the `k = 2` truncated constants
`(∑ i ∈ Finset.range R, p_i / 2^(i+1)) + p_R / 2^R` converge to
`∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)`. -/
theorem tendsto_erdos_two_truncated_const :
    Tendsto (fun R : ℕ ↦
      (∑ i ∈ Finset.range R, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) +
        (Nat.nth Nat.Prime R : ℝ) / 2 ^ R)
      atTop (𝓝 (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1))) := by
  have hsum := summable_erdos_two_series.hasSum.tendsto_sum_nat
  have hterm0 := summable_erdos_two_series.tendsto_atTop_zero
  have htail0 : Tendsto (fun R : ℕ ↦ (Nat.nth Nat.Prime R : ℝ) / 2 ^ R) atTop (𝓝 0) := by
    have hmul := hterm0.const_mul 2
    rw [mul_zero] at hmul
    refine hmul.congr fun R ↦ ?_
    rw [pow_succ (2 : ℝ) R]
    field_simp
  simpa only [add_zero] using hsum.add htail0

private lemma prime_not_dvd_prod_nat {q₀ : ℕ} (hq₀ : q₀.Prime) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ q₀) : ¬ (q₀ ∣ ∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Nat.dvd_one]
    exact hq₀.ne_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    intro hdvd
    rcases hq₀.dvd_mul.mp hdvd with hda | hds
    · obtain ⟨ha_pr, ha_ne⟩ := hS a (Finset.mem_insert_self a s)
      rcases ha_pr.eq_one_or_self_of_dvd q₀ hda with h1 | heq
      · exact hq₀.ne_one h1
      · exact ha_ne heq.symm
    · exact ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) hds

private lemma not_isSquare_prod_primes_nat {T : Finset ℕ} (hT_ne : T.Nonempty)
    (hT_pr : ∀ q ∈ T, q.Prime) : ¬ IsSquare (∏ q ∈ T, q) := by
  obtain ⟨q₀, hq₀_mem⟩ := hT_ne
  have hq₀_pr : q₀.Prime := hT_pr q₀ hq₀_mem
  have hprod_eq : (∏ q ∈ T, q) = q₀ * ∏ q ∈ T.erase q₀, q :=
    (Finset.mul_prod_erase T id hq₀_mem).symm
  rintro ⟨r, hr⟩
  have hq₀_dvd_r2 : q₀ ∣ r * r := by
    rw [← hr, hprod_eq]
    exact dvd_mul_right q₀ _
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := hq₀_pr.dvd_mul.mp hq₀_dvd_r2 <;>
  · have heq : q₀ * (∏ q ∈ T.erase q₀, q) = q₀ * (q₀ * (m * m)) := by
      calc
        q₀ * (∏ q ∈ T.erase q₀, q) = ∏ q ∈ T, q := hprod_eq.symm
        _ = (q₀ * m) * (q₀ * m) := hr
        _ = q₀ * (q₀ * (m * m)) := by ring
    have hdvd_erase : q₀ ∣ ∏ q ∈ T.erase q₀, q :=
      ⟨m * m, Nat.eq_of_mul_eq_mul_left hq₀_pr.pos heq⟩
    refine prime_not_dvd_prod_nat hq₀_pr (fun q hq ↦ ?_) hdvd_erase
    rcases Finset.mem_erase.mp hq with ⟨hne, hmem⟩
    exact ⟨hT_pr q hmem, hne⟩

private lemma not_isSquare_prod_primes_rat_of_injective {ι : Type*} (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (p i : ℚ)) := by
  classical
  intro S hS ⟨r, hr⟩
  have hnat_sq : IsSquare (∏ i ∈ S, p i) := by
    have hcast : ((∏ i ∈ S, p i : ℕ) : ℚ) = r * r := by simpa [Nat.cast_prod] using hr
    have hint : IsIntegral ℤ r :=
      ⟨X ^ 2 - C ((∏ i ∈ S, p i : ℕ) : ℤ), monic_X_pow_sub_C _ (by norm_num), by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        simp [sq, ← hcast]⟩
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hz : (∏ i ∈ S, p i) = z.natAbs * z.natAbs := by
      have h1 : ((∏ i ∈ S, p i : ℕ) : ℤ) = z * z :=
        Int.cast_injective (α := ℚ) (by simpa using hcast)
      have h2 := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul] using h2
    exact ⟨z.natAbs, hz⟩
  have hinj_S : ∀ a ∈ S, ∀ b ∈ S, p a = p b → a = b := fun _ _ _ _ h ↦ hinj h
  have hprod_im : ∏ q ∈ S.image p, q = ∏ i ∈ S, p i := Finset.prod_image hinj_S
  rw [← hprod_im] at hnat_sq
  exact not_isSquare_prod_primes_nat (hS.image p)
    (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact hp i) hnat_sq

private lemma hasRelativePrimeDensity_tailPrimeSet_two (j : ℕ) :
    PaperLib.Nat.HasRelativePrimeDensity (tailPrimeSet 2 j) ((1 / 2 : ℝ) ^ j) := by
  let p_fam : Fin j → ℕ := fun i ↦ Nat.nth Nat.Prime i.1
  have hp_pr : ∀ i : Fin j, (p_fam i).Prime := fun i ↦ Nat.prime_nth_prime i.1
  have hp_inj : Function.Injective p_fam := fun _ _ h ↦
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  set s : Finset ℤ := (Finset.range j).image (fun i ↦ (Nat.nth Nat.Prime i : ℤ))
  have hs0 : ∀ c ∈ s, c ≠ 0 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    exact Int.natCast_ne_zero.mpr (Nat.prime_nth_prime i).ne_zero
  set g := binomProdRat 2 s
  have hg_def_eq : g = TauCeti.Multiquadratic.definingPolynomial
      (fun i : Fin j ↦ (p_fam i : ℚ)) := by
    dsimp only [g, binomProdRat, s]
    rw [TauCeti.Multiquadratic.definingPolynomial_def]
    have hinj_int : ∀ a ∈ Finset.range j, ∀ b ∈ Finset.range j,
        (Nat.nth Nat.Prime a : ℤ) = (Nat.nth Nat.Prime b : ℤ) → a = b :=
      fun _ _ _ _ h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime (Int.ofNat.inj h)
    rw [Finset.prod_image hinj_int]
    have hfin_eq : (∏ i ∈ Finset.range j, (X ^ 2 - C ((Nat.nth Nat.Prime i : ℤ) : ℚ))) =
        ∏ i : Fin j, (X ^ 2 - C (p_fam i : ℚ)) := by
      rw [← Fin.prod_univ_eq_prod_range]
      simp [p_fam]
    rw [hfin_eq]
    have huniv : Finset.univ = (@Finset.univ (Fin j) (Fintype.ofFinite (Fin j))) :=
      congrArg (@Finset.univ (Fin j)) (Subsingleton.elim _ _)
    rw [← huniv]
  have hg_sep : g.Separable := separable_binomProdRat (by omega) hs0
  have : IsGalois ℚ g.SplittingField := IsGalois.of_separable_splitting_field hg_sep
  have : FiniteDimensional ℚ g.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional g.SplittingField g
  have : NumberField g.SplittingField := ⟨⟩
  have hdens_raw := hasRelativePrimeDensity_splitsInFieldSet g.SplittingField
  obtain ⟨e_gal⟩ := TauCeti.Multiquadratic.nonempty_mulEquiv_gal_definingPolynomial
    (not_isSquare_prod_primes_rat_of_injective p_fam hp_pr hp_inj)
  have hfinrank : Module.finrank ℚ g.SplittingField = 2 ^ j := by
    rw [← IsGalois.card_aut_eq_finrank ℚ g.SplittingField]
    change Nat.card g.Gal = 2 ^ j
    rw [hg_def_eq, Nat.card_congr e_gal.toEquiv,
      Nat.card_congr (Multiplicative.ofAdd (α := Fin j → ZMod 2)).symm,
      Nat.card_eq_fintype_card, Fintype.card_pi]
    simp [ZMod.card]
  have hval_eq : (1 : ℝ) / (Module.finrank ℚ g.SplittingField : ℝ) = (1 / 2 : ℝ) ^ j := by
    rw [hfinrank, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
  rw [hval_eq] at hdens_raw
  have hsymm :
      (((splitsInFieldSet g.SplittingField ∆ tailPrimeSet 2 j) ∩ {p : ℕ | p.Prime})).Finite := by
    refine (Finset.Icc 0 (max 2 (Nat.nth Nat.Prime j))).finite_toSet.subset fun p hp ↦ ?_
    rcases hp with ⟨hsd, hpp⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨Nat.zero_le p, ?_⟩
    by_contra! hgt
    have : Fact p.Prime := ⟨hpp⟩
    have h2p : 2 < p := (le_max_left _ _).trans_lt hgt
    have hjp : Nat.nth Nat.Prime j < p := (le_max_right _ _).trans_lt hgt
    have hmod2 : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hp2_ndvd : ¬ (p : ℤ) ∣ (2 : ℤ) := by
      change ¬ ((p : ℤ) ∣ ((2 : ℕ) : ℤ))
      rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (by omega) h2p
    have hndvd_s : ∀ c ∈ s, ¬ (p : ℤ) ∣ c := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (Nat.prime_nth_prime i).pos
        (((Nat.nth_strictMono Nat.infinite_setOfPred_prime) hi).trans hjp)
    have hcard1 : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = 1)).card = 2 :=
      (card_pow_eq_one_zmod_iff (by norm_num : 2 ≤ 2)).mpr hmod2
    have hg_iff : p ∈ splitsInFieldSet g.SplittingField ↔ p ∈ tailPrimeSet 2 j := by
      rw [splitsInFieldSet_binomProdRat_iff (by norm_num : 2 ≤ 2) hs0 hp2_ndvd hndvd_s]
      simp only [s, Finset.forall_mem_image, Int.cast_natCast, tailPrimeSet, Set.mem_ofPred_eq]
      have hnz : ∀ i ∈ Finset.range j, ((Nat.nth Nat.Prime i : ℕ) : ZMod p) ≠ 0 := by
        intro i hi
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.prime_nth_prime i).pos
          (((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Finset.mem_range.mp hi)).trans hjp)
      refine ⟨fun hall ↦ ⟨hpp, hmod2,
        (nth_prime_le_leastNonresidue_iff (by norm_num) hpp hmod2).mpr fun i hi ↦
          (card_pow_eq_zmod_iff_exists (by norm_num) (hnz i hi) hcard1).mp (hall hi)⟩,
        fun ⟨_, _, hle⟩ _ hi ↦
          (card_pow_eq_zmod_iff_exists (by norm_num) (hnz _ hi) hcard1).mpr
            ((nth_prime_le_leastNonresidue_iff (by norm_num) hpp hmod2).mp hle _ hi)⟩
    rw [Set.mem_symmDiff] at hsd
    tauto
  exact (PaperLib.Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime hsymm _).mp hdens_raw

private lemma erdos_two_telescoping_sum (R : ℕ) :
    2 * (1 : ℝ) + ∑ j ∈ Finset.Icc 1 R,
      ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) * (1 / 2 : ℝ) ^ j =
    (∑ i ∈ Finset.range R, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) +
      (Nat.nth Nat.Prime R : ℝ) / 2 ^ R := by
  induction R with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, Finset.sum_range_zero, Nat.nth_prime_zero_eq_two]
    norm_num
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ R + 1), ← add_assoc, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, one_div_pow]
    rw [pow_succ (2 : ℝ) R]
    field_simp
    ring

/-- For `k = 2` and every `R : ℕ`, `truncatedResidueSum 2 R x * log x / x` converges as `x → ∞`
to `(∑ i ∈ Finset.range R, p_i / 2^(i+1)) + p_R / 2^R`. -/
theorem tendsto_truncatedResidueSum_two (R : ℕ) :
    Tendsto (fun x : ℝ ↦ truncatedResidueSum 2 R x * Real.log x / x) atTop
      (𝓝 ((∑ i ∈ Finset.range R, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) +
        (Nat.nth Nat.Prime R : ℝ) / 2 ^ R)) := by
  classical
  rw [← erdos_two_telescoping_sum R]
  have h0 : Tendsto
      (fun x : ℝ ↦ 2 * (((primesCongruentOneBelow 2 x).card : ℝ) * Real.log x / x))
      atTop (𝓝 (2 * (1 : ℝ))) := by
    have hp := tendsto_primesCongruentOneBelow_mul_log_div (by norm_num : 2 ≤ 2)
    rw [Nat.totient_two, Nat.cast_one, div_one] at hp
    exact hp.const_mul 2
  have hsum_lim : Tendsto
      (fun x : ℝ ↦
        ∑ j ∈ Finset.Icc 1 R,
          ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) *
            ((((Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % 2 = 1 ∧
              Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue 2 p)).card : ℝ) *
              Real.log x / x))
      atTop
      (𝓝 (∑ j ∈ Finset.Icc 1 R,
        ((Nat.nth Nat.Prime j : ℝ) - (Nat.nth Nat.Prime (j - 1) : ℝ)) * (1 / 2 : ℝ) ^ j)) := by
    refine tendsto_finset_sum_atTop_real (Finset.Icc 1 R) _ _ fun j _ ↦ ?_
    have hj_lim := tendsto_primesBelow_ceil_of_hasRelativePrimeDensity
      (hasRelativePrimeDensity_tailPrimeSet_two j)
    have hfilt : ∀ x : ℝ,
        (Nat.primesBelow ⌈x⌉₊).filter (· ∈ tailPrimeSet 2 j) =
          (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % 2 = 1 ∧
            Nat.nth Nat.Prime j ≤ Erdos980.leastNonresidue 2 p) := by
      intro x; ext p
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primesBelow]
      dsimp only [tailPrimeSet, Set.mem_ofPred_eq]
      tauto
    exact (hj_lim.congr fun x ↦ by rw [hfilt x]).const_mul _
  refine (h0.add hsum_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [truncatedResidueSum_eq_telescoping (by norm_num : 2 ≤ 2) R x, add_mul, add_div,
    Finset.sum_mul, Finset.sum_div]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ by ring

end JSP000813
