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
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZetaZero
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ContourShift
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
import PaperLib.NumberTheory.ClassFieldHecke.TatuzawaBound
import PaperLib.NumberTheory.NumberField.DegreeOneDensity
import PaperLib.NumberTheory.NumberField.KummerDiscriminant
import PaperLib.NumberTheory.Prime.PowerResidueDensity.CyclotomicKummer
import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.HigherPrimePowers
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.Frobenius.PowerResidue


/-!
# Medium-Window Core Infrastructure for JSP-000813 (Erdős Problem #980)

Provides the core algebraic and analytic foundations for the medium-window nonresidue tail
bound (`Y < n_ℓ(p) ≤ (log x)^4`):

1. Dyadic shell reduction `exists_medium_nonresidue_tail_le_of_single_scale` from single-scale
   bad-prime counts `#bad(y) ≤ C_ℓ * ((log y)^2 / y^2) * (x / log x)`.
2. Complete `ℓ = 2` single-scale bound `exists_single_scale_bound_two` via Siegel–Walfisz and
   Jacobi-symbol fourth-moment cancellation.
3. Odd-prime (`ℓ ≥ 3`) character fourth-moment identities, Kummer extension setup on
   `(X^ℓ - 1)(X^ℓ - u)` over `ℚ`, von Mangoldt degree-one prime difference formulas,
   Phragmén–Lindelöf vertical-strip convexity bounds, Stark real-zero exclusion, and the
   classical zero-free region `exists_zeroFree_dedekindZetaMulSubOne`.
-/

open Filter Asymptotics Finset Real
open scoped Topology BigOperators NumberField

namespace JSP000813

/-! ### 1. Auxiliary Prime Set `Q_y` and Dyadic Summation Reduction -/

/-- Primes in `[1, y]` distinct from `ℓ`. -/
noncomputable def auxPrimes (ℓ y : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 y).filter Nat.Prime).erase ℓ

private lemma tendsto_primeCounting_mul_log_div_atTop_real :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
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

private lemma exists_auxPrimes_card_ge :
    ∃ y_min : ℕ, 4 ≤ y_min ∧ ∀ (ℓ y : ℕ), y_min ≤ y →
      (y : ℝ) / (2 * Real.log (y : ℝ)) ≤ ((auxPrimes ℓ y).card : ℝ) := by
  have hnat : Tendsto (fun y : ℕ ↦ ((Nat.primeCounting y : ℝ) - 1) * Real.log (y : ℝ) / (y : ℝ))
      atTop (𝓝 1) := by
    have h1 := tendsto_primeCounting_mul_log_div_atTop_real.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun y : ℕ ↦ Real.log (y : ℝ) / (y : ℝ)) atTop (𝓝 0) := by
      refine (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with y _
      dsimp only [Function.comp_def]
      rw [Real.rpow_one]
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with y _
    dsimp only [Function.comp_def]
    rw [Nat.floor_natCast]
    ring
  have hev := (tendsto_order.mp hnat).1 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max 4 N₀, le_max_left _ _, fun ℓ y hy ↦ ?_⟩
  have hy4 : 4 ≤ y := (le_max_left 4 N₀).trans hy
  have hyN : N₀ ≤ y := (le_max_right 4 N₀).trans hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hgt := hN₀ y hyN
  have hcnt : ((Finset.Icc 1 y).filter Nat.Prime).card = Nat.primeCounting y := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  have herase : (Nat.primeCounting y : ℝ) - 1 ≤ ((auxPrimes ℓ y).card : ℝ) := by
    have hle : ((Finset.Icc 1 y).filter Nat.Prime).card ≤ (auxPrimes ℓ y).card + 1 := by
      dsimp only [auxPrimes]
      by_cases hmem : ℓ ∈ (Finset.Icc 1 y).filter Nat.Prime
      · rw [Finset.card_erase_add_one hmem]
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    rw [hcnt] at hle
    have hle' : (Nat.primeCounting y : ℝ) ≤ ((auxPrimes ℓ y).card : ℝ) + 1 := by
      exact_mod_cast hle
    linarith
  rw [div_le_iff₀ (by positivity)]
  have hmul := (lt_div_iff₀ hy_pos).mp hgt
  nlinarith

private lemma cube_le_two_pow_of_ten_le {m : ℕ} (hm : 10 ≤ m) :
    (m : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤ 2 * (k : ℝ) ^ (3 : ℕ) := by
      push_cast
      nlinarith [sq_nonneg ((k : ℝ) - 10)]
    calc ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ)
        ≤ 2 * (k : ℝ) ^ (3 : ℕ) := hstep
      _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']

private lemma sum_Icc_sq_div_two_pow_le {m₀ K : ℕ} (hm₀ : 10 ≤ m₀) (hK : m₀ ≤ K) :
    ∑ m ∈ Finset.Icc m₀ K, (m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m ≤ 4 / (m₀ : ℝ) := by
  let g : ℕ → ℝ := fun m ↦ 2 * ((m : ℝ) ^ (2 : ℕ) + 4 * (m : ℝ) + 6) / (2 : ℝ) ^ m
  have hdiff : ∀ m : ℕ, (m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m ≤ g m - g (m + 1) := fun m ↦ by
    dsimp only [g]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' (2 : ℝ) m
    rw [hpow]
    field_simp [h2m.ne']
    push_cast
    nlinarith [sq_nonneg (m : ℝ)]
  have htele : ∑ m ∈ Finset.Icc m₀ K, (g m - g (m + 1)) = g m₀ - g (K + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
    induction d with
    | zero => simp
    | succ d ih =>
      have hle : m₀ ≤ m₀ + d := Nat.le_add_right m₀ d
      have hIcc : Finset.Icc m₀ (m₀ + (d + 1)) = insert (m₀ + d + 1) (Finset.Icc m₀ (m₀ + d)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih hle]
      ring_nf
  have hg_nn : 0 ≤ g (K + 1) := by dsimp only [g]; positivity
  have hm₀_r : (10 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hcube := cube_le_two_pow_of_ten_le hm₀
  calc ∑ m ∈ Finset.Icc m₀ K, (m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m
      ≤ ∑ m ∈ Finset.Icc m₀ K, (g m - g (m + 1)) := Finset.sum_le_sum fun m _ ↦ hdiff m
    _ = g m₀ - g (K + 1) := htele
    _ ≤ g m₀ := by linarith
    _ = 2 * ((m₀ : ℝ) ^ (2 : ℕ) + 4 * (m₀ : ℝ) + 6) / (2 : ℝ) ^ m₀ := rfl
    _ ≤ (4 * (m₀ : ℝ) ^ (2 : ℕ)) / (m₀ : ℝ) ^ (3 : ℕ) := by
        refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) hcube
    _ = 4 / (m₀ : ℝ) := by
        have hm₀_ne : (m₀ : ℝ) ≠ 0 := by positivity
        field_simp [hm₀_ne]

/-- Dyadic shell reduction from a single-threshold count bound `#bad(y) ≤ C * ((log y)^2 / y^2) * (x / log x)`
to the full medium-window sum bound `exists_medium_nonresidue_tail_le`. -/
theorem exists_medium_nonresidue_tail_le_of_single_scale (ℓ : ℕ)
    (hsingle : ∃ (C_ℓ : ℝ) (y_min : ℕ), 0 < C_ℓ ∧ 3 ≤ y_min ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℕ, y_min ≤ y → (y : ℝ) ≤ (Real.log x) ^ (4 : ℕ) →
        (((primesCongruentOneBelow ℓ x).filter
          (fun p ↦ (y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ))).card : ℝ) ≤
          C_ℓ * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
        (fun p ↦ (Y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) ∧
          (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ)),
          (Erdos980.leastNonresidue ℓ p : ℝ)) ≤ ε * (x / Real.log x) := by
  obtain ⟨C_ℓ, y_min, hC_pos, hy_min3, hev⟩ := hsingle
  set M₀ : ℕ := max y_min (Nat.ceil (8 * C_ℓ / ε) + 10)
  refine ⟨2 ^ M₀, fun Y hY ↦ ?_⟩
  have hM₀_10 : 10 ≤ M₀ := le_trans (by omega) (le_max_right y_min _)
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  set m₀ : ℕ := Nat.log 2 Y
  have hm₀_ge : M₀ ≤ m₀ := by
    calc M₀ = Nat.log 2 (2 ^ M₀) := (Nat.log_pow (by norm_num : 1 < 2) M₀).symm
      _ ≤ Nat.log 2 Y := Nat.log_mono_right hY
  have hm₀_10 : 10 ≤ m₀ := hM₀_10.trans hm₀_ge
  have h2m₀_le_Y : 2 ^ m₀ ≤ Y := Nat.pow_log_le_self 2 hY_pos.ne'
  filter_upwards [hev, eventually_ge_atTop (Real.exp 2)] with x hx_single hx_exp2
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_exp2
  have hlog_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx_exp2
  have hlog_pos : 0 < Real.log x := by linarith
  have hxdiv_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlog_pos.le
  set S := (primesCongruentOneBelow ℓ x).filter
    (fun p ↦ (Y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) ∧
      (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ))
  by_cases hS_emp : S = ∅
  · rw [hS_emp, Finset.sum_empty]
    exact mul_nonneg hε.le hxdiv_nn
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_emp
    have hY_le_log4 : (Y : ℝ) < (Real.log x) ^ (4 : ℕ) :=
      lt_of_lt_of_le (Finset.mem_filter.mp hp₀).2.1 (Finset.mem_filter.mp hp₀).2.2
    set K_x : ℕ := Nat.log 2 ⌊(Real.log x) ^ (4 : ℕ)⌋₊
    have hY_le_fl : Y ≤ ⌊(Real.log x) ^ (4 : ℕ)⌋₊ :=
      Nat.le_floor hY_le_log4.le
    have hm₀_le_K : m₀ ≤ K_x := Nat.log_mono_right hY_le_fl
    let shellIdx : ℕ → ℕ := fun p ↦ Nat.log 2 (Erdos980.leastNonresidue ℓ p - 1)
    have hmaps : ∀ p ∈ S, shellIdx p ∈ Finset.Icc m₀ K_x := fun p hp ↦ by
      obtain ⟨_, hgtY, hleL⟩ := Finset.mem_filter.mp hp
      have hgtY_nat : Y < Erdos980.leastNonresidue ℓ p := by exact_mod_cast hgtY
      have hle_fl : Erdos980.leastNonresidue ℓ p ≤ ⌊(Real.log x) ^ (4 : ℕ)⌋₊ :=
        Nat.le_floor hleL
      have h2m₀_le_sub : 2 ^ m₀ ≤ Erdos980.leastNonresidue ℓ p - 1 := by omega
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · calc m₀ = Nat.log 2 (2 ^ m₀) := (Nat.log_pow (by norm_num : 1 < 2) m₀).symm
          _ ≤ Nat.log 2 (Erdos980.leastNonresidue ℓ p - 1) := Nat.log_mono_right h2m₀_le_sub
      · exact Nat.log_mono_right (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell_le : ∀ m ∈ Finset.Icc m₀ K_x,
        (∑ p ∈ S.filter (fun p ↦ shellIdx p = m), (Erdos980.leastNonresidue ℓ p : ℝ)) ≤
          (2 * C_ℓ * ((m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m)) * (x / Real.log x) := by
      intro m hm
      obtain ⟨hmm₀, hmK⟩ := Finset.mem_Icc.mp hm
      have hym_ge : y_min ≤ 2 ^ m := by
        calc y_min ≤ M₀ := le_max_left _ _
          _ ≤ m₀ := hm₀_ge
          _ ≤ m := hmm₀
          _ ≤ 2 ^ m := (Nat.lt_two_pow_self).le
      have hym_le : ((2 ^ m : ℕ) : ℝ) ≤ (Real.log x) ^ (4 : ℕ) := by
        have hfl_pos : 0 < ⌊(Real.log x) ^ (4 : ℕ)⌋₊ := lt_of_lt_of_le hY_pos hY_le_fl
        have h1 : 2 ^ m ≤ 2 ^ K_x := Nat.pow_le_pow_right (by norm_num) hmK
        have h2 : 2 ^ K_x ≤ ⌊(Real.log x) ^ (4 : ℕ)⌋₊ :=
          Nat.pow_log_le_self 2 hfl_pos.ne'
        exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
      have hsub_bad : S.filter (fun p ↦ shellIdx p = m) ⊆
          (primesCongruentOneBelow ℓ x).filter
            (fun p ↦ ((2 ^ m : ℕ) : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ)) := by
        intro p hp
        obtain ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_base, hgtY, _⟩ := Finset.mem_filter.mp hpS
        have hgtY_nat : Y < Erdos980.leastNonresidue ℓ p := by exact_mod_cast hgtY
        have hsub_ne : Erdos980.leastNonresidue ℓ p - 1 ≠ 0 := by omega
        have hpow_le : 2 ^ m ≤ Erdos980.leastNonresidue ℓ p - 1 := by
          rw [← hpm]; exact Nat.pow_log_le_self 2 hsub_ne
        exact Finset.mem_filter.mpr ⟨hp_base, by exact_mod_cast (by omega : 2 ^ m < Erdos980.leastNonresidue ℓ p)⟩
      have hpt : ∀ p ∈ S.filter (fun p ↦ shellIdx p = m),
          (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        intro p hp
        obtain ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
        have hgtY : Y < Erdos980.leastNonresidue ℓ p := by
          exact_mod_cast (Finset.mem_filter.mp hpS).2.1
        have hlt_pow : Erdos980.leastNonresidue ℓ p - 1 < 2 ^ (m + 1) := by
          rw [← hpm]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
        have hle_pow : Erdos980.leastNonresidue ℓ p ≤ 2 ^ (m + 1) := by omega
        exact_mod_cast hle_pow
      have hcnt := hx_single (2 ^ m) hym_ge hym_le
      have hlog2_le1 : (Real.log 2) ^ (2 : ℕ) ≤ 1 := by
        have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        have h1 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        nlinarith
      calc ∑ p ∈ S.filter (fun p ↦ shellIdx p = m), (Erdos980.leastNonresidue ℓ p : ℝ)
          ≤ ∑ _p ∈ S.filter (fun p ↦ shellIdx p = m), (2 : ℝ) ^ (m + 1) :=
            Finset.sum_le_sum hpt
        _ = ((S.filter (fun p ↦ shellIdx p = m)).card : ℝ) * (2 : ℝ) ^ (m + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((primesCongruentOneBelow ℓ x).filter
              (fun p ↦ ((2 ^ m : ℕ) : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ))).card : ℝ) *
              (2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_bad))
              (by positivity)
        _ ≤ (C_ℓ * ((Real.log ((2 ^ m : ℕ) : ℝ)) ^ (2 : ℕ) / ((2 ^ m : ℕ) : ℝ) ^ (2 : ℕ)) *
              (x / Real.log x)) * (2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = 2 * C_ℓ * (Real.log 2) ^ (2 : ℕ) * ((m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m) *
              (x / Real.log x) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, pow_succ]
            have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
            field_simp [h2m_ne]
            ring
        _ ≤ (2 * C_ℓ * ((m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m)) * (x / Real.log x) := by
            have hfac : 0 ≤ ((m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m) * (x / Real.log x) := by positivity
            have hcoef : 2 * C_ℓ * (Real.log 2) ^ (2 : ℕ) ≤ 2 * C_ℓ := by nlinarith
            nlinarith
    have htail := sum_Icc_sq_div_two_pow_le hm₀_10 hm₀_le_K
    have hm₀_eps : 2 * C_ℓ * (4 / (m₀ : ℝ)) ≤ ε := by
      have hceil : 8 * C_ℓ / ε ≤ (m₀ : ℝ) := by
        have h1 : Nat.ceil (8 * C_ℓ / ε) ≤ m₀ :=
          le_trans (by omega) ((le_max_right y_min _).trans hm₀_ge)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
      rw [show 2 * C_ℓ * (4 / (m₀ : ℝ)) = 8 * C_ℓ / (m₀ : ℝ) by ring, div_le_iff₀ hm₀_pos]
      have hmul := (div_le_iff₀ hε).mp hceil
      linarith
    calc ∑ m ∈ Finset.Icc m₀ K_x,
          ∑ p ∈ S.filter (fun p ↦ shellIdx p = m), (Erdos980.leastNonresidue ℓ p : ℝ)
        ≤ ∑ m ∈ Finset.Icc m₀ K_x,
            (2 * C_ℓ * ((m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m)) * (x / Real.log x) :=
          Finset.sum_le_sum hshell_le
      _ = (2 * C_ℓ * ∑ m ∈ Finset.Icc m₀ K_x, ((m : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ m)) *
            (x / Real.log x) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (2 * C_ℓ * (4 / (m₀ : ℝ))) * (x / Real.log x) := by
          gcongr
      _ ≤ ε * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right hm₀_eps hxdiv_nn

/-! ### 2. Single-Scale Fourth Moment for `ℓ = 2` -/

private noncomputable def oddPrimesFloor (x : ℝ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter Odd

private lemma abs_jacobiSym_le_one (a : ℤ) (b : ℕ) : |jacobiSym a b| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

private lemma sq_mul_squarefree_of_not_isSquare {u : ℕ} (hu : 1 ≤ u) (hnsq : ¬ IsSquare u) :
    ∃ d₀ s : ℕ, 2 ≤ d₀ ∧ 1 ≤ s ∧ Squarefree d₀ ∧ s ^ 2 * d₀ = u := by
  obtain ⟨s, d₀, heq, hsf⟩ := exists_sq_mul_squarefree u
  have hs_pos : 1 ≤ s := by
    rcases eq_or_ne s 0 with rfl | _
    · simp at heq; omega
    · omega
  have hd_pos : 1 ≤ d₀ := by
    rcases eq_or_ne d₀ 0 with rfl | _
    · simp at heq; omega
    · omega
  have hd2 : 2 ≤ d₀ := by
    rcases eq_or_lt_of_le hd_pos with rfl | hgt
    · exfalso; apply hnsq; exact ⟨s, by rw [← heq]; ring⟩
    · exact hgt
  exact ⟨d₀, s, hd2, hs_pos, hsf, heq⟩

private lemma jacobiSym_sq_left_eq_ite (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    jacobiSym ((s : ℤ) ^ 2) n = if Nat.Coprime s n then 1 else 0 := by
  rw [jacobiSym.pow_left]
  split_ifs with hcop
  · have h0 : jacobiSym (s : ℤ) n ≠ 0 := by
      rw [Ne, jacobiSym.eq_zero_iff]
      rintro ⟨_, hnot⟩
      exact hnot (by simpa [Int.gcd_natCast_natCast] using hcop)
    rcases jacobiSym.trichotomy (s : ℤ) n with h | h | h
    · exact absurd h h0
    · simp [h]
    · simp [h]
  · have hz : jacobiSym (s : ℤ) n = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨hn, by simpa [Int.gcd_natCast_natCast] using hcop⟩
    simp [hz]

private lemma fundamentalDiscriminantCharCast_odd_nat {d₀ : ℕ} (hd2 : 2 ≤ d₀) (hsf : Squarefree d₀) :
    let D : ℤ := TauCeti.Multiquadratic.fundamentalDiscriminant (d₀ : ℤ)
    have hD : Int.IsFundamentalDiscr D :=
      TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
        (Int.squarefree_natCast.mpr hsf)
    let χ : DirichletCharacter ℂ D.natAbs :=
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
    2 ≤ D.natAbs ∧ D.natAbs ≤ 4 * d₀ ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧
      ∀ n : ℕ, Odd n → χ (n : ZMod D.natAbs) = (jacobiSym (d₀ : ℤ) n : ℂ) := by
  intro D hD χ
  have hD_def : D = if (d₀ : ℤ) % 4 = 1 then (d₀ : ℤ) else 4 * (d₀ : ℤ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminant_def (d₀ : ℤ)
  have hD_pos : (2 : ℤ) ≤ D := by rw [hD_def]; split_ifs <;> omega
  have hD_le : D ≤ 4 * (d₀ : ℤ) := by rw [hD_def]; split_ifs <;> omega
  have hnat_ge : 2 ≤ D.natAbs := by omega
  have hnat_le : D.natAbs ≤ 4 * d₀ := by omega
  have hprim : χ.IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD
  have hne1 : χ ≠ 1 := by
    intro h1
    have hD1 :=
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) hD).mp h1
    omega
  refine ⟨hnat_ge, hnat_le, hprim, hne1, fun n hn ↦ ?_⟩
  dsimp [χ]
  have hcast : (n : ZMod D.natAbs) = ((n : ℤ) : ZMod D.natAbs) := by simp
  rw [hcast, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  have hval := TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD hn
  rw [hval]
  congr 1
  rw [hD_def]
  split_ifs with hmod
  · rfl
  · have hn0 : n ≠ 0 := hn.pos.ne'
    have _ : Nat.Coprime 2 n := hn.coprime_two_left
    rw [show 4 * (d₀ : ℤ) = ((2 : ℕ) : ℤ) ^ 2 * (d₀ : ℤ) by norm_num, jacobiSym.mul_left,
      jacobiSym_sq_left_eq_ite 2 hn0]
    split_ifs
    exact one_mul _

private lemma exists_siegelWalfisz_oddPrimesFloor_jacobiSym :
    ∃ c_sw > (0 : ℝ), ∃ C_sw > (0 : ℝ),
      ∀ (x : ℝ), 3 ≤ x →
      ∀ (u : ℕ), 1 ≤ u → ¬ IsSquare u → 4 * (u : ℝ) ≤ (Real.log x) ^ (17 : ℝ) →
        |(∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℝ))| ≤
          4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ) := by
  obtain ⟨c₃, hc₃_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, hC_pos, hswB⟩ := hsw 17 (by norm_num)
  refine ⟨c₃, hc₃_pos, C, hC_pos, fun x hx3 u hu hnsq hu_log ↦ ?_⟩
  obtain ⟨d₀, s, hd2, hs1, hsf, heq⟩ := sq_mul_squarefree_of_not_isSquare hu hnsq
  obtain ⟨hD_ge, hD_le, _, hne1, hval⟩ := fundamentalDiscriminantCharCast_odd_nat hd2 hsf
  set D : ℤ := TauCeti.Multiquadratic.fundamentalDiscriminant (d₀ : ℤ)
  have hD : Int.IsFundamentalDiscr D :=
    TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
      (Int.squarefree_natCast.mpr hsf)
  set q : ℕ := D.natAbs
  have _nz : NeZero q := ⟨by omega⟩
  set χ : DirichletCharacter ℂ q :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  set P_all : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set P_cop : Finset ℕ := P_all.filter (·.Coprime q)
  have hq_le_4u : q ≤ 4 * u := by
    have hd_le_u : d₀ ≤ u := by rw [← heq]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hdiff_le : ‖(∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ)) -
      ∑ p ∈ P_cop, χ (p : ZMod q)‖ ≤ 8 * (u : ℝ) := by
    have hs1_eq : ∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ) =
        ∑ p ∈ P_all, if Odd p then (jacobiSym (u : ℤ) p : ℂ) else 0 :=
      Finset.sum_filter Odd fun p ↦ (jacobiSym (u : ℤ) p : ℂ)
    have hs2_eq : ∑ p ∈ P_cop, χ (p : ZMod q) =
        ∑ p ∈ P_all, if p.Coprime q then χ (p : ZMod q) else 0 :=
      Finset.sum_filter (fun p : ℕ ↦ p.Coprime q) fun p ↦ χ (p : ZMod q)
    rw [hs1_eq, hs2_eq, ← Finset.sum_sub_distrib]
    let term : ℕ → ℂ := fun p ↦
      (if Odd p then (jacobiSym (u : ℤ) p : ℂ) else 0) -
        (if p.Coprime q then χ (p : ZMod q) else 0)
    have hvanish : ∀ p ∈ P_all, 4 * u < p → term p = 0 := by
      intro p hp hgt
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_odd : Odd p := hp_pr.eq_two_or_odd'.resolve_left (by omega)
      have hp_cop_q : p.Coprime q :=
        hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
          not_le.mpr (lt_of_le_of_lt hq_le_4u hgt) (Nat.le_of_dvd (by omega) hdvd)
      have hs_le_u : s ≤ u := by
        have hs2 : s ≤ s ^ 2 := by nlinarith
        have : s ^ 2 ≤ u := by rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      have _ : s.Coprime p :=
        (hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
          not_le.mpr (lt_of_le_of_lt (by omega : s ≤ 4 * u) hgt)
            (Nat.le_of_dvd (by omega) hdvd)).symm
      have hu_cast : (u : ℤ) = (s : ℤ) ^ 2 * (d₀ : ℤ) := by exact_mod_cast heq.symm
      have hj1 : jacobiSym (u : ℤ) p = jacobiSym (d₀ : ℤ) p := by
        rw [hu_cast, jacobiSym.mul_left, jacobiSym_sq_left_eq_ite s hp_pr.ne_zero]
        split_ifs
        simp
      have hj_eq : (jacobiSym (u : ℤ) p : ℂ) = χ (p : ZMod q) := by
        rw [hj1, hval p hp_odd]
      dsimp [term]
      split_ifs
      exact sub_eq_zero.mpr hj_eq
    have hsub_small : P_all.filter (· ≤ 4 * u) ⊆ Finset.Icc 1 (4 * u) := fun p hp ↦ by
      simp only [P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    have hsum_eq : ∑ p ∈ P_all, term p = ∑ p ∈ P_all.filter (· ≤ 4 * u), term p := by
      rw [Finset.sum_filter (fun p : ℕ ↦ p ≤ 4 * u) term]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      split_ifs with hle
      · rfl
      · exact hvanish p hp (by omega)
    have hterm_le : ∀ p : ℕ, ‖term p‖ ≤ 2 := fun p ↦ by
      dsimp [term]
      refine (norm_sub_le _ _).trans ?_
      have hb1 : ‖if Odd p then (jacobiSym (u : ℤ) p : ℂ) else 0‖ ≤ 1 := by
        split_ifs
        · rw [Complex.norm_intCast]
          exact_mod_cast abs_jacobiSym_le_one (u : ℤ) p
        · simp
      have hb2 : ‖if p.Coprime q then χ (p : ZMod q) else 0‖ ≤ 1 := by
        split_ifs
        · exact χ.norm_le_one p
        · simp
      linarith
    rw [hsum_eq]
    calc
      ‖∑ p ∈ P_all.filter (· ≤ 4 * u), term p‖
        ≤ ∑ p ∈ P_all.filter (· ≤ 4 * u), ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_all.filter (· ≤ 4 * u), (2 : ℝ) := Finset.sum_le_sum fun p _ ↦ hterm_le p
      _ = ((P_all.filter (· ≤ 4 * u)).card : ℝ) * 2 := by simp
      _ ≤ ((Finset.Icc 1 (4 * u)).card : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_small)) zero_le_two
      _ = 8 * (u : ℝ) := by simp; ring
  set R_cop : Finset ℕ := (Finset.range q).filter (·.Coprime q)
  have hmaps : ∀ p ∈ P_cop, p % q ∈ R_cop := fun p hp ↦ by
    have hcp : p.Coprime q := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime]
    exact hcp
  have hfiber : ∀ r ∈ R_cop,
      ∑ p ∈ P_cop.filter (fun p ↦ p % q = r), χ (p : ZMod q) =
        (Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ (r : ZMod q) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cop⟩
    rw [Finset.mem_range] at hr_lt
    have hset_eq : P_cop.filter (fun p ↦ p % q = r) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (r : ℤ) [ZMOD q]) := by
      ext p
      simp only [P_cop, P_all, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hI, hp⟩, _⟩, hmod⟩
        refine ⟨hI, hp, ?_⟩
        rw [← hmod]
        exact (Int.modEq_iff_dvd.mpr ⟨(p / q : ℕ), by push_cast; linarith [Nat.div_add_mod p q]⟩).symm
      · rintro ⟨hI, hp, hmod⟩
        have hnat_mod : p ≡ r [MOD q] := Int.natCast_modEq_iff.mp hmod
        have hpm : p % q = r := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hnat_mod
          exact hnat_mod
        have hp_cop : p.Coprime q := by
          rw [← ZMod.isUnit_iff_coprime, ← ZMod.natCast_mod, hpm, ZMod.isUnit_iff_coprime]
          exact hr_cop
        exact ⟨⟨⟨hI, hp⟩, hp_cop⟩, hpm⟩
    have hval_r : ∀ p ∈ P_cop.filter (fun p ↦ p % q = r), χ p = χ r := fun p hp ↦ by
      have hpm : p % q = r := (Finset.mem_filter.mp hp).2
      congr 1
      rw [← ZMod.natCast_mod p q, hpm]
    rw [Finset.sum_congr rfl hval_r, Finset.sum_const, hset_eq, ← Nat.primeCountingMod_def,
      nsmul_eq_mul]
  have hP_cop_sum : ∑ p ∈ P_cop, χ p =
      ∑ r ∈ R_cop, (Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl hfiber
  have hsum_R_zero : ∑ r ∈ R_cop, χ r = 0 := by
    have h1 : ∑ r ∈ R_cop, χ r = ∑ r ∈ Finset.range q, χ r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hcp
      · rfl
      · symm
        exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime r q).mp hcp)
    have h2 : ∑ r ∈ Finset.range q, χ r = ∑ a : ZMod q, χ a := by
      symm
      refine Finset.sum_bij (fun (a : ZMod q) _ ↦ a.val)
        (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a₁ _ a₂ _ h ↦ ZMod.val_injective q h)
        (fun r hr ↦ ⟨(r : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun a _ ↦ by rw [ZMod.natCast_zmod_val])
    rw [h1, h2]
    exact MulChar.sum_eq_zero_of_ne_one hne1
  have hq_log : (q : ℝ) ≤ (Real.log x) ^ (17 : ℝ) :=
    (show (q : ℝ) ≤ 4 * (u : ℝ) by exact_mod_cast hq_le_4u).trans hu_log
  have hmain_cop : ‖∑ p ∈ P_cop, χ p‖ ≤
      4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
    rw [hP_cop_sum]
    set L : ℂ := ((TauCeti.Real.logIntegral x / (q.totient : ℝ) : ℝ) : ℂ)
    have hzero_L : ∑ r ∈ R_cop, L * χ r = 0 := by
      rw [← Finset.mul_sum, hsum_R_zero, mul_zero]
    rw [← sub_zero (∑ r ∈ R_cop, _), ← hzero_L, ← Finset.sum_sub_distrib]
    calc
      ‖∑ r ∈ R_cop, ((Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ r - L * χ r)‖
        ≤ ∑ r ∈ R_cop, ‖(Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ r - L * χ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ R_cop, C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_cop : IsCoprime (r : ℤ) (q : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hr).2
          have hsw_r := hswB x (by linarith) q (by omega) hq_log (r : ℤ) hr_cop
          rw [← sub_mul, norm_mul]
          have hnorm_sub : ‖(Nat.primeCountingMod x q (r : ℤ) : ℂ) - L‖ =
              |(Nat.primeCountingMod x q (r : ℤ) : ℝ) -
                TauCeti.Real.logIntegral x / (q.totient : ℝ)| := by
            dsimp [L]
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm_sub]
          exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one r)).trans hsw_r
      _ = (R_cop.card : ℝ) * (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) := by simp
      _ ≤ 4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
          have hcard_le : (R_cop.card : ℝ) ≤ 4 * (u : ℝ) := by
            have h1 : R_cop.card ≤ (Finset.range q).card := Finset.card_filter_le _ _
            rw [Finset.card_range] at h1
            exact_mod_cast h1.trans hq_le_4u
          have hnn : 0 ≤ C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by positivity
          calc
            (R_cop.card : ℝ) * (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
              ≤ (4 * (u : ℝ)) * (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) :=
                mul_le_mul_of_nonneg_right hcard_le hnn
            _ = 4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by ring
  have hreal_norm : |(∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℝ))| =
      ‖∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ)‖ := by
    have hcast_sum : (∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ)) =
        (((∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal_norm]
  calc
    ‖∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ)‖
      = ‖(∑ p ∈ P_cop, χ (p : ZMod q)) +
          ((∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ)) - ∑ p ∈ P_cop, χ (p : ZMod q))‖ := by
          congr 1; ring
    _ ≤ ‖∑ p ∈ P_cop, χ (p : ZMod q)‖ +
          ‖(∑ p ∈ oddPrimesFloor x, (jacobiSym (u : ℤ) p : ℂ)) - ∑ p ∈ P_cop, χ (p : ZMod q)‖ :=
        norm_add_le _ _
    _ ≤ 4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) + 8 * (u : ℝ) :=
        add_le_add hmain_cop hdiff_le

private lemma prime_quadruple_isSquare_iff {q₁ q₂ q₃ q₄ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime) (hq₄ : q₄.Prime)
    (hsq : IsSquare (q₁ * q₂ * q₃ * q₄)) :
    (q₁ = q₂ ∧ q₃ = q₄) ∨ (q₁ = q₃ ∧ q₂ = q₄) ∨ (q₁ = q₄ ∧ q₂ = q₃) := by
  obtain ⟨m, hm⟩ := hsq
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hq₁.ne_zero hq₂.ne_zero) hq₃.ne_zero) hq₄.ne_zero) hm
  have hfact : ∀ p : ℕ, p.Prime →
      (if q₁ = p then 1 else 0) + (if q₂ = p then 1 else 0) +
        (if q₃ = p then 1 else 0) + (if q₄ = p then 1 else 0) = 2 * m.factorization p := by
    intro p _
    have hf := congrArg (fun n : ℕ ↦ n.factorization p) hm
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hq₁.ne_zero hq₂.ne_zero) hq₃.ne_zero)
          hq₄.ne_zero,
        Nat.factorization_mul (mul_ne_zero hq₁.ne_zero hq₂.ne_zero) hq₃.ne_zero,
        Nat.factorization_mul hq₁.ne_zero hq₂.ne_zero,
        Nat.factorization_mul hm0 hm0] at hf
    simp only [Finsupp.add_apply, hq₁.factorization, hq₂.factorization, hq₃.factorization,
      hq₄.factorization, Finsupp.single_apply] at hf
    omega
  have hf1 := hfact q₁ hq₁
  simp only [↓reduceIte] at hf1
  by_cases h12 : q₂ = q₁
  · left
    refine ⟨h12.symm, ?_⟩
    have hf3 := hfact q₃ hq₃
    by_cases h13 : q₁ = q₃
    · by_cases h41 : q₄ = q₁
      · exact (h41.trans h13).symm
      · simp only [h12, h13.symm, h41, ↓reduceIte] at hf1; omega
    · have h23 : q₂ ≠ q₃ := by omega
      simp only [h13, h23, ↓reduceIte] at hf3
      by_cases h43 : q₄ = q₃
      · exact h43.symm
      · simp only [h43, ↓reduceIte] at hf3; omega
  · by_cases h13 : q₃ = q₁
    · right; left
      refine ⟨h13.symm, ?_⟩
      have hf2 := hfact q₂ hq₂
      have h32 : q₃ ≠ q₂ := by omega
      have h12' : q₁ ≠ q₂ := by omega
      simp only [h12', h32, ↓reduceIte] at hf2
      by_cases h42 : q₄ = q₂
      · exact h42.symm
      · simp only [h42, ↓reduceIte] at hf2; omega
    · by_cases h14 : q₄ = q₁
      · right; right
        refine ⟨h14.symm, ?_⟩
        have hf2 := hfact q₂ hq₂
        have h42 : q₄ ≠ q₂ := by omega
        have h12' : q₁ ≠ q₂ := by omega
        simp only [h12', h42, ↓reduceIte] at hf2
        by_cases h32 : q₃ = q₂
        · exact h32.symm
        · simp only [h32, ↓reduceIte] at hf2; omega
      · simp only [h12, h13, h14, ↓reduceIte] at hf1
        omega

private lemma card_isSquare_quadruples_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (((Q ×ˢ Q) ×ˢ (Q ×ˢ Q)).filter
      (fun t ↦ IsSquare (t.1.1 * t.1.2 * t.2.1 * t.2.2))).card ≤ 3 * Q.card ^ 2 := by
  set D₁ := (Q ×ˢ Q).image (fun ab : ℕ × ℕ ↦ ((ab.1, ab.1), (ab.2, ab.2)))
  set D₂ := (Q ×ˢ Q).image (fun ab : ℕ × ℕ ↦ ((ab.1, ab.2), (ab.1, ab.2)))
  set D₃ := (Q ×ˢ Q).image (fun ab : ℕ × ℕ ↦ ((ab.1, ab.2), (ab.2, ab.1)))
  have hsub : ((Q ×ˢ Q) ×ˢ (Q ×ˢ Q)).filter
      (fun t ↦ IsSquare (t.1.1 * t.1.2 * t.2.1 * t.2.2)) ⊆ D₁ ∪ (D₂ ∪ D₃) := by
    intro ⟨⟨q₁, q₂⟩, ⟨q₃, q₄⟩⟩ ht
    obtain ⟨hmem, hsq⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hmem
    obtain ⟨⟨hq₁, hq₂⟩, ⟨hq₃, hq₄⟩⟩ := hmem
    rcases prime_quadruple_isSquare_iff (hQ q₁ hq₁) (hQ q₂ hq₂) (hQ q₃ hq₃) (hQ q₄ hq₄) hsq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(q₁, q₃), Finset.mem_product.mpr ⟨hq₁, hq₃⟩, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, rfl⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, rfl⟩))))
  calc (((Q ×ˢ Q) ×ˢ (Q ×ˢ Q)).filter
        (fun t ↦ IsSquare (t.1.1 * t.1.2 * t.2.1 * t.2.2))).card
      ≤ (D₁ ∪ (D₂ ∪ D₃)).card := Finset.card_le_card hsub
    _ ≤ D₁.card + (D₂ ∪ D₃).card := Finset.card_union_le _ _
    _ ≤ D₁.card + (D₂.card + D₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (Q ×ˢ Q).card + ((Q ×ˢ Q).card + (Q ×ˢ Q).card) :=
        Nat.add_le_add Finset.card_image_le
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ = 3 * Q.card ^ 2 := by rw [Finset.card_product]; ring

/-- Single-scale bad-prime count bound `#bad(y) ≤ C₂ * ((log y)^2 / y^2) * (x / log x)` for `ℓ = 2`. -/
theorem exists_single_scale_bound_two :
    ∃ (C₂ : ℝ) (y_min : ℕ), 0 < C₂ ∧ 3 ≤ y_min ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℕ, y_min ≤ y → (y : ℝ) ≤ (Real.log x) ^ (4 : ℕ) →
        (((primesCongruentOneBelow 2 x).filter
          (fun p ↦ (y : ℝ) < (Erdos980.leastNonresidue 2 p : ℝ))).card : ℝ) ≤
          C₂ * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) := by
  obtain ⟨y_min, hy_min4, hQ_ge⟩ := exists_auxPrimes_card_ge
  obtain ⟨c_sw, hc_sw_pos, C_sw, hC_sw_pos, hsw⟩ := exists_siegelWalfisz_oddPrimesFloor_jacobiSym
  have hpi_ub : ∀ᶠ x : ℝ in atTop, ((oddPrimesFloor x).card : ℝ) ≤ 2 * (x / Real.log x) := by
    have h := (tendsto_order.mp tendsto_primeCounting_mul_log_div_atTop_real).2 2 one_lt_two
    filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with x hx hx3
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hle_cnt : ((oddPrimesFloor x).card : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
      exact_mod_cast Finset.card_filter_le _ _
    have hmul := (div_lt_iff₀ hx_pos).mp hx
    have hdiv : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * (x / Real.log x) := by
      rw [← mul_div_assoc, le_div_iff₀ hlog_pos]; linarith
    exact hle_cnt.trans hdiv
  have hoff_ev : ∀ᶠ x : ℝ in atTop,
      4 * C_sw * (Real.log x) ^ (32 : ℕ) * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
        8 * (Real.log x) ^ (32 : ℕ) ≤ x / (Real.log x) ^ (9 : ℕ) := by
    have hlim1 : Tendsto (fun x : ℝ ↦
        4 * C_sw * (Real.log x) ^ (41 : ℕ) * Real.exp (-c_sw * Real.sqrt (Real.log x)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ ↦ 4 * C_sw * u ^ (82 : ℕ) * Real.exp (-c_sw * u))
          atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 82).comp
          (Tendsto.const_mul_atTop hc_sw_pos tendsto_id)
        have h2 := h1.const_mul (4 * C_sw / c_sw ^ (82 : ℕ))
        rw [mul_zero] at h2
        refine h2.congr fun u ↦ ?_
        dsimp only [Function.comp_def, id_eq]
        have hc0 : c_sw ≠ 0 := hc_sw_pos.ne'
        field_simp
      have hcomp := hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      dsimp only [Function.comp_def]
      have hpow : (Real.sqrt (Real.log x)) ^ (82 : ℕ) = (Real.log x) ^ (41 : ℕ) := by
        rw [show (82 : ℕ) = 2 * 41 by norm_num, pow_mul, Real.sq_sqrt (Real.log_nonneg hx1)]
      rw [hpow]
    have hlim2 : Tendsto (fun x : ℝ ↦ 8 * (Real.log x) ^ (41 : ℕ) / x) atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_atTop (r := (1 / 41 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
      have hp := h0.pow 41
      have hm := hp.const_mul 8
      simp only [zero_pow (by norm_num : 41 ≠ 0), mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 41 : ℝ)) 41, ← Real.rpow_mul hx0.le]
      norm_num
      ring
    filter_upwards [(tendsto_order.mp hlim1).2 (1 / 2) (by norm_num),
      (tendsto_order.mp hlim2).2 (1 / 2) (by norm_num),
      eventually_ge_atTop (Real.exp 1)] with x h1 h2 hx1
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
    have hlog_pos : 0 < Real.log x := by
      have : 1 ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx1
      linarith
    rw [le_div_iff₀ (pow_pos hlog_pos 9)]
    have h2' : 8 * (Real.log x) ^ (41 : ℕ) < (1 / 2 : ℝ) * x := (div_lt_iff₀ hx_pos).mp h2
    have h1' : 4 * C_sw * (Real.log x) ^ (41 : ℕ) * Real.exp (-c_sw * Real.sqrt (Real.log x)) * x ≤
        (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_right h1.le hx_pos.le
    calc (4 * C_sw * (Real.log x) ^ (32 : ℕ) * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
          8 * (Real.log x) ^ (32 : ℕ)) * (Real.log x) ^ (9 : ℕ)
        = 4 * C_sw * (Real.log x) ^ (41 : ℕ) * Real.exp (-c_sw * Real.sqrt (Real.log x)) * x +
            8 * (Real.log x) ^ (41 : ℕ) := by ring
      _ ≤ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x := by linarith
      _ = x := by ring
  refine ⟨97, y_min, by norm_num, by omega, ?_⟩
  filter_upwards [hpi_ub, hoff_ev, eventually_ge_atTop (Real.exp 4)] with x hpi hoff hx4 y hy_min hy_log4
  have hx3 : (3 : ℝ) ≤ x := by
    have he1 : (3 : ℝ) ≤ Real.exp 4 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hp : (2 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ zero_le_two this 4
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      linarith
    exact he1.trans hx4
  have hx_pos : 0 < x := by linarith
  have hlog_ge4 : 4 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hx4
  have hlog_pos : 0 < Real.log x := by linarith
  set Q := auxPrimes 2 y
  have hy4 : 4 ≤ y := hy_min4.trans hy_min
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlogy_ge1 : 1 ≤ Real.log (y : ℝ) := by
    have he_le_y : Real.exp 1 ≤ (y : ℝ) := by
      have hy4_r : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
      linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le_y
  have hQ_lb : (y : ℝ) / (2 * Real.log (y : ℝ)) ≤ (Q.card : ℝ) := hQ_ge 2 y hy_min
  have hQ_pos : 0 < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQ_lb
  have hQ_ge1 : (1 : ℝ) ≤ (Q.card : ℝ) := by
    have hpos_nat : 0 < Q.card := by exact_mod_cast hQ_pos
    exact_mod_cast hpos_nat
  have hQ_le_y : (Q.card : ℝ) ≤ (y : ℝ) := by
    have hsub : Q ⊆ Finset.Icc 1 y := fun q hq ↦
      (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : Q.card ≤ y)
  set bad := (primesCongruentOneBelow 2 x).filter
    (fun p ↦ (y : ℝ) < (Erdos980.leastNonresidue 2 p : ℝ))
  have hbad_sub : bad ⊆ oddPrimesFloor x := by
    intro p hp
    obtain ⟨hp_cong, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_bel, hp_mod⟩ := Finset.mem_filter.mp hp_cong
    obtain ⟨hp_lt_ceil, hp_pr⟩ := Nat.mem_primesBelow.mp hp_bel
    have hp_lt_x : (p : ℝ) < x := Nat.lt_ceil.mp hp_lt_ceil
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, Nat.le_floor hp_lt_x.le⟩, hp_pr⟩,
      Nat.odd_iff.mpr hp_mod⟩
  have hbad_jac : ∀ p ∈ bad,
      (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ) = (Q.card : ℝ) ^ (4 : ℕ) := by
    intro p hp
    obtain ⟨hp_cong, hy_lt_nr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_bel, hp_mod⟩ := Finset.mem_filter.mp hp_cong
    have hp_pr : p.Prime := (Nat.mem_primesBelow.mp hp_bel).2
    have _ : Fact p.Prime := ⟨hp_pr⟩
    have hnr_lt_p : Erdos980.leastNonresidue 2 p < p :=
      leastNonresidue_lt_prime le_rfl hp_pr hp_mod
    have hy_lt_nr_nat : y < Erdos980.leastNonresidue 2 p := by exact_mod_cast hy_lt_nr
    have hq_one : ∀ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ) = 1 := by
      intro q hq
      obtain ⟨_, hq_filt⟩ := Finset.mem_erase.mp hq
      obtain ⟨hq_Icc, hq_pr⟩ := Finset.mem_filter.mp hq_filt
      have hq_le_y : q ≤ y := (Finset.mem_Icc.mp hq_Icc).2
      have hq_lt_nr : q < Erdos980.leastNonresidue 2 p := lt_of_le_of_lt hq_le_y hy_lt_nr_nat
      obtain ⟨z, hz⟩ := exists_pow_eq_of_lt_leastNonresidue hq_pr.pos hq_lt_nr
      have hq_lt_p : q < p := lt_trans hq_lt_nr hnr_lt_p
      have hqz_ne : ((q : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hq_pr.pos hq_lt_p
      have hisSq : IsSquare ((q : ℤ) : ZMod p) := ⟨z, by rw [Int.cast_natCast, ← hz, sq]⟩
      have hleg : legendreSym p (q : ℤ) = 1 := (legendreSym.eq_one_iff p hqz_ne).mpr hisSq
      rw [← jacobiSym.legendreSym.to_jacobiSym, hleg, Int.cast_one]
    rw [Finset.sum_congr rfl hq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bound `(bad.card : ℝ) * Q.card^4` by the fourth moment over `oddPrimesFloor x`:
  have hmoment_lb : (bad.card : ℝ) * (Q.card : ℝ) ^ (4 : ℕ) ≤
      ∑ p ∈ oddPrimesFloor x, (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ) := by
    calc (bad.card : ℝ) * (Q.card : ℝ) ^ (4 : ℕ)
        = ∑ _p ∈ bad, (Q.card : ℝ) ^ (4 : ℕ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ bad, (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ) :=
          (Finset.sum_congr rfl hbad_jac).symm
      _ ≤ ∑ p ∈ oddPrimesFloor x, (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ ↦ even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_nonneg _
  -- Expand fourth power into quadruple sum over `(Q ×ˢ Q) ×ˢ (Q ×ˢ Q)`:
  set Quad := (Q ×ˢ Q) ×ˢ (Q ×ˢ Q)
  have hexpand : ∑ p ∈ oddPrimesFloor x, (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ) =
      ∑ t ∈ Quad, ∑ p ∈ oddPrimesFloor x,
        (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) := by
    have hpt : ∀ p ∈ oddPrimesFloor x,
        (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ) =
          ∑ t ∈ Quad, (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) := by
      intro p _
      have h2 : (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (2 : ℕ) =
          ∑ ab ∈ Q ×ˢ Q, (jacobiSym (ab.1 : ℤ) p : ℝ) * (jacobiSym (ab.2 : ℤ) p : ℝ) := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      calc (∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (4 : ℕ)
          = ((∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (2 : ℕ)) *
              ((∑ q ∈ Q, (jacobiSym (q : ℤ) p : ℝ)) ^ (2 : ℕ)) := by ring
        _ = ∑ t ∈ Quad, ((jacobiSym (t.1.1 : ℤ) p : ℝ) * (jacobiSym (t.1.2 : ℤ) p : ℝ)) *
              ((jacobiSym (t.2.1 : ℤ) p : ℝ) * (jacobiSym (t.2.2 : ℤ) p : ℝ)) := by
            rw [h2, Finset.sum_mul_sum, ← Finset.sum_product']
        _ = ∑ t ∈ Quad, (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            push_cast
            rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
            push_cast
            ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  set Quad_sq := Quad.filter (fun t ↦ IsSquare (t.1.1 * t.1.2 * t.2.1 * t.2.2))
  set Quad_nsq := Quad.filter (fun t ↦ ¬ IsSquare (t.1.1 * t.1.2 * t.2.1 * t.2.2))
  rw [hexpand, ← Finset.sum_filter_add_sum_filter_not Quad
    (fun t ↦ IsSquare (t.1.1 * t.1.2 * t.2.1 * t.2.2))] at hmoment_lb
  -- Diagonal bound:
  have hdiag : ∑ t ∈ Quad_sq, ∑ p ∈ oddPrimesFloor x,
        (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) ≤
      6 * (Q.card : ℝ) ^ (2 : ℕ) * (x / Real.log x) := by
    have hinner : ∀ t ∈ Quad_sq,
        ∑ p ∈ oddPrimesFloor x, (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) ≤
          2 * (x / Real.log x) := by
      intro t _
      calc ∑ p ∈ oddPrimesFloor x, (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ)
          ≤ ∑ p ∈ oddPrimesFloor x, |(jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ)| :=
            Finset.sum_le_sum fun p _ ↦ le_abs_self _
        _ ≤ ∑ _p ∈ oddPrimesFloor x, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ by exact_mod_cast abs_jacobiSym_le_one _ p
        _ = ((oddPrimesFloor x).card : ℝ) := by simp
        _ ≤ 2 * (x / Real.log x) := hpi
    have hcard_sq : (Quad_sq.card : ℝ) ≤ 3 * (Q.card : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast card_isSquare_quadruples_le Q hQ_prime
    calc ∑ t ∈ Quad_sq, ∑ p ∈ oddPrimesFloor x,
          (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ)
        ≤ ∑ _t ∈ Quad_sq, 2 * (x / Real.log x) := Finset.sum_le_sum hinner
      _ = (Quad_sq.card : ℝ) * (2 * (x / Real.log x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (Q.card : ℝ) ^ (2 : ℕ)) * (2 * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_right hcard_sq (by positivity)
      _ = 6 * (Q.card : ℝ) ^ (2 : ℕ) * (x / Real.log x) := by ring
  -- Off-diagonal bound:
  have hoff_sum : ∑ t ∈ Quad_nsq, ∑ p ∈ oddPrimesFloor x,
        (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) ≤
      x / (Real.log x) ^ (9 : ℕ) := by
    have hy4_log16 : (y : ℝ) ^ (4 : ℕ) ≤ (Real.log x) ^ (16 : ℕ) := by
      calc (y : ℝ) ^ (4 : ℕ) ≤ ((Real.log x) ^ (4 : ℕ)) ^ (4 : ℕ) :=
            pow_le_pow_left₀ hy_pos.le hy_log4 4
        _ = (Real.log x) ^ (16 : ℕ) := by ring
    have hinner : ∀ t ∈ Quad_nsq,
        ∑ p ∈ oddPrimesFloor x, (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) ≤
          4 * (Real.log x) ^ (16 : ℕ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
            8 * (Real.log x) ^ (16 : ℕ) := by
      intro t ht
      obtain ⟨ht_mem, hnsq⟩ := Finset.mem_filter.mp ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at ht_mem
      obtain ⟨⟨hq₁, hq₂⟩, ⟨hq₃, hq₄⟩⟩ := ht_mem
      set u : ℕ := t.1.1 * t.1.2 * t.2.1 * t.2.2
      have hle_y : ∀ q ∈ Q, q ≤ y := fun q hq ↦
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1).2
      have hu_pos : 1 ≤ u :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hQ_prime _ hq₁).pos (hQ_prime _ hq₂).pos)
          (hQ_prime _ hq₃).pos) (hQ_prime _ hq₄).pos
      have hu_le_y4 : u ≤ y ^ 4 := by
        calc t.1.1 * t.1.2 * t.2.1 * t.2.2
            ≤ y * y * y * y := Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (hle_y _ hq₁) (hle_y _ hq₂)) (hle_y _ hq₃))
              (hle_y _ hq₄)
          _ = y ^ 4 := by ring
      have hu_le_log16 : (u : ℝ) ≤ (Real.log x) ^ (16 : ℕ) :=
        (show (u : ℝ) ≤ (y : ℝ) ^ (4 : ℕ) by exact_mod_cast hu_le_y4).trans hy4_log16
      have h4u_le_log17 : 4 * (u : ℝ) ≤ (Real.log x) ^ (17 : ℝ) := by
        rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc 4 * (u : ℝ) ≤ (Real.log x) * (Real.log x) ^ (16 : ℕ) :=
              mul_le_mul hlog_ge4 hu_le_log16 (Nat.cast_nonneg u) hlog_pos.le
          _ = (Real.log x) ^ (17 : ℕ) := by ring
      have hsw_t := (le_abs_self _).trans (hsw x hx3 u hu_pos hnsq h4u_le_log17)
      refine hsw_t.trans ?_
      have h1 : 4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤
          4 * (Real.log x) ^ (16 : ℕ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) := by
        gcongr
      linarith
    have hcard_nsq : (Quad_nsq.card : ℝ) ≤ (Real.log x) ^ (16 : ℕ) := by
      have h1 : Quad_nsq.card ≤ Quad.card := Finset.card_filter_le _ _
      have h2 : (Quad.card : ℝ) = (Q.card : ℝ) ^ (4 : ℕ) := by
        simp only [Quad, Finset.card_product]
        push_cast; ring
      calc (Quad_nsq.card : ℝ) ≤ (Quad.card : ℝ) := by exact_mod_cast h1
        _ = (Q.card : ℝ) ^ (4 : ℕ) := h2
        _ ≤ (y : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le_y 4
        _ ≤ (Real.log x) ^ (16 : ℕ) := hy4_log16
    calc ∑ t ∈ Quad_nsq, ∑ p ∈ oddPrimesFloor x,
          (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ)
        ≤ ∑ _t ∈ Quad_nsq,
            (4 * (Real.log x) ^ (16 : ℕ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
              8 * (Real.log x) ^ (16 : ℕ)) := Finset.sum_le_sum hinner
      _ = (Quad_nsq.card : ℝ) *
            (4 * (Real.log x) ^ (16 : ℕ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
              8 * (Real.log x) ^ (16 : ℕ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x) ^ (16 : ℕ) *
            (4 * (Real.log x) ^ (16 : ℕ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
              8 * (Real.log x) ^ (16 : ℕ)) :=
          mul_le_mul_of_nonneg_right hcard_nsq (by positivity)
      _ = 4 * C_sw * (Real.log x) ^ (32 : ℕ) * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
            8 * (Real.log x) ^ (32 : ℕ) := by ring
      _ ≤ x / (Real.log x) ^ (9 : ℕ) := hoff
  -- Divide by `Q.card ^ 4`:
  have hQ4_pos : 0 < (Q.card : ℝ) ^ (4 : ℕ) := pow_pos hQ_pos 4
  have hQ4_ge1 : (1 : ℝ) ≤ (Q.card : ℝ) ^ (4 : ℕ) := one_le_pow₀ hQ_ge1
  have hbad_div : (bad.card : ℝ) ≤
      (6 / (Q.card : ℝ) ^ (2 : ℕ)) * (x / Real.log x) + x / (Real.log x) ^ (9 : ℕ) := by
    rw [← le_div_iff₀ hQ4_pos] at hmoment_lb
    refine hmoment_lb.trans ?_
    have hadd : (∑ t ∈ Quad_sq, ∑ p ∈ oddPrimesFloor x,
          (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ) +
        ∑ t ∈ Quad_nsq, ∑ p ∈ oddPrimesFloor x,
          (jacobiSym ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℤ) p : ℝ)) / (Q.card : ℝ) ^ (4 : ℕ) ≤
        (6 * (Q.card : ℝ) ^ (2 : ℕ) * (x / Real.log x)) / (Q.card : ℝ) ^ (4 : ℕ) +
          (x / (Real.log x) ^ (9 : ℕ)) / (Q.card : ℝ) ^ (4 : ℕ) := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right hdiag hQ4_pos.le)
        (div_le_div_of_nonneg_right hoff_sum hQ4_pos.le)
    refine hadd.trans (add_le_add ?_ ?_)
    · have hQ_ne : (Q.card : ℝ) ≠ 0 := hQ_pos.ne'
      field_simp [hQ_ne]; exact le_rfl
    · exact div_le_self (by positivity) hQ4_ge1
  have hinv_Q2 : 6 / (Q.card : ℝ) ^ (2 : ℕ) ≤
      24 * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) := by
    have hsq : ((y : ℝ) / (2 * Real.log (y : ℝ))) ^ (2 : ℕ) ≤ (Q.card : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hQ_lb 2
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
      (by positivity) hsq
    refine h1.trans_eq ?_
    have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
    have hly_ne : Real.log (y : ℝ) ≠ 0 := by linarith
    field_simp [hy_ne, hly_ne]
    ring
  have hlog9_le : x / (Real.log x) ^ (9 : ℕ) ≤
      ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) := by
    have hy2_le : (y : ℝ) ^ (2 : ℕ) ≤ (Real.log x) ^ (8 : ℕ) := by
      calc (y : ℝ) ^ (2 : ℕ) ≤ ((Real.log x) ^ (4 : ℕ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hy_pos.le hy_log4 2
        _ = (Real.log x) ^ (8 : ℕ) := by ring
    have h1 : 1 / (Real.log x) ^ (8 : ℕ) ≤ (Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ) := by
      calc 1 / (Real.log x) ^ (8 : ℕ)
          ≤ 1 / (y : ℝ) ^ (2 : ℕ) :=
            one_div_le_one_div_of_le (pow_pos hy_pos 2) hy2_le
        _ ≤ (Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right (one_le_pow₀ hlogy_ge1) (by positivity)
    calc x / (Real.log x) ^ (9 : ℕ)
        = (1 / (Real.log x) ^ (8 : ℕ)) * (x / Real.log x) := by
            field_simp [hlog_pos.ne']
      _ ≤ ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
  calc (bad.card : ℝ)
      ≤ (6 / (Q.card : ℝ) ^ (2 : ℕ)) * (x / Real.log x) + x / (Real.log x) ^ (9 : ℕ) := hbad_div
    _ ≤ (24 * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ))) * (x / Real.log x) +
          ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) :=
        add_le_add (mul_le_mul_of_nonneg_right hinv_Q2 (by positivity)) hlog9_le
    _ ≤ 97 * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) := by
        have : 0 ≤ ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) := by
          positivity
        linarith

/-! ### 3. Odd-Prime Character Fourth Moment, Kummer Extensions, and Prime Coefficients -/

section OddPrimeAlgebra

open IsDedekindDomain Polynomial
open scoped nonZeroDivisors

/-- Indicator of `ℓ`-th power residues modulo `p`. -/
noncomputable def powResInd (ℓ p n : ℕ) : ℝ :=
  open Classical in if ∃ x : ZMod p, x ^ ℓ = (n : ZMod p) then 1 else 0

private lemma powResInd_le_one (ℓ p n : ℕ) : powResInd ℓ p n ≤ 1 := by
  dsimp [powResInd]
  split_ifs <;> norm_num

private lemma powResInd_nonneg (ℓ p n : ℕ) : 0 ≤ powResInd ℓ p n := by
  dsimp [powResInd]
  split_ifs <;> norm_num

private lemma dirichletChar_pow_eq_one_of_not_dvd {ℓ p n : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ_pow : χ ^ ℓ = 1) (hnp : ¬ (p ∣ n)) :
    (χ (n : ZMod p)) ^ ℓ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hnz : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let u : (ZMod p)ˣ := Units.mk0 (n : ZMod p) hnz
  have hu : (u : ZMod p) = (n : ZMod p) := rfl
  rw [← hu, ← MulChar.pow_apply_coe, hχ_pow, MulChar.one_apply (Units.isUnit u)]

private lemma sum_Icc_char_pow_eq_powResInd {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ_pow : χ ^ ℓ = 1)
    (hχ_det : ∀ n : ℕ, ¬ (p ∣ n) →
      ((∃ x : ZMod p, x ^ ℓ = (n : ZMod p)) ↔ χ (n : ZMod p) = 1))
    {n : ℕ} (hnp : ¬ (p ∣ n)) :
    ∑ a ∈ Finset.Icc 1 (ℓ - 1), (χ (n : ZMod p)) ^ a =
      (((ℓ : ℝ) * powResInd ℓ p n - 1 : ℝ) : ℂ) := by
  have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
  set ζ : ℂ := χ (n : ZMod p)
  have hζ_pow : ζ ^ ℓ = 1 := dirichletChar_pow_eq_one_of_not_dvd hp hχ_pow hnp
  have hrange : ∑ a ∈ Finset.range ℓ, ζ ^ a = 1 + ∑ a ∈ Finset.Icc 1 (ℓ - 1), ζ ^ a := by
    have h1 : Finset.range ℓ = insert 0 (Finset.Icc 1 (ℓ - 1)) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert (by simp), pow_zero]
  by_cases hres : ∃ x : ZMod p, x ^ ℓ = (n : ZMod p)
  · have hζ1 : ζ = 1 := (hχ_det n hnp).mp hres
    have hind : powResInd ℓ p n = 1 := by simp [powResInd, hres]
    rw [hind, mul_one, hζ1]
    simp only [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hℓ1]
    push_cast
    ring
  · have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hres ((hχ_det n hnp).mpr h1)
    have hind : powResInd ℓ p n = 0 := by simp [powResInd, hres]
    have hgeom : (∑ a ∈ Finset.range ℓ, ζ ^ a) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    have hsum0 : ∑ a ∈ Finset.range ℓ, ζ ^ a = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hind, mul_zero, zero_sub]
    rw [hrange] at hsum0
    push_cast
    linear_combination hsum0

private lemma fourth_moment_char_eq {ℓ p y : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hmod : p % ℓ = 1) (hyp : y < p) :
    let Q := auxPrimes ℓ y
    (0 ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ (Q ×ˢ Q),
      ((ℓ : ℝ) * powResInd ℓ p (t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1)) - 1)) ∧
    ((y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) →
      (Q.card : ℝ) ^ (4 : ℕ) ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ (Q ×ˢ Q),
        ((ℓ : ℝ) * powResInd ℓ p (t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1)) - 1)) := by
  intro Q
  have : Fact p.Prime := ⟨hp⟩
  have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  obtain ⟨χ, -, -, hχ_pow, hχ_det⟩ := exists_primitive_order_dirichletCharacter hℓ hp hmod
  have hQ_ndvd : ∀ q ∈ Q, ¬ (p ∣ q) := by
    intro q hq hdvd
    have hq_mem := (Finset.mem_erase.mp hq).2
    have hq_le : q ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
    have hq_pos : 0 < q := (Finset.mem_filter.mp hq_mem).2.pos
    exact absurd (Nat.le_of_dvd hq_pos hdvd) (by omega)
  have hQ_conj : ∀ q ∈ Q, starRingEnd ℂ (χ (q : ZMod p)) = (χ (q : ZMod p)) ^ (ℓ - 1) := by
    intro q hq
    have hpow1 : (χ (q : ZMod p)) ^ ℓ = 1 :=
      dirichletChar_pow_eq_one_of_not_dvd hp hχ_pow (hQ_ndvd q hq)
    have hnorm1 : ‖χ (q : ZMod p)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow1 hℓ.ne_zero
    have hmul1 : χ (q : ZMod p) * starRingEnd ℂ (χ (q : ZMod p)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow, Complex.ofReal_one]
    have hmul2 : χ (q : ZMod p) * (χ (q : ZMod p)) ^ (ℓ - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hℓ1, hpow1]
    have hne0 : χ (q : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    exact mul_left_cancel₀ hne0 (hmul1.trans hmul2.symm)
  have hnorm4 : ∀ a : ℕ,
      ((‖∑ q ∈ Q, (χ (q : ZMod p)) ^ a‖ ^ (4 : ℕ) : ℝ) : ℂ) =
        ∑ t ∈ (Q ×ˢ Q) ×ˢ (Q ×ˢ Q),
          (χ ((t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1) : ℕ) : ZMod p)) ^ a := by
    intro a
    set S : ℂ := ∑ q ∈ Q, (χ (q : ZMod p)) ^ a
    have h1 : ((‖S‖ ^ (4 : ℕ) : ℝ) : ℂ) = (S * S) * (starRingEnd ℂ S * starRingEnd ℂ S) := by
      have hsq : ((‖S‖ ^ (2 : ℕ) : ℝ) : ℂ) = S * starRingEnd ℂ S := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      calc ((‖S‖ ^ (4 : ℕ) : ℝ) : ℂ)
          = ((‖S‖ ^ (2 : ℕ) : ℝ) : ℂ) * ((‖S‖ ^ (2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        _ = (S * starRingEnd ℂ S) * (S * starRingEnd ℂ S) := by rw [hsq]
        _ = (S * S) * (starRingEnd ℂ S * starRingEnd ℂ S) := by ring
    have hconjS : starRingEnd ℂ S = ∑ q ∈ Q, (χ ((q ^ (ℓ - 1) : ℕ) : ZMod p)) ^ a := by
      dsimp [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [map_pow, hQ_conj q hq,
        show χ ((q ^ (ℓ - 1) : ℕ) : ZMod p) = (χ (q : ZMod p)) ^ (ℓ - 1) by
          rw [Nat.cast_pow, map_pow]]
    have hSS : S * S = ∑ p1 ∈ Q ×ˢ Q, (χ (p1.1 : ZMod p)) ^ a * (χ (p1.2 : ZMod p)) ^ a := by
      dsimp [S]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hCC : starRingEnd ℂ S * starRingEnd ℂ S =
        ∑ p2 ∈ Q ×ˢ Q,
          (χ ((p2.1 ^ (ℓ - 1) : ℕ) : ZMod p)) ^ a * (χ ((p2.2 ^ (ℓ - 1) : ℕ) : ZMod p)) ^ a := by
      rw [hconjS, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [h1, hSS, hCC, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    rw [map_mul, map_mul, map_mul, mul_pow, mul_pow, mul_pow]
    ring
  have hprod_ndvd : ∀ t ∈ (Q ×ˢ Q) ×ˢ (Q ×ˢ Q),
      ¬ (p ∣ t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1)) := by
    intro t ht hdvd
    rcases Finset.mem_product.mp ht with ⟨ht1, ht2⟩
    rcases Finset.mem_product.mp ht1 with ⟨hq1, hq2⟩
    rcases Finset.mem_product.mp ht2 with ⟨hq3, hq4⟩
    rcases hp.prime.dvd_mul.mp hdvd with h123 | h4
    · rcases hp.prime.dvd_mul.mp h123 with h12 | h3
      · rcases hp.prime.dvd_mul.mp h12 with h1 | h2
        · exact hQ_ndvd t.1.1 hq1 h1
        · exact hQ_ndvd t.1.2 hq2 h2
      · exact hQ_ndvd t.2.1 hq3 (hp.prime.dvd_of_dvd_pow h3)
    · exact hQ_ndvd t.2.2 hq4 (hp.prime.dvd_of_dvd_pow h4)
  have hid : ∑ a ∈ Finset.Icc 1 (ℓ - 1), ‖∑ q ∈ Q, (χ (q : ZMod p)) ^ a‖ ^ (4 : ℕ) =
      ∑ t ∈ (Q ×ˢ Q) ×ˢ (Q ×ˢ Q),
        ((ℓ : ℝ) * powResInd ℓ p (t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1)) - 1) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [hnorm4]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact sum_Icc_char_pow_eq_powResInd hℓ hp hχ_pow hχ_det (hprod_ndvd t ht)
  rw [← hid]
  refine ⟨Finset.sum_nonneg fun a _ ↦ by positivity, fun hbad ↦ ?_⟩
  have h1_mem : 1 ∈ Finset.Icc 1 (ℓ - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have ha1 : ‖∑ q ∈ Q, (χ (q : ZMod p)) ^ 1‖ ^ (4 : ℕ) = (Q.card : ℝ) ^ (4 : ℕ) := by
    have hq1 : ∀ q ∈ Q, (χ (q : ZMod p)) ^ 1 = 1 := by
      intro q hq
      rw [pow_one]
      have hq_mem := (Finset.mem_erase.mp hq).2
      have hq_le : q ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
      have hq_pos : 0 < q := (Finset.mem_filter.mp hq_mem).2.pos
      have hlt : q < Erdos980.leastNonresidue ℓ p := by
        exact_mod_cast (show (q : ℝ) ≤ y by exact_mod_cast hq_le).trans_lt hbad
      exact (hχ_det q (hQ_ndvd q hq)).mp (exists_pow_eq_of_lt_leastNonresidue hq_pos hlt)
    rw [Finset.sum_congr rfl hq1, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  rw [← ha1]
  exact Finset.single_le_sum (f := fun a ↦ ‖∑ q ∈ Q, (χ (q : ZMod p)) ^ a‖ ^ (4 : ℕ))
    (fun a _ ↦ by positivity) h1_mem

private lemma card_isPow_quadruples_le {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    {Q : Finset ℕ} (hQ_pr : ∀ q ∈ Q, q.Prime) :
    (open Classical in (((Q ×ˢ Q) ×ˢ (Q ×ˢ Q)).filter
      (fun t : (ℕ × ℕ) × (ℕ × ℕ) ↦ ∃ m : ℕ,
        m ^ ℓ = t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1))).card) ≤
      2 * Q.card ^ (2 : ℕ) := by
  classical
  have hℓ3 : 3 ≤ ℓ := by
    rcases hodd with ⟨k, hk⟩
    have := hℓ.two_le
    omega
  let f₁ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p ↦ ((p.1, p.2), (p.1, p.2))
  let f₂ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p ↦ ((p.1, p.2), (p.2, p.1))
  let S_pow := ((Q ×ˢ Q) ×ˢ (Q ×ˢ Q)).filter
    (fun t : (ℕ × ℕ) × (ℕ × ℕ) ↦ ∃ m : ℕ,
      m ^ ℓ = t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1))
  have hsub : S_pow ⊆ (Q ×ˢ Q).image f₁ ∪ (Q ×ˢ Q).image f₂ := by
    intro t ht
    obtain ⟨htQ, m, hm⟩ := Finset.mem_filter.mp ht
    rcases Finset.mem_product.mp htQ with ⟨ht1, ht2⟩
    rcases Finset.mem_product.mp ht1 with ⟨hq1Q, hq2Q⟩
    rcases Finset.mem_product.mp ht2 with ⟨hq3Q, hq4Q⟩
    have hp1 : t.1.1.Prime := hQ_pr t.1.1 hq1Q
    have hp2 : t.1.2.Prime := hQ_pr t.1.2 hq2Q
    have hp3 : t.2.1.Prime := hQ_pr t.2.1 hq3Q
    have hp4 : t.2.2.Prime := hQ_pr t.2.2 hq4Q
    have hcount : ∀ q : ℕ,
        (if q = t.1.1 then 1 else 0) + (if q = t.1.2 then 1 else 0) =
          (if q = t.2.1 then 1 else 0) + (if q = t.2.2 then 1 else 0) := by
      intro q
      have hfac := congrArg (fun n : ℕ ↦ n.factorization q) hm
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero hp1.ne_zero hp2.ne_zero)
          (pow_ne_zero _ hp3.ne_zero)) (pow_ne_zero _ hp4.ne_zero),
        Nat.factorization_mul (mul_ne_zero hp1.ne_zero hp2.ne_zero) (pow_ne_zero _ hp3.ne_zero),
        Nat.factorization_mul hp1.ne_zero hp2.ne_zero,
        Nat.factorization_pow, Nat.factorization_pow] at hfac
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hp1.factorization, hp2.factorization, hp3.factorization, hp4.factorization,
        Finsupp.single_apply] at hfac
      set c₁ : ℕ := (if t.1.1 = q then 1 else 0) + (if t.1.2 = q then 1 else 0)
      set c₂ : ℕ := (if t.2.1 = q then 1 else 0) + (if t.2.2 = q then 1 else 0)
      have hc₁_lt : c₁ < ℓ := by dsimp [c₁]; split_ifs <;> omega
      have hc₂_lt : c₂ < ℓ := by dsimp [c₂]; split_ifs <;> omega
      have hadd : c₂ + ℓ * m.factorization q = c₁ + ℓ * c₂ := by
        have h1 : ℓ * m.factorization q = c₁ + (ℓ - 1) * c₂ := by
          rw [hfac]; dsimp [c₁, c₂]; ring
        have h2 : (ℓ - 1) * c₂ + c₂ = ℓ * c₂ := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hmod := congrArg (· % ℓ) hadd
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc₂_lt, Nat.mod_eq_of_lt hc₁_lt] at hmod
      dsimp [c₁, c₂] at hmod
      simpa only [eq_comm] using hmod.symm
    have h4 : (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨ (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1) := by
      have h1 := hcount t.1.1
      have h2 := hcount t.1.2
      by_cases h13 : t.1.1 = t.2.1 <;> by_cases h14 : t.1.1 = t.2.2 <;>
        by_cases h23 : t.1.2 = t.2.1 <;> by_cases h24 : t.1.2 = t.2.2 <;>
        by_cases h12 : t.1.1 = t.1.2 <;> simp_all
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases h4 with ⟨h13, h24⟩ | ⟨h14, h23⟩
    · left
      refine ⟨(t.1.1, t.1.2), ht1, ?_⟩
      rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      dsimp [f₁] at h13 h24 ⊢
      rw [h13, h24]
    · right
      refine ⟨(t.1.1, t.1.2), ht1, ?_⟩
      rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      dsimp [f₂] at h14 h23 ⊢
      rw [h14, h23]
  calc S_pow.card
      ≤ ((Q ×ˢ Q).image f₁ ∪ (Q ×ˢ Q).image f₂).card := Finset.card_le_card hsub
    _ ≤ ((Q ×ˢ Q).image f₁).card + ((Q ×ˢ Q).image f₂).card := Finset.card_union_le _ _
    _ ≤ (Q ×ˢ Q).card + (Q ×ˢ Q).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * Q.card ^ (2 : ℕ) := by rw [Finset.card_product]; ring

/-- The canonical Kummer splitting field `K(u^{1/ℓ})` over `K = CyclotomicField ℓ ℚ`. -/
abbrev KummerField (ℓ u : ℕ) : Type :=
  Polynomial.SplittingField
    (Polynomial.X ^ ℓ - Polynomial.C (((u : ℕ) : 𝓞 (CyclotomicField ℓ ℚ)) : CyclotomicField ℓ ℚ))

private instance instNumberFieldKummerField (ℓ u : ℕ) :
    NumberField (KummerField ℓ u) := by
  have : FiniteDimensional (CyclotomicField ℓ ℚ) (KummerField ℓ u) :=
    Polynomial.IsSplittingField.finiteDimensional (KummerField ℓ u)
      (Polynomial.X ^ ℓ - Polynomial.C (((u : ℕ) : 𝓞 (CyclotomicField ℓ ℚ)) : CyclotomicField ℓ ℚ))
  exact NumberField.of_module_finite (CyclotomicField ℓ ℚ) (KummerField ℓ u)

private lemma finrank_cyclotomicField_prime (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    Module.finrank ℚ (CyclotomicField ℓ ℚ) = ℓ - 1 := by
  have : IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) :=
    CyclotomicField.isCyclotomicExtension ℓ ℚ
  rw [IsCyclotomicExtension.finrank (CyclotomicField ℓ ℚ)
    (Polynomial.cyclotomic.irreducible_rat hℓ.out.pos), Nat.totient_prime hℓ.out]

private lemma not_exists_pow_cyclotomicField {ℓ u : ℕ} [hℓ : Fact ℓ.Prime]
    (hu0 : u ≠ 0) (hnot : ¬ ∃ m : ℕ, m ^ ℓ = u) :
    ¬ ∃ β : CyclotomicField ℓ ℚ, β ^ ℓ = ((u : ℕ) : CyclotomicField ℓ ℚ) := by
  rintro ⟨β, hβ⟩
  let K := CyclotomicField ℓ ℚ
  have hfin : Module.finrank ℚ K = ℓ - 1 := finrank_cyclotomicField_prime ℓ
  have huK : ((u : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  let n : ℚ := Algebra.norm ℚ β
  have hnq : n ^ ℓ = (u : ℚ) ^ (ℓ - 1) := by
    calc n ^ ℓ = Algebra.norm ℚ (β ^ ℓ) := (map_pow (Algebra.norm ℚ) β ℓ).symm
      _ = Algebra.norm ℚ (algebraMap ℚ K (u : ℚ)) := by rw [hβ]; simp
      _ = (u : ℚ) ^ Module.finrank ℚ K := Algebra.norm_algebraMap (u : ℚ)
      _ = (u : ℚ) ^ (ℓ - 1) := by rw [hfin]
  set r : ℚ := (u : ℚ) * n⁻¹
  have huQ : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  have hℓ1 : 1 ≤ ℓ := hℓ.out.one_lt.le
  have hrpow : r ^ ℓ = (u : ℚ) := by
    calc r ^ ℓ = (u : ℚ) ^ ℓ * (n ^ ℓ)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (u : ℚ) ^ (ℓ - 1 + 1) * ((u : ℚ) ^ (ℓ - 1))⁻¹ := by
          rw [hnq, Nat.sub_add_cancel hℓ1]
      _ = (u : ℚ) * ((u : ℚ) ^ (ℓ - 1) * ((u : ℚ) ^ (ℓ - 1))⁻¹) := by rw [pow_succ']; ring
      _ = (u : ℚ) := by rw [mul_inv_cancel₀ (pow_ne_zero _ huQ), mul_one]
  have hint : IsIntegral ℤ r := by
    refine ⟨X ^ ℓ - C (u : ℤ), Polynomial.monic_X_pow_sub_C (u : ℤ) hℓ.out.ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    simp [hrpow]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hzQ : (z : ℚ) ^ ℓ = (u : ℚ) := by
    have : (z : ℚ) = r := hz
    rw [this, hrpow]
  have hzZ : z ^ ℓ = (u : ℤ) := by exact_mod_cast hzQ
  have hnat : z.natAbs ^ ℓ = u := by
    have h := congrArg Int.natAbs hzZ
    simpa [Int.natAbs_pow] using h
  exact hnot ⟨z.natAbs, hnat⟩

private lemma absNorm_relDiscr_rat (M : Type*) [Field M] [NumberField M] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 M)) = (NumberField.discr M).natAbs := by
  have heq := NumberField.map_ringOfIntegersEquiv_relDiscr M
  have hcard : Nat.card (𝓞 ℚ ⧸ TauCeti.relDiscr (𝓞 ℚ) (𝓞 M)) =
      Nat.card (ℤ ⧸ TauCeti.relDiscr ℤ (𝓞 M)) :=
    Nat.card_congr (Ideal.quotientEquiv (TauCeti.relDiscr (𝓞 ℚ) (𝓞 M))
      (TauCeti.relDiscr ℤ (𝓞 M)) Rat.ringOfIntegersEquiv heq.symm).toEquiv
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hcard,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  simp

private theorem kummerField_setup {ℓ u : ℕ} [hℓ : Fact ℓ.Prime]
    (hu0 : u ≠ 0) (hnot : ¬ ∃ m : ℕ, m ^ ℓ = u) :
    let K := CyclotomicField ℓ ℚ
    let L := KummerField ℓ u
    IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧
      Module.finrank K L = ℓ ∧ Module.finrank ℚ L = (ℓ - 1) * ℓ ∧
      (∃ α : 𝓞 L, α ^ ℓ = algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) ∧
        IntermediateField.adjoin K {(α : L)} = ⊤) ∧
      (NumberField.discr L).natAbs ≤
        (NumberField.discr K).natAbs ^ ℓ * (ℓ ^ ℓ * u ^ (ℓ - 1)) ^ (ℓ - 1) := by
  intro K L
  have : IsCyclotomicExtension {ℓ} ℚ K := CyclotomicField.isCyclotomicExtension ℓ ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta ℓ ℚ K) ℓ :=
    IsCyclotomicExtension.zeta_spec ℓ ℚ K
  have hℓ1 : 1 ≤ ℓ := hℓ.out.one_lt.le
  have huO : ((u : ℕ) : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  obtain ⟨_, hgal, hcyc, hdvd, ⟨α, hα, hgen⟩, hrel⟩ :=
    NumberField.splittingField_pow_sub_C_properties (K := K) (n := ℓ) hℓ1 hζ huO
  have hrel' : TauCeti.relDiscr (𝓞 K) (𝓞 L) ∣
      Ideal.span {(ℓ : 𝓞 K) ^ ℓ * ((u : ℕ) : 𝓞 K) ^ (ℓ - 1)} := hrel
  have hfinK : Module.finrank K L = ℓ := by
    rcases hℓ.out.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso
      have hrange : LinearMap.range (Algebra.linearMap K L) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <|
          (LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap K L))).trans
            ((Module.finrank_self K).trans h1.symm)
      have hmem : (α : L) ∈ LinearMap.range (Algebra.linearMap K L) := by
        rw [hrange]; trivial
      obtain ⟨β, hβ⟩ := hmem
      have hαL : (α : L) ^ ℓ = algebraMap K L ((u : ℕ) : K) := by
        have hcoe := congrArg (algebraMap (𝓞 L) L) hα
        rwa [map_pow, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
          IsScalarTower.algebraMap_apply (𝓞 K) K L, map_natCast, map_natCast] at hcoe
      change algebraMap K L β = (α : L) at hβ
      rw [← hβ, ← map_pow] at hαL
      have hβ_pow : β ^ ℓ = ((u : ℕ) : K) := (algebraMap K L).injective hαL
      exact not_exists_pow_cyclotomicField hu0 hnot ⟨β, hβ_pow⟩
    · exact hself
  have hfinQ : Module.finrank ℚ L = (ℓ - 1) * ℓ := by
    rw [← Module.finrank_mul_finrank ℚ K L, finrank_cyclotomicField_prime ℓ, hfinK]
  have hdiscr : (NumberField.discr L).natAbs ≤
      (NumberField.discr K).natAbs ^ ℓ * (ℓ ^ ℓ * u ^ (ℓ - 1)) ^ (ℓ - 1) := by
    have htower := TauCeti.NumberField.relDiscr_tower ℚ (L := K) (M := L)
    have hnorm_tower := congrArg Ideal.absNorm htower
    rw [absNorm_relDiscr_rat L, map_mul, map_pow, absNorm_relDiscr_rat K,
      Ideal.absNorm_relNorm, hfinK] at hnorm_tower
    have hN_pos : 0 < ℓ ^ ℓ * u ^ (ℓ - 1) :=
      Nat.mul_pos (Nat.pow_pos hℓ.out.pos) (Nat.pow_pos (Nat.pos_of_ne_zero hu0))
    have hspan_eq : Ideal.span {(ℓ : 𝓞 K) ^ ℓ * ((u : ℕ) : 𝓞 K) ^ (ℓ - 1)} =
        Ideal.span {((ℓ ^ ℓ * u ^ (ℓ - 1) : ℕ) : 𝓞 K)} := by
      push_cast; rfl
    rw [hspan_eq] at hrel'
    have hdvd_norm : Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) ∣
        Ideal.absNorm (Ideal.span {((ℓ ^ ℓ * u ^ (ℓ - 1) : ℕ) : 𝓞 K)}) :=
      map_dvd Ideal.absNorm hrel'
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
      finrank_cyclotomicField_prime ℓ] at hdvd_norm
    have hle_rel : Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) ≤
        (ℓ ^ ℓ * u ^ (ℓ - 1)) ^ (ℓ - 1) :=
      Nat.le_of_dvd (Nat.pow_pos hN_pos) hdvd_norm
    rw [hnorm_tower]
    exact Nat.mul_le_mul_left _ hle_rel
  exact ⟨hgal, hcyc, hfinK, hfinQ, ⟨α, hα, hgen⟩, hdiscr⟩

private lemma primeVonMangoldtCoeff_univ_prime (M : Type*) [Field M] [NumberField M]
    {p : ℕ} (hp : p.Prime) :
    TauCeti.primeVonMangoldtCoeff M Set.univ p =
      (((TauCeti.primesLE M (p : ℝ)).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = p)).card : ℝ) *
        Real.log (p : ℝ) := by
  classical
  rw [TauCeti.primeVonMangoldtCoeff_apply]
  set F := (TauCeti.primesLE M (p : ℝ)).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = p)
  set G := (TauCeti.normFiber M p).filter (fun I : (Ideal (𝓞 M))⁰ ↦ IsPrimePow (I : Ideal (𝓞 M)))
  have hsub : ∑ I ∈ TauCeti.normFiber M p, TauCeti.primeVonMangoldtWeight M Set.univ I =
      ∑ I ∈ G, TauCeti.primeVonMangoldtWeight M Set.univ I := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_).symm
    have hnp : ¬ IsPrimePow (I : Ideal (𝓞 M)) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hI, h⟩)
    exact TauCeti.primeVonMangoldtWeight_eq_zero_of_not_isPrimePow hnp
  rw [hsub]
  have hbij : ∑ I ∈ G, TauCeti.primeVonMangoldtWeight M Set.univ I =
      ∑ _𝔭 ∈ F, Real.log (p : ℝ) := by
    refine (Finset.sum_nbij (fun 𝔭 : HeightOneSpectrum (𝓞 M) ↦
        (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 M))⁰))
      (fun 𝔭 h𝔭 ↦ ?_)
      (fun 𝔭₁ _ 𝔭₂ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h))
      (fun I hI ↦ ?_)
      (fun 𝔭 h𝔭 ↦ ?_)).symm
    · have hnorm : Ideal.absNorm 𝔭.asIdeal = p := (Finset.mem_filter.mp h𝔭).2
      refine Finset.mem_filter.mpr ⟨(TauCeti.mem_normFiber M).mpr hnorm, ?_⟩
      exact (Ideal.prime_of_isPrime 𝔭.ne_bot 𝔭.isPrime).isPrimePow
    · obtain ⟨hnormI, hpp⟩ := Finset.mem_filter.mp hI
      rw [TauCeti.mem_normFiber] at hnormI
      let A : TauCeti.IdealPrimePower M := ⟨I, hpp⟩
      let 𝔭 := TauCeti.primePowerBase A
      have hexp_pos : 0 < TauCeti.primePowerExponent A := TauCeti.primePowerExponent_pos A
      have hpow_norm : Ideal.absNorm 𝔭.asIdeal ^ TauCeti.primePowerExponent A = p := by
        rw [← TauCeti.absNorm_eq_absNorm_primePowerBase_pow A]
        exact hnormI
      have hgt1 : 1 < Ideal.absNorm 𝔭.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
      have hexp1 : TauCeti.primePowerExponent A = 1 := by
        by_contra hne1
        have h2 : 2 ≤ TauCeti.primePowerExponent A := by omega
        have hdvd1 : Ideal.absNorm 𝔭.asIdeal ∣ p := by
          rw [← hpow_norm]
          exact dvd_pow_self _ (by omega)
        rcases hp.eq_one_or_self_of_dvd _ hdvd1 with h1 | hself
        · omega
        · have hlt : Ideal.absNorm 𝔭.asIdeal ^ 1 <
              Ideal.absNorm 𝔭.asIdeal ^ TauCeti.primePowerExponent A :=
            Nat.pow_lt_pow_right hgt1 (by omega)
          rw [pow_one, hpow_norm, hself] at hlt
          exact lt_irrefl p hlt
      have hnorm_p : Ideal.absNorm 𝔭.asIdeal = p := by
        rwa [hexp1, pow_one] at hpow_norm
      have hI_eq : 𝔭.asIdeal = (I : Ideal (𝓞 M)) := by
        have h := TauCeti.primePowerBase_pow_primePowerExponent A
        rwa [hexp1, pow_one] at h
      have hmemF : 𝔭 ∈ F := by
        refine Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr ?_, hnorm_p⟩
        exact_mod_cast hnorm_p.le
      exact ⟨𝔭, hmemF, Subtype.ext hI_eq⟩
    · have hnorm : Ideal.absNorm 𝔭.asIdeal = p := (Finset.mem_filter.mp h𝔭).2
      rw [TauCeti.primeVonMangoldtWeight_of_pow_of_mem (Set.mem_univ 𝔭) one_pos (pow_one _),
        hnorm]
  rw [hbij, Finset.sum_const, nsmul_eq_mul]

private lemma sum_nonPrime_primeVonMangoldtCoeff_le (M : Type*) [Field M] [NumberField M]
    {X : ℝ} (hX : 4 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime),
        TauCeti.primeVonMangoldtCoeff M Set.univ n ≤
      2 * (Module.finrank ℚ M : ℝ) * Real.sqrt X * (Real.log X) ^ (2 : ℕ) := by
  classical
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h4 : (Real.exp 1 : ℝ) ≤ 4 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) h4
      _ ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hrange_eq : ∑ n ∈ Finset.range (⌊X⌋₊ + 1), TauCeti.primeVonMangoldtCoeff M Set.univ n =
      ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, TauCeti.primeVonMangoldtCoeff M Set.univ n +
      ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime),
        TauCeti.primeVonMangoldtCoeff M Set.univ n := by
    have h0 : Finset.range (⌊X⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊X⌋₊) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add,
      Finset.sum_filter_add_sum_filter_not]
  have hpsi_eq := (TauCeti.primePsi_eq_sum_range (K := M) Set.univ X).trans hrange_eq
  -- Identify the prime-index sum with the degree-1 part of `primeTheta M Set.univ X`:
  have hprime_sum :
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, TauCeti.primeVonMangoldtCoeff M Set.univ p =
        ∑ 𝔭 ∈ (TauCeti.primesLE M X).filter (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal).Prime),
          Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
    have hmaps : ∀ 𝔭 ∈ (TauCeti.primesLE M X).filter (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal).Prime),
        Ideal.absNorm 𝔭.asIdeal ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime := by
      intro 𝔭 h𝔭
      obtain ⟨hle, hpr⟩ := Finset.mem_filter.mp h𝔭
      rw [TauCeti.mem_normLE] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor hle⟩, hpr⟩
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun p : ℕ ↦ Real.log (p : ℝ))]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp_Icc, hp_pr⟩ := Finset.mem_filter.mp hp
    have hpX : (p : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans
      (Nat.floor_le hX0.le)
    rw [primeVonMangoldtCoeff_univ_prime M hp_pr]
    have hfib_eq : ((TauCeti.primesLE M X).filter (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal).Prime)).filter
          (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = p) =
        (TauCeti.primesLE M (p : ℝ)).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = p) := by
      ext 𝔭
      simp only [Finset.mem_filter, TauCeti.mem_normLE]
      constructor
      · rintro ⟨⟨_, _⟩, hnorm⟩
        exact ⟨by exact_mod_cast hnorm.le, hnorm⟩
      · rintro ⟨_, hnorm⟩
        exact ⟨⟨by rw [hnorm]; exact hpX, hnorm ▸ hp_pr⟩, hnorm⟩
    rw [hfib_eq, Finset.sum_const, nsmul_eq_mul]
  -- Split `primeTheta M Set.univ X` into prime-norm (`∉ higherDegreePrimes`) and non-prime-norm:
  have htheta_split :
      TauCeti.primeTheta M Set.univ X =
        ∑ 𝔭 ∈ (TauCeti.primesLE M X).filter (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal).Prime),
          Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) +
        ∑ 𝔭 ∈ (TauCeti.primesLE M X).filter (fun 𝔭 ↦ ¬ (Ideal.absNorm 𝔭.asIdeal).Prime),
          Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
    rw [TauCeti.primeTheta_apply]
    simp only [Set.indicator_univ]
    exact (Finset.sum_filter_add_sum_filter_not (TauCeti.primesLE M X)
      (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal).Prime)
      (fun 𝔭 ↦ Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ))).symm
  have hhigh_deg_le :
      ∑ 𝔭 ∈ (TauCeti.primesLE M X).filter (fun 𝔭 ↦ ¬ (Ideal.absNorm 𝔭.asIdeal).Prime),
          Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤
        (Module.finrank ℚ M : ℝ) * Real.sqrt X * (Real.log X) ^ (2 : ℕ) := by
    have h1 : ∑ 𝔭 ∈ (TauCeti.primesLE M X).filter (fun 𝔭 ↦ ¬ (Ideal.absNorm 𝔭.asIdeal).Prime),
          Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤
        (((TauCeti.primesLE M X).filter
          (fun 𝔭 ↦ 𝔭 ∈ TauCeti.higherDegreePrimes M)).card : ℝ) * Real.log X := by
      have hfilt_eq : (TauCeti.primesLE M X).filter (fun 𝔭 ↦ ¬ (Ideal.absNorm 𝔭.asIdeal).Prime) =
          (TauCeti.primesLE M X).filter (fun 𝔭 ↦ 𝔭 ∈ TauCeti.higherDegreePrimes M) := by
        ext 𝔭
        simp only [Finset.mem_filter, TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm]
      rw [hfilt_eq]
      refine (Finset.sum_le_card_nsmul _ _ (Real.log X) fun 𝔭 h𝔭 ↦ ?_).trans_eq
        (by rw [nsmul_eq_mul])
      have hle : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ X := by
        have h := (Finset.mem_filter.mp h𝔭).1
        rwa [TauCeti.mem_normLE] at h
      have hpos : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
        exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)
      exact Real.log_le_log hpos hle
    have hcard_le : (((TauCeti.primesLE M X).filter
          (fun 𝔭 ↦ 𝔭 ∈ TauCeti.higherDegreePrimes M)).card : ℝ) ≤
        (Module.finrank ℚ M : ℝ) * Real.sqrt X := by
      rw [← TauCeti.primeCount_eq_card]
      exact TauCeti.primeCount_higherDegreePrimes_le X
    calc _ ≤ ((Module.finrank ℚ M : ℝ) * Real.sqrt X) * Real.log X :=
          (h1.trans (mul_le_mul_of_nonneg_right hcard_le hlogX_pos.le))
      _ ≤ (Module.finrank ℚ M : ℝ) * Real.sqrt X * (Real.log X) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ hlogX_ge1 (by norm_num)) (by positivity)
  have hpsi_sub_theta :
      TauCeti.primePsi M Set.univ X - TauCeti.primeTheta M Set.univ X ≤
        (Module.finrank ℚ M : ℝ) * Real.sqrt X * (Real.log X) ^ (2 : ℕ) := by
    rw [TauCeti.primePsi_sub_primeTheta]
    have hind : ({A : TauCeti.IdealPrimePower M | TauCeti.primePowerBase A ∈ (Set.univ : Set _)}).indicator
        TauCeti.higherPrimePowerWeight = TauCeti.higherPrimePowerWeight := by
      ext A; simp
    rw [hind, ← TauCeti.higherPrimePowerTheta_apply]
    have hle := TauCeti.higherPrimePowerTheta_le M hX1
    have hlog4 : (1 : ℝ) ≤ 2 * Real.log 2 := by
      have h2e : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by norm_num; linarith [Real.exp_one_lt_d9]
      have h := Real.log_lt_log (Real.exp_pos 1) h2e
      rw [Real.log_exp, Real.log_pow] at h
      norm_num at h
      linarith
    have hdiv_le : (Module.finrank ℚ M : ℝ) / (2 * Real.log 2) ≤ (Module.finrank ℚ M : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hlog4
    refine hle.trans ?_
    have : 0 ≤ Real.sqrt X * Real.log X ^ 2 := by positivity
    nlinarith
  linarith [hpsi_eq, hprime_sum, htheta_split, hhigh_deg_le, hpsi_sub_theta]

private lemma primeVonMangoldtCoeff_kummerField_sub_cycField
    {ℓ u p : ℕ} [hℓ : Fact ℓ.Prime] (hu0 : u ≠ 0) (hnot : ¬ ∃ m : ℕ, m ^ ℓ = u)
    (hp : p.Prime) (hgt : max ℓ u < p) :
    TauCeti.primeVonMangoldtCoeff (KummerField ℓ u) Set.univ p -
        TauCeti.primeVonMangoldtCoeff (CyclotomicField ℓ ℚ) Set.univ p =
      if p % ℓ = 1 then
        ((ℓ - 1 : ℕ) : ℝ) * ((ℓ : ℝ) * powResInd ℓ p u - 1) * Real.log (p : ℝ)
      else 0 := by
  classical
  let K := CyclotomicField ℓ ℚ
  let L := KummerField ℓ u
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have : IsCyclotomicExtension {ℓ} ℚ K := CyclotomicField.isCyclotomicExtension ℓ ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {ℓ} ℚ K
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta ℓ ℚ K) ℓ :=
    IsCyclotomicExtension.zeta_spec ℓ ℚ K
  obtain ⟨hgalKL, _, hfinKL, _, ⟨α, hα, hgen⟩, _⟩ := kummerField_setup hu0 hnot
  have : IsGalois K L := hgalKL
  have hℓp : ℓ < p := (le_max_left ℓ u).trans_lt hgt
  have hup : u < p := (le_max_right ℓ u).trans_lt hgt
  have hnpℓ : ¬ (p ∣ ℓ) := fun hd ↦ absurd (Nat.le_of_dvd hℓ.out.pos hd) (by omega)
  have hnpu : ¬ (p ∣ u) := fun hd ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hd) (by omega)
  rw [primeVonMangoldtCoeff_univ_prime L hp, primeVonMangoldtCoeff_univ_prime K hp]
  set F_K := (TauCeti.primesLE K (p : ℝ)).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = p)
  set F_L := (TauCeti.primesLE L (p : ℝ)).filter (fun 𝔓 ↦ Ideal.absNorm 𝔓.asIdeal = p)
  have hFK_props : ∀ 𝔭 ∈ F_K,
      TauCeti.rationalPrimeBelow 𝔭 = p ∧ Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 ∧ p % ℓ = 1 := by
    intro 𝔭 h𝔭
    have hnorm : Ideal.absNorm 𝔭.asIdeal = p := (Finset.mem_filter.mp h𝔭).2
    have hpow := (TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭).symm.trans hnorm
    have hq_pr := TauCeti.prime_rationalPrimeBelow 𝔭
    have hf_pos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
    have hdvd_p : TauCeti.rationalPrimeBelow 𝔭 ∣ p := by
      rw [← hpow]; exact dvd_pow_self _ hf_pos.ne'
    have hq_eq : TauCeti.rationalPrimeBelow 𝔭 = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hq_pr.ne_one
    rw [hq_eq] at hpow
    have hf_eq : Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 :=
      Nat.pow_right_injective hp.one_lt (hpow.trans (pow_one p).symm)
    have hdeg1 : 𝔭 ∈ PaperLib.NumberField.Set.degreeOnePrimes K :=
      PaperLib.NumberField.Set.mem_degreeOnePrimes_iff.mpr hf_eq
    have hℓ_notMem : (ℓ : 𝓞 K) ∉ 𝔭.asIdeal := by
      intro hmem
      have hmemZ : (ℓ : ℤ) ∈ Ideal.under ℤ 𝔭.asIdeal := by
        rw [Ideal.mem_comap]; simpa using hmem
      rw [TauCeti.under_eq_span_rationalPrimeBelow, hq_eq, Ideal.mem_span_singleton] at hmemZ
      exact hnpℓ (Int.ofNat_dvd.mp hmemZ)
    have hmodEq := PaperLib.NumberField.Set.rationalPrimeBelow_modEq_one_of_isPrimitiveRoot
      hζ hdeg1 hℓ_notMem
    rw [hq_eq, Nat.ModEq, Nat.mod_eq_of_lt hℓ.out.two_le] at hmodEq
    exact ⟨hq_eq, hf_eq, hmodEq⟩
  have hFL_under : ∀ 𝔓 ∈ F_L, 𝔓.under (𝓞 K) ∈ F_K ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    intro 𝔓 h𝔓
    have hnormL : Ideal.absNorm 𝔓.asIdeal = p := (Finset.mem_filter.mp h𝔓).2
    let 𝔭 := 𝔓.under (𝓞 K)
    have hpow : Ideal.absNorm 𝔭.asIdeal ^ 𝔓.asIdeal.inertiaDeg (𝓞 K) = p :=
      (Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal 𝔓.asIdeal).trans hnormL
    have hgt1 : 1 < Ideal.absNorm 𝔭.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
    have hf_pos : 0 < 𝔓.asIdeal.inertiaDeg (𝓞 K) :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hpow; exact hp.ne_one hpow.symm
    have hdvd_p : Ideal.absNorm 𝔭.asIdeal ∣ p := by
      rw [← hpow]; exact dvd_pow_self _ hf_pos.ne'
    have hnormK : Ideal.absNorm 𝔭.asIdeal = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left (by omega)
    rw [hnormK] at hpow
    have hf1 : 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 :=
      Nat.pow_right_injective hp.one_lt (hpow.trans (pow_one p).symm)
    refine ⟨Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr (by exact_mod_cast hnormK.le),
      hnormK⟩, hf1⟩
  by_cases hmod : p % ℓ = 1
  · rw [ite_eq_left hmod]
    let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpZ_ne : pZ ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
    have he1 : pZ.ramificationIdxIn (𝓞 K) = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hnpℓ
    have hf1_in : pZ.inertiaDegIn (𝓞 K) = 1 := by
      rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hnpℓ]
      have hp1_zmod : (p : ZMod ℓ) = 1 := by
        have h1 : p ≡ 1 [MOD ℓ] := by
          rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hℓ.out.two_le]
        simpa using (ZMod.natCast_eq_natCast_iff p 1 ℓ).mpr h1
      rw [hp1_zmod, orderOf_one]
    have hsplitK : (Ideal.primesOver pZ (𝓞 K)).ncard = Module.finrank ℚ K :=
      (NumberField.ncard_primesOver_eq_finrank_iff K p).mpr ⟨he1, hf1_in⟩
    have hFK_card : F_K.card = ℓ - 1 := by
      rw [← finrank_cyclotomicField_prime ℓ, ← hsplitK, ← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun 𝔭 _ ↦ 𝔭.asIdeal)
        (fun 𝔭 h𝔭 ↦ ?_)
        (fun 𝔭₁ _ 𝔭₂ _ h ↦ HeightOneSpectrum.ext h)
        (fun P hP ↦ ?_)
      · have hq_eq := (hFK_props 𝔭 h𝔭).1
        have hlo : 𝔭.asIdeal.LiesOver pZ :=
          ⟨by rw [TauCeti.under_eq_span_rationalPrimeBelow, hq_eq]⟩
        exact ⟨𝔭.isPrime, hlo⟩
      · obtain ⟨hP_pr, hP_lo⟩ := hP
        let 𝔭 : HeightOneSpectrum (𝓞 K) :=
          ⟨P, hP_pr, Ideal.ne_bot_of_liesOver_of_ne_bot hpZ_ne P⟩
        have hnormP : Ideal.absNorm P = p :=
          Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank P hsplitK
        have hmem : 𝔭 ∈ (F_K : Set (HeightOneSpectrum (𝓞 K))) := by
          rw [Finset.mem_coe, Finset.mem_filter, TauCeti.mem_normLE]
          exact ⟨by exact_mod_cast hnormP.le, hnormP⟩
        exact ⟨𝔭, hmem, rfl⟩
    -- Fiberwise count of `F_L` over `F_K`:
    have hFL_card_fib :
        F_L.card = ∑ 𝔭 ∈ F_K, (F_L.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := fun 𝔓 : HeightOneSpectrum (𝓞 L) ↦ 𝔓.under (𝓞 K))
        (s := F_L) (t := F_K) (fun 𝔓 h𝔓 ↦ (hFL_under 𝔓 h𝔓).1))
    -- Evaluate each fiber `F_L.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭)` for `𝔭 ∈ F_K`:
    have hfib_eval : ∀ 𝔭 ∈ F_K,
        ((F_L.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭)).card : ℝ) =
          (ℓ : ℝ) * powResInd ℓ p u := by
      intro 𝔭 h𝔭
      have hq_eq : TauCeti.rationalPrimeBelow 𝔭 = p := (hFK_props 𝔭 h𝔭).1
      have hnormK : Ideal.absNorm 𝔭.asIdeal = p := (Finset.mem_filter.mp h𝔭).2
      have : 𝔭.asIdeal.LiesOver pZ :=
        ⟨by rw [TauCeti.under_eq_span_rationalPrimeBelow 𝔭, hq_eq]⟩
      have hℓu_notMem : (ℓ : 𝓞 K) * ((u : ℕ) : 𝓞 K) ∉ 𝔭.asIdeal := by
        intro hmem
        have hmemZ : ((ℓ * u : ℕ) : ℤ) ∈ Ideal.under ℤ 𝔭.asIdeal := by
          rw [Ideal.mem_comap]
          simpa using hmem
        rw [TauCeti.under_eq_span_rationalPrimeBelow, hq_eq, Ideal.mem_span_singleton] at hmemZ
        rcases hp.prime.dvd_mul.mp (Int.ofNat_dvd.mp hmemZ) with hdℓ | hdu
        · exact hnpℓ hdℓ
        · exact hnpu hdu
      have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q := by
        intro Q hQ hloQ
        exact (NumberField.isUnramifiedIn_and_ramificationIdx_eq_one_of_notMem_natCast_mul
          hℓ.out.one_lt.le hα hgen hℓu_notMem).1 Q hQ hloQ
      -- Equivalence `𝔭 ∈ frobeniusPrimeSet K L 1 ↔ ∃ x : ZMod p, x ^ ℓ = u`:
      have hfrob_iff : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L 1 ↔
          ∃ x : ZMod p, x ^ ℓ = (u : ZMod p) := by
        obtain ⟨⟨Q₀, hQ₀_pr, hQ₀_lo⟩⟩ := 𝔭.asIdeal.nonempty_primesOver (S := 𝓞 L)
        have hQ₀_ne : Q₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q₀
        obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q₀ hQ₀_ne
        have hartin := NumberField.artinSymbol_eq_mk_of_isArithFrobAt
          𝔭.asIdeal hur Q₀ σ hσ
        have hmem_frob : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L 1 ↔ σ = 1 := by
          rw [NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq hur 1, hartin,
            show (1 : ConjClasses (L ≃ₐ[K] L)) = ConjClasses.mk 1 from rfl,
            ConjClasses.mk_eq_mk_iff_isConj]
          simp
        have hσ1_iff : σ = 1 ↔ σ • α = α := by
          constructor
          · rintro rfl; exact one_smul _ α
          · intro hfix
            have hfixL : σ (α : L) = (α : L) := by
              have h1 := congrArg (algebraMap (𝓞 L) L) hfix
              simpa using h1
            have hintα : IsIntegral K (α : L) :=
              (NumberField.RingOfIntegers.isIntegral_coe α).tower_top
            have htop : Algebra.adjoin K {(α : L)} = ⊤ := by
              rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hintα.isAlgebraic,
                hgen, IntermediateField.top_toSubalgebra]
            exact AlgEquiv.coe_toAlgHom_injective
              (AlgHom.ext_of_adjoin_eq_top htop (Set.eqOn_singleton.mpr (by simpa using hfixL)))
        have hζL : IsPrimitiveRoot (algebraMap (𝓞 K) (𝓞 L) hζ.toInteger) ℓ := by
          have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
            intro x y hxy
            apply NumberField.RingOfIntegers.ext
            apply (algebraMap K L).injective
            have h1 := congrArg (algebraMap (𝓞 L) L) hxy
            rwa [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
              ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
              IsScalarTower.algebraMap_apply (𝓞 K) K L,
              IsScalarTower.algebraMap_apply (𝓞 K) K L] at h1
          exact hζ.toInteger_isPrimitiveRoot.map_of_injective hinj
        have hℓ_notQ₀ : (ℓ : 𝓞 L) ∉ Q₀ := by
          intro hmem
          have hmemK : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal := by
            rw [hQ₀_lo.over, Ideal.mem_comap]; simpa using hmem
          exact hℓu_notMem (Ideal.mul_mem_right _ _ hmemK)
        have hu_notQ₀ : algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) ∉ Q₀ := by
          intro hmem
          have hmemK : ((u : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal := by
            rw [hQ₀_lo.over]; exact hmem
          exact hℓu_notMem (Ideal.mul_mem_left _ _ hmemK)
        have hsmul_iff := hσ.smul_eq_self_iff hζL hℓ_notQ₀ hα hu_notQ₀
        have hunder_eq : Q₀.under (𝓞 K) = 𝔭.asIdeal := hQ₀_lo.over.symm
        have hbij_quot : Function.Bijective (algebraMap (ℤ ⧸ pZ) (𝓞 K ⧸ 𝔭.asIdeal)) :=
          Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank 𝔭.asIdeal hsplitK
        let eQuot : ZMod p ≃+* (𝓞 K ⧸ 𝔭.asIdeal) :=
          (Int.quotientSpanNatEquivZMod p).symm.trans
            (RingEquiv.ofBijective (algebraMap (ℤ ⧸ pZ) (𝓞 K ⧸ 𝔭.asIdeal)) hbij_quot)
        have hquot_iff :
            (∃ b : 𝓞 K ⧸ Q₀.under (𝓞 K), b ^ ℓ = Ideal.Quotient.mk _ (u : 𝓞 K)) ↔
              (∃ x : ZMod p, x ^ ℓ = (u : ZMod p)) := by
          rw [hunder_eq]
          constructor
          · rintro ⟨b, hb⟩
            refine ⟨eQuot.symm b, ?_⟩
            apply eQuot.injective
            rw [map_pow, eQuot.apply_symm_apply, hb, map_natCast, map_natCast]
          · rintro ⟨x, hx⟩
            refine ⟨eQuot x, ?_⟩
            rw [← map_pow, hx, map_natCast, map_natCast]
        exact hmem_frob.trans (hσ1_iff.trans (hsmul_iff.trans hquot_iff))
      by_cases hres : ∃ x : ZMod p, x ^ ℓ = (u : ZMod p)
      · have hind : powResInd ℓ p u = 1 := by simp [powResInd, hres]
        rw [hind, mul_one]
        have hfrob : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L 1 := hfrob_iff.mpr hres
        have hncardL : (𝔭.asIdeal.primesOver (𝓞 L)).ncard = ℓ :=
          (NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp
            hfrob).trans hfinKL
        have hcard_eq : (F_L.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭)).card = ℓ := by
          refine (Set.ncard_coe_finset _).symm.trans ((Set.ncard_congr (fun 𝔓 _ ↦ 𝔓.asIdeal)
            (fun 𝔓 h𝔓 ↦ ?_)
            (fun 𝔓₁ _ 𝔓₂ _ h ↦ HeightOneSpectrum.ext h)
            (fun Q hQ ↦ ?_)).trans hncardL)
          · rw [Finset.mem_coe, Finset.mem_filter] at h𝔓
            have hloQ : 𝔓.asIdeal.LiesOver 𝔭.asIdeal :=
              (HeightOneSpectrum.under_eq_iff_liesOver.mp h𝔓.2)
            exact ⟨𝔓.isPrime, hloQ⟩
          · obtain ⟨hQ_pr, hQ_lo⟩ := hQ
            let 𝔓 : HeightOneSpectrum (𝓞 L) :=
              ⟨Q, hQ_pr, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q⟩
            have hfQ : Q.inertiaDeg (𝓞 K) = 1 :=
              NumberField.Chebotarev.inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one hfrob Q
            have hnormQ : Ideal.absNorm Q = p := by
              rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal Q, hfQ, pow_one, hnormK]
            have hmemL : 𝔓 ∈ (F_L.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭) : Set _) := by
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, TauCeti.mem_normLE]
              exact ⟨⟨by exact_mod_cast hnormQ.le, hnormQ⟩,
                HeightOneSpectrum.under_eq_iff_liesOver.mpr hQ_lo⟩
            exact ⟨𝔓, hmemL, rfl⟩
        exact_mod_cast hcard_eq
      · have hind : powResInd ℓ p u = 0 := by simp [powResInd, hres]
        rw [hind, mul_zero]
        have hnot_frob : 𝔭 ∉ NumberField.Chebotarev.frobeniusPrimeSet K L 1 :=
          fun hf ↦ hres (hfrob_iff.mp hf)
        have hempty : F_L.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro 𝔓 h𝔓
          obtain ⟨h𝔓L, hunder⟩ := Finset.mem_filter.mp h𝔓
          have hf1 : 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 := (hFL_under 𝔓 h𝔓L).2
          have : 𝔓.asIdeal.LiesOver 𝔭.asIdeal :=
            HeightOneSpectrum.under_eq_iff_liesOver.mp hunder
          exact hnot_frob ((NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one
            hur 𝔓.asIdeal).mpr hf1)
        simp [hempty]
    have hFL_real : (F_L.card : ℝ) = ((ℓ - 1 : ℕ) : ℝ) * ((ℓ : ℝ) * powResInd ℓ p u) := by
      rw [hFL_card_fib, Nat.cast_sum, Finset.sum_congr rfl hfib_eval, Finset.sum_const,
        hFK_card, nsmul_eq_mul]
    rw [hFL_real, hFK_card]
    ring
  · rw [ite_eq_right hmod]
    have hFK_empty : F_K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro 𝔭 h𝔭
      exact hmod (hFK_props 𝔭 h𝔭).2.2
    have hFL_empty : F_L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro 𝔓 h𝔓
      have hmem := (hFL_under 𝔓 h𝔓).1
      rw [hFK_empty] at hmem
      exact Finset.notMem_empty _ hmem
    simp [hFK_empty, hFL_empty]

end OddPrimeAlgebra

/-! ### 4. Uniform Dedekind Zeta Strip Growth, Real-Zero Absence, and Zero-Free Region -/

section OddPrimeAnalytic

open Complex Metric Set Bornology TauCeti NumberField NumberField.Hecke
  NumberField.InfinitePlace NumberField.BrauerSiegel
open scoped ComplexConjugate

private lemma norm_inv_Gammaℝ_strip_le {v : ℂ} (hlo : -1 ≤ v.re) (hhi : v.re ≤ 3) :
    ‖(Gammaℝ v)⁻¹‖ ≤ Real.exp (4 * ‖v‖ + 15) := by
  have hfun : (Gammaℝ v)⁻¹ = (Real.pi : ℂ) ^ (v / 2) * (Complex.Gamma (v / 2))⁻¹ := by
    rw [Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]
  rw [hfun, norm_mul]
  set u : ℂ := v / 2
  set z : ℂ := u + 2
  have hz_lo : (3 / 2 : ℝ) ≤ z.re := by simp [z, u]; linarith
  have hz_hi : z.re ≤ 7 / 2 := by simp [z, u]; linarith
  have hz_norm : (1 : ℝ) ≤ ‖z‖ := (by linarith : (1 : ℝ) ≤ z.re).trans (Complex.re_le_norm z)
  have hGz_pos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg (norm_pos_iff.mp (by linarith))
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖z‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])) (by norm_num)
  have hterm1 : 0 ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_nonneg (by linarith) (Real.log_nonneg hz_norm)
  have him_arg : z.im * z.arg ≤ 2 * ‖z‖ := by
    calc z.im * z.arg ≤ |z.im * z.arg| := le_abs_self _
      _ = |z.im| * |z.arg| := abs_mul _ _
      _ ≤ ‖z‖ * (Real.pi / 2) := mul_le_mul (Complex.abs_im_le_norm z)
          (by linarith [harg]) (abs_nonneg _) (norm_nonneg z)
      _ ≤ 2 * ‖z‖ := by nlinarith [Real.pi_lt_four, norm_nonneg z]
  have hGz_inv : ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (2 * ‖z‖ + 6) := by
    rw [norm_inv, ← Real.exp_log hGz_pos, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    linarith [(abs_le.mp hst).1]
  have hrec : (Complex.Gamma u)⁻¹ = u * (u + 1) * (Complex.Gamma z)⁻¹ := by
    have h1 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one u
    have h2 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (u + 1)
    rw [h1, h2, show u + 1 + 1 = z by dsimp [z]; ring, ← mul_assoc]
  have hu_norm : ‖u‖ ≤ ‖v‖ := by
    dsimp [u]; rw [norm_div, Complex.norm_two]; linarith [norm_nonneg v]
  have hz_le : ‖z‖ ≤ ‖v‖ + 2 := by
    calc ‖z‖ = ‖u + 2‖ := rfl
      _ ≤ ‖u‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 2 := by norm_num; linarith
  have huu1 : ‖u * (u + 1)‖ ≤ Real.exp (2 * ‖v‖) := by
    rw [norm_mul]
    have hu1 : ‖u + 1‖ ≤ ‖v‖ + 1 :=
      (norm_add_le u 1).trans (by simpa using add_le_add_right hu_norm 1)
    have h1 : ‖u‖ ≤ Real.exp ‖v‖ :=
      hu_norm.trans ((by linarith : ‖v‖ ≤ ‖v‖ + 1).trans (Real.add_one_le_exp ‖v‖))
    have h2 : ‖u + 1‖ ≤ Real.exp ‖v‖ := hu1.trans (Real.add_one_le_exp ‖v‖)
    calc ‖u‖ * ‖u + 1‖ ≤ Real.exp ‖v‖ * Real.exp ‖v‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * ‖v‖) := by rw [← Real.exp_add]; ring_nf
  have hpi_pow : ‖(Real.pi : ℂ) ^ (v / 2)‖ ≤ Real.exp 5 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hpi_e2 : Real.pi ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.pi_lt_four]
    have hre_le : (v / 2).re ≤ 3 / 2 := by simp; linarith
    calc Real.pi ^ (v / 2).re
        ≤ Real.pi ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hre_le
      _ ≤ (Real.exp 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow Real.pi_pos.le hpi_e2 (by norm_num)
      _ = Real.exp 3 := by rw [← Real.exp_mul]; norm_num
      _ ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
  change ‖(Real.pi : ℂ) ^ (v / 2)‖ * ‖(Complex.Gamma u)⁻¹‖ ≤ _
  rw [hrec, norm_mul]
  calc ‖(Real.pi : ℂ) ^ (v / 2)‖ * (‖u * (u + 1)‖ * ‖(Complex.Gamma z)⁻¹‖)
      ≤ Real.exp 5 * (Real.exp (2 * ‖v‖) * Real.exp (2 * (‖v‖ + 2) + 6)) := by
        have hGz' : ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (2 * (‖v‖ + 2) + 6) :=
          hGz_inv.trans (Real.exp_le_exp.mpr (by linarith))
        gcongr
    _ = Real.exp (4 * ‖v‖ + 15) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma norm_add_seven_bounds {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) :
    (|s.im| + 6) / 2 ≤ ‖s + 7‖ ∧ ‖s + 7‖ ≤ 2 * (|s.im| + 6) := by
  have hre_lo : 6 ≤ (s + 7).re := by simp only [Complex.add_re, Complex.re_ofNat]; linarith
  have hre_hi : (s + 7).re ≤ 9 := by simp only [Complex.add_re, Complex.re_ofNat]; linarith
  have him : (s + 7).im = s.im := by simp
  constructor
  · have hsq : ((|s.im| + 6) / 2) ^ 2 ≤ ‖s + 7‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
      have hre_sq : 36 ≤ (s + 7).re * (s + 7).re := by nlinarith
      have him_sq : |s.im| * |s.im| = s.im * s.im := abs_mul_abs_self s.im
      nlinarith [abs_nonneg s.im]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) hsq
  · calc ‖s + 7‖ ≤ |(s + 7).re| + |(s + 7).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = (s + 7).re + |s.im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ 2 * (|s.im| + 6) := by linarith [abs_nonneg s.im]

private lemma completedDedekindZeta_four_le_bound (M : Type*) [Field M] [NumberField M] :
    (completedDedekindZeta M (4 : ℂ)).re ≤
      ((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ Module.finrank ℚ M := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hs : 1 < (4 : ℂ).re := by norm_num
  have hζ := dedekindZeta_real_ge_one (K := M) h4
  have hζeq : dedekindZeta M (4 : ℂ) = (((dedekindZeta M ((4 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    have h4c : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
    rw [h4c] at hζ ⊢
    exact Complex.ext rfl (by simp [hζ.1])
  have hDpow : (((NumberField.discr M).natAbs : ℝ) : ℂ) ^ ((4 : ℂ) / 2) =
      ((((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) := by
    have : (4 : ℂ) / 2 = ((2 : ℕ) : ℂ) := by norm_num
    rw [this, Complex.cpow_natCast]; push_cast; rfl
  have hGR : Gammaℝ (4 : ℂ) = ((Real.pi ^ (-(2 : ℝ)) * Real.Gamma 2 : ℝ) : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Gammaℝ_def, Complex.ofReal_mul,
      Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
    congr 2 <;> push_cast <;> norm_num
  have hGC : Gammaℂ (4 : ℂ) = ((2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 : ℝ) : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Gammaℂ_def, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← Complex.Gamma_ofReal]
    push_cast; rfl
  have hΛ := congrArg Complex.re (completedDedekindZeta_eq_of_one_lt_re (K := M) hs)
  rw [hDpow, hGR, hGC, hζeq] at hΛ
  have hcast_re :
      (((((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) *
        ((Real.pi ^ (-(2 : ℝ)) * Real.Gamma 2 : ℝ) : ℂ) ^ nrRealPlaces M *
        ((2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 : ℝ) : ℂ) ^ nrComplexPlaces M *
        (((dedekindZeta M ((4 : ℝ) : ℂ)).re : ℝ) : ℂ)).re =
      ((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) *
        (Real.pi ^ (-(2 : ℝ)) * Real.Gamma 2) ^ nrRealPlaces M *
        (2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4) ^ nrComplexPlaces M *
        (dedekindZeta M ((4 : ℝ) : ℂ)).re := by
    norm_cast
  rw [hcast_re] at hΛ
  rw [hΛ]
  have hGR1 : Real.pi ^ (-(2 : ℝ)) * Real.Gamma 2 ≤ 1 := by
    rw [show Real.Gamma (2 : ℝ) = 1 by norm_num, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hGC1 : 2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 ≤ 1 := by
    have hG4 : Real.Gamma (4 : ℝ) = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [hG4, Real.rpow_neg (by positivity)]
    have hpow4 : (2 * Real.pi) ^ (4 : ℝ) = (2 * Real.pi) ^ (4 : ℕ) := by norm_cast
    rw [hpow4]
    have h6 : (6 : ℝ) ^ (4 : ℕ) ≤ (2 * Real.pi) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 4
    have h12 : (12 : ℝ) ≤ (2 * Real.pi) ^ (4 : ℕ) := by norm_num at h6; linarith
    rw [show 2 * ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * 6 = 12 / (2 * Real.pi) ^ (4 : ℕ) by ring]
    exact (div_le_one (by positivity)).mpr h12
  have hGR0 : 0 ≤ Real.pi ^ (-(2 : ℝ)) * Real.Gamma 2 :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by norm_num)).le
  have hGC0 : 0 ≤ 2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
      (Real.Gamma_pos_of_pos (by norm_num)).le
  have hζ4 : (dedekindZeta M ((4 : ℝ) : ℂ)).re ≤ (2 : ℝ) ^ Module.finrank ℚ M := by
    calc (dedekindZeta M ((4 : ℝ) : ℂ)).re
        ≤ (riemannZeta ((4 : ℝ) : ℂ)).re ^ Module.finrank ℚ M :=
          dedekindZeta_real_le_riemannZeta_pow h4
      _ ≤ (4 / 3 : ℝ) ^ Module.finrank ℚ M := by
          have h := riemannZeta_real_le (α := 3) (by norm_num)
          norm_num at h
          exact pow_le_pow_left₀ (riemannZeta_real_pos h4).2.le (by simpa using h) _
      _ ≤ (2 : ℝ) ^ Module.finrank ℚ M := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hζ0 : 0 ≤ (dedekindZeta M ((4 : ℝ) : ℂ)).re := le_trans zero_le_one hζ.2
  calc ((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) *
          (Real.pi ^ (-(2 : ℝ)) * Real.Gamma 2) ^ nrRealPlaces M *
          (2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4) ^ nrComplexPlaces M *
          (dedekindZeta M ((4 : ℝ) : ℂ)).re
      ≤ ((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) * 1 ^ nrRealPlaces M *
          1 ^ nrComplexPlaces M * (2 : ℝ) ^ Module.finrank ℚ M := by
        have h1' := pow_le_pow_left₀ hGR0 hGR1 (nrRealPlaces M)
        have h2' := pow_le_pow_left₀ hGC0 hGC1 (nrComplexPlaces M)
        gcongr
    _ = ((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ Module.finrank ℚ M := by simp

private lemma norm_dedekindZeta_re_two_le (M : Type*) [Field M] [NumberField M]
    {z : ℂ} (hz : z.re = 2) :
    ‖dedekindZeta M z‖ ≤ (2 : ℝ) ^ Module.finrank ℚ M := by
  have hz_gt1 : 1 < z.re := by linarith
  have h1 : ‖dedekindZeta M z‖ ≤ (dedekindZeta M ((2 : ℝ) : ℂ)).re := by
    rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
    have hs_sum : LSeriesSummable (fun n ↦ (dedekindZetaCoeff M n : ℂ)) z :=
      (LSeriesSummable_dedekindZetaCoeff_iff M).mpr hz_gt1
    have hsum2_c : LSeriesSummable (fun n ↦ (dedekindZetaCoeff M n : ℂ)) (2 : ℂ) :=
      (LSeriesSummable_dedekindZetaCoeff_iff M).mpr (by norm_num)
    have hterm2 (n : ℕ) :
        LSeries.term (fun k ↦ (dedekindZetaCoeff M k : ℂ)) (2 : ℂ) n =
          (((if n = 0 then (0 : ℝ)
            else (dedekindZetaCoeff M n : ℝ) / (n : ℝ) ^ (2 : ℝ) : ℝ) : ℝ) : ℂ) := by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, Complex.ofReal_div,
          Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hsum2_r : Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else (dedekindZetaCoeff M n : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
      (Complex.reCLM.summable hsum2_c).congr fun n ↦ by simp [hterm2 n]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
      dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries, tsum_congr hterm2,
      ← Complex.ofReal_tsum, Complex.ofReal_re]
    refine (norm_tsum_le_tsum_norm hs_sum.norm).trans
      (Summable.tsum_le_tsum (fun n ↦ ?_) hs_sum.norm hsum2_r)
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, norm_div, Complex.norm_natCast,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hz]
  calc ‖dedekindZeta M z‖ ≤ (dedekindZeta M ((2 : ℝ) : ℂ)).re := h1
    _ ≤ (riemannZeta ((2 : ℝ) : ℂ)).re ^ Module.finrank ℚ M :=
        dedekindZeta_real_le_riemannZeta_pow (by norm_num)
    _ ≤ (2 : ℝ) ^ Module.finrank ℚ M := by
        have h := riemannZeta_real_le (α := 1) (by norm_num)
        norm_num at h
        exact pow_le_pow_left₀ (riemannZeta_real_pos (by norm_num)).2.le (by simpa using h) _

private lemma norm_two_mul_dedekindXi_strip_le (M : Type*) [Field M] [NumberField M]
    {w : ℂ} (hw_lo : -1 ≤ w.re) (hw_hi : w.re ≤ 2) :
    ‖2 * NumberField.dedekindXi M w‖ ≤
      (2 * ‖w * (w - 1)‖ + 12) *
        (((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ Module.finrank ℚ M) := by
  have hΛ4_le := completedDedekindZeta_four_le_bound M
  have hΛ4_eq : (completedDedekindZeta M (4 : ℂ)).re =
      (completedDedekindZeta₀ M (4 : ℂ)).re + 2 * zetaKernelConst M / 12 := by
    have h := congrArg Complex.re (completedDedekindZeta_eq_add_poles (K := M) (4 : ℂ))
    have hd1 : ((2 * (zetaKernelConst M : ℂ)) / (4 : ℂ)).re = 2 * zetaKernelConst M / 4 := by
      rw [show (2 * (zetaKernelConst M : ℂ)) / (4 : ℂ) =
        (((2 * zetaKernelConst M / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hd2 : ((2 * (zetaKernelConst M : ℂ)) / ((4 : ℂ) - 1)).re = 2 * zetaKernelConst M / 3 := by
      rw [show (4 : ℂ) - 1 = ((3 : ℝ) : ℂ) by norm_num,
        show (2 * (zetaKernelConst M : ℂ)) / ((3 : ℝ) : ℂ) =
          (((2 * zetaKernelConst M / 3 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hd1, hd2] at h
    linarith
  have hΛ0_4_nonneg : 0 ≤ (completedDedekindZeta₀ M (4 : ℂ)).re := by
    have h := (completedDedekindZeta₀_real_nonneg (K := M) 4).2
    norm_num at h; exact h
  have hc_pos : 0 < zetaKernelConst M := zetaKernelConst_pos (K := M)
  have h2xi : 2 * NumberField.dedekindXi M w =
      w * (w - 1) * completedDedekindZeta₀ M w + 2 * (zetaKernelConst M : ℂ) := by
    rw [NumberField.dedekindXi_def]; ring
  rw [h2xi]
  have hΛ0_w : ‖completedDedekindZeta₀ M w‖ ≤ 2 * (completedDedekindZeta₀ M 4).re :=
    norm_completedDedekindZeta₀_le (by linarith) (by linarith)
  have h2F : ‖(2 * (zetaKernelConst M : ℂ))‖ ≤ 12 * (completedDedekindZeta M 4).re := by
    rw [show (2 * (zetaKernelConst M : ℂ)) = (((2 * zetaKernelConst M : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  calc ‖w * (w - 1) * completedDedekindZeta₀ M w + 2 * (zetaKernelConst M : ℂ)‖
      ≤ ‖w * (w - 1)‖ * ‖completedDedekindZeta₀ M w‖ + ‖2 * (zetaKernelConst M : ℂ)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖w * (w - 1)‖ * (2 * (completedDedekindZeta M 4).re) +
          12 * (completedDedekindZeta M 4).re := by
        have hle : 2 * (completedDedekindZeta₀ M 4).re ≤ 2 * (completedDedekindZeta M 4).re := by
          linarith
        have hm := mul_le_mul_of_nonneg_left (hΛ0_w.trans hle) (norm_nonneg (w * (w - 1)))
        linarith
    _ = (2 * ‖w * (w - 1)‖ + 12) * (completedDedekindZeta M 4).re := by ring
    _ ≤ (2 * ‖w * (w - 1)‖ + 12) *
          (((NumberField.discr M).natAbs : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ Module.finrank ℚ M) :=
        mul_le_mul_of_nonneg_left hΛ4_le (by positivity)

private noncomputable def zetaStripG (M : Type*) [Field M] [NumberField M] (z : ℂ) : ℂ :=
  2 * (((NumberField.discr M).natAbs : ℝ) : ℂ) ^ (-z / 2) *
    (Gammaℝ z)⁻¹ ^ nrRealPlaces M *
    (Gammaℂ z)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M z

private lemma differentiable_zetaStripG (M : Type*) [Field M] [NumberField M] :
    Differentiable ℂ (zetaStripG M) := by
  have hD_pos : (0 : ℝ) < ((NumberField.discr M).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hD0 : (((NumberField.discr M).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi0
  have hGR_diff : Differentiable ℂ (fun z : ℂ ↦ (Gammaℝ z)⁻¹) := by
    have hfun : (fun z : ℂ ↦ (Gammaℝ z)⁻¹) =
        fun z : ℂ ↦ (Real.pi : ℂ) ^ (z / 2) * (Complex.Gamma (z / 2))⁻¹ := by
      funext z; rw [Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]
    rw [hfun]
    have hd1 : Differentiable ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (z / 2)) :=
      fun _ ↦ (differentiableAt_id.div_const 2).const_cpow (Or.inl hpi0)
    exact hd1.mul (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2))
  have hGC_diff : Differentiable ℂ (fun z : ℂ ↦ (Gammaℂ z)⁻¹) := by
    have hfun : (fun z : ℂ ↦ (Gammaℂ z)⁻¹) =
        fun z : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ z * (Complex.Gamma z)⁻¹ := by
      funext z; rw [Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]
    rw [hfun]
    have hd1 : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ z) :=
      fun _ ↦ (differentiableAt_id.const_cpow (Or.inl h2pi0)).const_mul _
    exact hd1.mul Complex.differentiable_one_div_Gamma
  have hdD : Differentiable ℂ (fun z : ℂ ↦ (((NumberField.discr M).natAbs : ℝ) : ℂ) ^ (-z / 2)) :=
    fun _ ↦ (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hD0)
  exact ((((differentiable_const (2 : ℂ)).mul hdD).mul
    (hGR_diff.pow _)).mul (hGC_diff.pow _)).mul NumberField.differentiable_dedekindXi

private lemma zetaStripG_eq_mul_of_re_pos (M : Type*) [Field M] [NumberField M]
    {z : ℂ} (hz : 0 < z.re) :
    zetaStripG M z = z * dedekindZetaMulSubOne M z := by
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold zetaStripG
  change 2 * (D : ℂ) ^ (-z / 2) * (Gammaℝ z)⁻¹ ^ nrRealPlaces M *
      (Gammaℂ z)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M z = _
  rw [NumberField.dedekindXi_eq_mul_dedekindZetaMulSubOne hz]
  have hD_cancel : (D : ℂ) ^ (-z / 2) * (D : ℂ) ^ (z / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hD0, show -z / 2 + z / 2 = 0 by ring, Complex.cpow_zero]
  have hR_cancel : (Gammaℝ z)⁻¹ ^ nrRealPlaces M * Gammaℝ z ^ nrRealPlaces M = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Complex.Gammaℝ_ne_zero_of_re_pos hz), one_pow]
  have hC_ne : Gammaℂ z ≠ 0 := by
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi0)))
      (Complex.Gamma_ne_zero_of_re_pos hz)
  have hC_cancel : (Gammaℂ z)⁻¹ ^ nrComplexPlaces M * Gammaℂ z ^ nrComplexPlaces M = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hC_ne, one_pow]
  calc 2 * (D : ℂ) ^ (-z / 2) * (Gammaℝ z)⁻¹ ^ nrRealPlaces M *
          (Gammaℂ z)⁻¹ ^ nrComplexPlaces M *
          (1 / 2 * z * (D : ℂ) ^ (z / 2) * Gammaℝ z ^ nrRealPlaces M *
            Gammaℂ z ^ nrComplexPlaces M * dedekindZetaMulSubOne M z)
      = z * ((D : ℂ) ^ (-z / 2) * (D : ℂ) ^ (z / 2)) *
          ((Gammaℝ z)⁻¹ ^ nrRealPlaces M * Gammaℝ z ^ nrRealPlaces M) *
          ((Gammaℂ z)⁻¹ ^ nrComplexPlaces M * Gammaℂ z ^ nrComplexPlaces M) *
          dedekindZetaMulSubOne M z := by ring
    _ = z * dedekindZetaMulSubOne M z := by rw [hD_cancel, hR_cancel, hC_cancel]; ring

private lemma zetaStripF_isBigO_exp (M : Type*) [Field M] [NumberField M] (d : ℕ)
    (hfin : Module.finrank ℚ M = d) :
    ∃ A B : ℝ, (fun z : ℂ ↦ zetaStripG M z / (z + 7) ^ (3 * d + 2))
      =O[cobounded ℂ ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hD_ge1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hrank : nrRealPlaces M + nrComplexPlaces M ≤ d := by
    have h := card_add_two_mul_card_eq_rank M
    omega
  set B₀ : ℝ := 60 * (d : ℝ) + 10
  set C₀ : ℝ := 20 * D ^ (3 : ℕ) * (2 : ℝ) ^ d * Real.exp (120 * (d : ℝ))
  refine ⟨2, B₀, Asymptotics.IsBigO.of_bound C₀ ?_⟩
  filter_upwards [(Filter.eventually_mem_principal
    (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2)).filter_mono inf_le_right] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw_lo : -1 ≤ w.re := hw.1.le
  have hw_hi : w.re ≤ 2 := hw.2.le
  have hw7_ge1 : (1 : ℝ) ≤ ‖w + 7‖ ^ (3 * d + 2) := by
    have h1 : (3 : ℝ) ≤ ‖w + 7‖ := by
      have := (norm_add_seven_bounds hw_lo hw_hi).1
      linarith [abs_nonneg w.im]
    exact one_le_pow₀ (by linarith)
  have hD_w : ‖(D : ℂ) ^ (-w / 2)‖ ≤ D := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos]
    have hre : (-w / 2).re ≤ 1 := by rw [Complex.div_ofNat_re, Complex.neg_re]; linarith
    simpa using Real.rpow_le_rpow_of_exponent_le hD_ge1 hre
  have hGR_w : ‖(Gammaℝ w)⁻¹‖ ≤ Real.exp (30 + 30 * ‖w‖ ^ (2 : ℕ)) := by
    refine (norm_inv_Gammaℝ_strip_le hw_lo (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  have hGC_w : ‖(Gammaℂ w)⁻¹‖ ≤ Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ)) := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, norm_mul]
    have hGR_w1 : ‖(Gammaℝ (w + 1))⁻¹‖ ≤ Real.exp (90 + 30 * ‖w‖ ^ (2 : ℕ)) := by
      have hw1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
      refine (norm_inv_Gammaℝ_strip_le (by simp; linarith) (by simp; linarith)).trans
        (Real.exp_le_exp.mpr ?_)
      nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
    calc ‖(Gammaℝ w)⁻¹‖ * ‖(Gammaℝ (w + 1))⁻¹‖
        ≤ Real.exp (30 + 30 * ‖w‖ ^ (2 : ℕ)) * Real.exp (90 + 30 * ‖w‖ ^ (2 : ℕ)) :=
          mul_le_mul hGR_w hGR_w1 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ)) := by rw [← Real.exp_add]; ring_nf
  have harch_w : ‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M ≤
      Real.exp (120 * (d : ℝ) + 60 * (d : ℝ) * ‖w‖ ^ (2 : ℕ)) := by
    have hboth1 : ‖(Gammaℝ w)⁻¹‖ ≤ Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ)) :=
      hGR_w.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖]))
    calc ‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M
        ≤ (Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ))) ^ nrRealPlaces M *
            (Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ))) ^ nrComplexPlaces M :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hboth1 _)
            (pow_le_pow_left₀ (norm_nonneg _) hGC_w _) (by positivity) (by positivity)
      _ = (Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ))) ^ (nrRealPlaces M + nrComplexPlaces M) :=
          (pow_add _ _ _).symm
      _ ≤ (Real.exp (120 + 60 * ‖w‖ ^ (2 : ℕ))) ^ d :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hrank
      _ = Real.exp (120 * (d : ℝ) + 60 * (d : ℝ) * ‖w‖ ^ (2 : ℕ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hxi_w : ‖2 * NumberField.dedekindXi M w‖ ≤
      20 * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) * Real.exp (10 * ‖w‖ ^ (2 : ℕ)) := by
    have hxi0 := norm_two_mul_dedekindXi_strip_le M hw_lo hw_hi
    rw [hfin] at hxi0
    have hww1 : 2 * ‖w * (w - 1)‖ + 12 ≤ 20 * Real.exp (10 * ‖w‖ ^ (2 : ℕ)) := by
      rw [norm_mul]
      have h1 : ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w 1
      have h2 : ‖w‖ * ‖w - 1‖ ≤ ‖w‖ * (‖w‖ + 1) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
      have h3 : 1 + 10 * ‖w‖ ^ (2 : ℕ) ≤ Real.exp (10 * ‖w‖ ^ (2 : ℕ)) := by
        simpa [add_comm] using Real.add_one_le_exp (10 * ‖w‖ ^ (2 : ℕ))
      nlinarith [norm_nonneg w]
    calc ‖2 * NumberField.dedekindXi M w‖
        ≤ (2 * ‖w * (w - 1)‖ + 12) * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) := hxi0
      _ ≤ (20 * Real.exp (10 * ‖w‖ ^ (2 : ℕ))) * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right hww1 (by positivity)
      _ = 20 * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) * Real.exp (10 * ‖w‖ ^ (2 : ℕ)) := by ring
  have hf_le_G : ‖zetaStripG M w / (w + 7) ^ (3 * d + 2)‖ ≤ ‖zetaStripG M w‖ := by
    rw [norm_div, norm_pow]; exact div_le_self (norm_nonneg _) hw7_ge1
  have hG_eq' : ‖zetaStripG M w‖ = ‖(D : ℂ) ^ (-w / 2)‖ *
      (‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M) *
      ‖2 * NumberField.dedekindXi M w‖ := by
    unfold zetaStripG
    have : 2 * (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
        (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M w =
        (D : ℂ) ^ (-w / 2) * ((Gammaℝ w)⁻¹ ^ nrRealPlaces M *
          (Gammaℂ w)⁻¹ ^ nrComplexPlaces M) * (2 * NumberField.dedekindXi M w) := by ring
    change ‖2 * (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
      (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M w‖ = _
    rw [this, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  refine hf_le_G.trans ?_
  rw [hG_eq', Real.rpow_two ‖w‖]
  calc ‖(D : ℂ) ^ (-w / 2)‖ *
          (‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M) *
          ‖2 * NumberField.dedekindXi M w‖
      ≤ D * Real.exp (120 * (d : ℝ) + 60 * (d : ℝ) * ‖w‖ ^ (2 : ℕ)) *
          (20 * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) * Real.exp (10 * ‖w‖ ^ (2 : ℕ))) := by gcongr
    _ = C₀ * Real.exp (B₀ * ‖w‖ ^ (2 : ℕ)) := by
        dsimp [C₀, B₀]
        rw [Real.exp_add (120 * (d : ℝ))]
        have hexp_mul : Real.exp (60 * (d : ℝ) * ‖w‖ ^ (2 : ℕ)) *
            Real.exp (10 * ‖w‖ ^ (2 : ℕ)) =
            Real.exp ((60 * (d : ℝ) + 10) * ‖w‖ ^ (2 : ℕ)) := by
          rw [← Real.exp_add]; ring_nf
        linear_combination
          (20 * D ^ (3 : ℕ) * (2 : ℝ) ^ d * Real.exp (120 * (d : ℝ))) * hexp_mul

private lemma norm_zetaStripG_re_neg_one_le (d : ℕ) :
    ∃ C_left : ℝ, 1 ≤ C_left ∧
      ∀ (M : Type*) [Field M] [NumberField M], Module.finrank ℚ M = d →
        ∀ w : ℂ, w.re = -1 →
          ‖zetaStripG M w‖ ≤
            C_left * ((NumberField.discr M).natAbs : ℝ) ^ (3 : ℕ) *
              (|w.im| + 6) ^ (3 * d + 2) := by
  obtain ⟨_, UR, _, hUR_pos, hGR⟩ := Complex.exists_vertical_Gamma_div_sub_bounds 1 (-1 / 2)
  obtain ⟨_, UC, _, hUC_pos, hGC⟩ := Complex.exists_vertical_Gamma_div_sub_bounds 2 (-1)
  set K₁ : ℝ := max 1 (Real.pi ^ (-(3 / 2 : ℝ)) * UR)
  set K₂ : ℝ := max 1 ((2 * Real.pi) ^ (-(3 : ℝ)) * UC)
  set C_cpt : ℝ := 36 * (Real.exp 360) ^ d * (2 : ℝ) ^ d
  set C_large : ℝ := (K₁ * K₂ * 2) ^ d
  refine ⟨max 1 (max C_cpt C_large), le_max_left _ _, fun M _ _ hfin w hw ↦ ?_⟩
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hD_ge1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hrank : nrRealPlaces M + nrComplexPlaces M ≤ d := by
    have h := card_add_two_mul_card_eq_rank M
    omega
  have hr1_le : nrRealPlaces M ≤ d := by omega
  have hr2_le : nrComplexPlaces M ≤ d := by omega
  set t : ℝ := w.im
  have hw_eq : w = (-1 : ℂ) + (t : ℂ) * I := by apply Complex.ext <;> simp [hw, t]
  by_cases ht2 : 2 ≤ |t|
  · have h1w_eq : 1 - w = (2 : ℂ) + ((-t : ℝ) : ℂ) * I := by rw [hw_eq]; push_cast; ring
    have h1w_re : (1 - w).re = 2 := by rw [h1w_eq]; simp
    have h1w_gt1 : 1 < (1 - w).re := by linarith
    have hxi_symm : 2 * NumberField.dedekindXi M w =
        (1 - w) * (-w) * (D : ℂ) ^ ((1 - w) / 2) *
          Gammaℝ (1 - w) ^ nrRealPlaces M * Gammaℂ (1 - w) ^ nrComplexPlaces M *
          dedekindZeta M (1 - w) := by
      rw [← NumberField.dedekindXi_one_sub, NumberField.dedekindXi_eq_mul_dedekindZeta h1w_gt1]
      ring
    have hGw : zetaStripG M w =
        (1 - w) * (-w) * ((D : ℂ) ^ (-w / 2) * (D : ℂ) ^ ((1 - w) / 2)) *
          (Gammaℝ (1 - w) / Gammaℝ w) ^ nrRealPlaces M *
          (Gammaℂ (1 - w) / Gammaℂ w) ^ nrComplexPlaces M *
          dedekindZeta M (1 - w) := by
      unfold zetaStripG
      change 2 * (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
        (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M w = _
      have : 2 * (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
          (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M w =
          (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
            (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * (2 * NumberField.dedekindXi M w) := by ring
      rw [this, hxi_symm]
      simp_rw [div_eq_mul_inv, mul_pow]
      ring
    have hD_prod : ‖(D : ℂ) ^ (-w / 2) * (D : ℂ) ^ ((1 - w) / 2)‖ ≤ D ^ (3 : ℕ) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, ← Real.rpow_add hD_pos]
      have hre : (-w / 2).re + ((1 - w) / 2).re = 3 / 2 := by simp [hw]; norm_num
      rw [hre, ← Real.rpow_natCast D 3]
      exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
    have hGR_rat : ‖Gammaℝ (1 - w) / Gammaℝ w‖ ≤ K₁ * (|t| + 6) ^ (2 : ℕ) := by
      rw [Gammaℝ_def, Gammaℝ_def, h1w_eq, hw_eq]
      have hpi_rat : ‖(Real.pi : ℂ) ^ (-((2 : ℂ) + ((-t : ℝ) : ℂ) * I) / 2) /
          (Real.pi : ℂ) ^ (-((-1 : ℂ) + (t : ℂ) * I) / 2)‖ = Real.pi ^ (-(3 / 2 : ℝ)) := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
        congr 1; simp; norm_num
      have harg1 : ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) / 2 =
          ((1 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * I := by push_cast; ring
      have harg2 : ((-1 : ℂ) + (t : ℂ) * I) / 2 =
          ((-1 / 2 : ℝ) : ℂ) - ((-t / 2 : ℝ) : ℂ) * I := by push_cast; ring
      have hsplit_div :
          ((Real.pi : ℂ) ^ (-((2 : ℂ) + ((-t : ℝ) : ℂ) * I) / 2) *
            Complex.Gamma (((2 : ℂ) + ((-t : ℝ) : ℂ) * I) / 2)) /
          ((Real.pi : ℂ) ^ (-((-1 : ℂ) + (t : ℂ) * I) / 2) *
            Complex.Gamma (((-1 : ℂ) + (t : ℂ) * I) / 2)) =
          ((Real.pi : ℂ) ^ (-((2 : ℂ) + ((-t : ℝ) : ℂ) * I) / 2) /
            (Real.pi : ℂ) ^ (-((-1 : ℂ) + (t : ℂ) * I) / 2)) *
          (Complex.Gamma (((2 : ℂ) + ((-t : ℝ) : ℂ) * I) / 2) /
            Complex.Gamma (((-1 : ℂ) + (t : ℂ) * I) / 2)) := by ring
      rw [hsplit_div, norm_mul, hpi_rat, harg1, harg2]
      have hb1 : 1 ≤ |-t / 2| := by
        rw [abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; linarith
      have hst := (hGR (-t / 2) hb1).2
      have hsub_exp : (1 : ℝ) - (-1 / 2 : ℝ) = 3 / 2 := by norm_num
      have hst' : ‖Complex.Gamma (((1 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * I) /
          Complex.Gamma (((-1 / 2 : ℝ) : ℂ) - ((-t / 2 : ℝ) : ℂ) * I)‖ ≤
          UR * |-t / 2| ^ (3 / 2 : ℝ) := by
        simpa [hsub_exp] using hst
      have hrpow_le : |-t / 2| ^ (3 / 2 : ℝ) ≤ (|t| + 6) ^ (2 : ℕ) := by
        have hle_b : |-t / 2| ≤ |t| + 6 := by
          rw [abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; linarith
        calc |-t / 2| ^ (3 / 2 : ℝ) ≤ |-t / 2| ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
          _ = |-t / 2| ^ (2 : ℕ) := Real.rpow_two _
          _ ≤ (|t| + 6) ^ (2 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) hle_b 2
      calc Real.pi ^ (-(3 / 2 : ℝ)) * _
          ≤ Real.pi ^ (-(3 / 2 : ℝ)) * (UR * (|t| + 6) ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left (hst'.trans
              (mul_le_mul_of_nonneg_left hrpow_le hUR_pos.le)) (by positivity)
        _ = (Real.pi ^ (-(3 / 2 : ℝ)) * UR) * (|t| + 6) ^ (2 : ℕ) := by ring
        _ ≤ K₁ * (|t| + 6) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hGC_rat : ‖Gammaℂ (1 - w) / Gammaℂ w‖ ≤ K₂ * (|t| + 6) ^ (3 : ℕ) := by
      rw [Gammaℂ_def, Gammaℂ_def, h1w_eq, hw_eq]
      have hargC1 : (2 : ℂ) + ((-t : ℝ) : ℂ) * I = ((2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
        push_cast; rfl
      have hargC2 : (-1 : ℂ) + (t : ℂ) * I = ((-1 : ℝ) : ℂ) - ((-t : ℝ) : ℂ) * I := by
        push_cast; ring
      have hsplit_div :
          (2 * (2 * (Real.pi : ℂ)) ^ (-((2 : ℂ) + ((-t : ℝ) : ℂ) * I)) *
            Complex.Gamma ((2 : ℂ) + ((-t : ℝ) : ℂ) * I)) /
          (2 * (2 * (Real.pi : ℂ)) ^ (-((-1 : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma ((-1 : ℂ) + (t : ℂ) * I)) =
          ((2 * (Real.pi : ℂ)) ^ (-((2 : ℂ) + ((-t : ℝ) : ℂ) * I)) /
            (2 * (Real.pi : ℂ)) ^ (-((-1 : ℂ) + (t : ℂ) * I))) *
          (Complex.Gamma ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) /
            Complex.Gamma ((-1 : ℂ) + (t : ℂ) * I)) := by
        field_simp [two_ne_zero]
      rw [hsplit_div, norm_mul, hargC1, hargC2]
      have h2pi_rat :
          ‖(2 * (Real.pi : ℂ)) ^ (-(((2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) /
            (2 * (Real.pi : ℂ)) ^ (-(((-1 : ℝ) : ℂ) - ((-t : ℝ) : ℂ) * I))‖ =
            (2 * Real.pi) ^ (-(3 : ℝ)) := by
        have hcast : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
          ← Real.rpow_sub (by positivity)]
        congr 1; simp; norm_num
      rw [h2pi_rat]
      have hb1 : 1 ≤ |-t| := by rw [abs_neg]; linarith
      have hst := (hGC (-t) hb1).2
      have hsub_exp : (2 : ℝ) - (-1 : ℝ) = 3 := by norm_num
      have hst' : ‖Complex.Gamma (((2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) /
          Complex.Gamma (((-1 : ℝ) : ℂ) - ((-t : ℝ) : ℂ) * I)‖ ≤
          UC * (|t| + 6) ^ (3 : ℕ) := by
        rw [hsub_exp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_neg] at hst
        exact hst.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg t) (by linarith) 3) hUC_pos.le)
      calc (2 * Real.pi) ^ (-(3 : ℝ)) * _
          ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (UC * (|t| + 6) ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_left hst' (by positivity)
        _ = ((2 * Real.pi) ^ (-(3 : ℝ)) * UC) * (|t| + 6) ^ (3 : ℕ) := by ring
        _ ≤ K₂ * (|t| + 6) ^ (3 : ℕ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hζ1w : ‖dedekindZeta M (1 - w)‖ ≤ (2 : ℝ) ^ d := by
      rw [← hfin]; exact norm_dedekindZeta_re_two_le M h1w_re
    have hpoly_1w : ‖(1 - w) * (-w)‖ ≤ (|t| + 6) ^ (2 : ℕ) := by
      rw [norm_mul, norm_neg]
      have h1 : ‖1 - w‖ ≤ |t| + 2 := by
        calc ‖1 - w‖ ≤ |(1 - w).re| + |(1 - w).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |t| + 2 := by simp [hw]; ring
      have h2 : ‖w‖ ≤ |t| + 1 := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |t| + 1 := by simp [hw]; ring
      nlinarith [norm_nonneg (1 - w), norm_nonneg w, abs_nonneg t]
    rw [hGw, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hK1_ge1 : 1 ≤ K₁ := le_max_left _ _
    have hK2_ge1 : 1 ≤ K₂ := le_max_left _ _
    have hR_pow : ‖Gammaℝ (1 - w) / Gammaℝ w‖ ^ nrRealPlaces M ≤
        K₁ ^ d * (|t| + 6) ^ (2 * nrRealPlaces M) := by
      calc ‖Gammaℝ (1 - w) / Gammaℝ w‖ ^ nrRealPlaces M
          ≤ (K₁ * (|t| + 6) ^ (2 : ℕ)) ^ nrRealPlaces M :=
            pow_le_pow_left₀ (norm_nonneg _) hGR_rat _
        _ = K₁ ^ nrRealPlaces M * (|t| + 6) ^ (2 * nrRealPlaces M) := by rw [mul_pow, ← pow_mul]
        _ ≤ K₁ ^ d * (|t| + 6) ^ (2 * nrRealPlaces M) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1_ge1 hr1_le) (by positivity)
    have hC_pow : ‖Gammaℂ (1 - w) / Gammaℂ w‖ ^ nrComplexPlaces M ≤
        K₂ ^ d * (|t| + 6) ^ (3 * nrComplexPlaces M) := by
      calc ‖Gammaℂ (1 - w) / Gammaℂ w‖ ^ nrComplexPlaces M
          ≤ (K₂ * (|t| + 6) ^ (3 : ℕ)) ^ nrComplexPlaces M :=
            pow_le_pow_left₀ (norm_nonneg _) hGC_rat _
        _ = K₂ ^ nrComplexPlaces M * (|t| + 6) ^ (3 * nrComplexPlaces M) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ K₂ ^ d * (|t| + 6) ^ (3 * nrComplexPlaces M) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK2_ge1 hr2_le) (by positivity)
    have hexp_le : 2 + 2 * nrRealPlaces M + 3 * nrComplexPlaces M ≤ 3 * d + 2 := by omega
    calc ‖(1 - w) * (-w)‖ * ‖(D : ℂ) ^ (-w / 2) * (D : ℂ) ^ ((1 - w) / 2)‖ *
            ‖Gammaℝ (1 - w) / Gammaℝ w‖ ^ nrRealPlaces M *
            ‖Gammaℂ (1 - w) / Gammaℂ w‖ ^ nrComplexPlaces M * ‖dedekindZeta M (1 - w)‖
        ≤ (|t| + 6) ^ (2 : ℕ) * D ^ (3 : ℕ) *
            (K₁ ^ d * (|t| + 6) ^ (2 * nrRealPlaces M)) *
            (K₂ ^ d * (|t| + 6) ^ (3 * nrComplexPlaces M)) * (2 : ℝ) ^ d := by gcongr
      _ = C_large * D ^ (3 : ℕ) *
            (|t| + 6) ^ (2 + 2 * nrRealPlaces M + 3 * nrComplexPlaces M) := by
          dsimp [C_large]; rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ ≤ C_large * D ^ (3 : ℕ) * (|t| + 6) ^ (3 * d + 2) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith [abs_nonneg t]) hexp_le)
            (by dsimp [C_large]; positivity)
      _ ≤ max 1 (max C_cpt C_large) * D ^ (3 : ℕ) * (|t| + 6) ^ (3 * d + 2) := by
          have hmax : C_large ≤ max 1 (max C_cpt C_large) :=
            (le_max_right _ _).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (by positivity))
            (by positivity)
  · push Not at ht2
    have hw_norm : ‖w‖ ≤ 3 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 1 + 2 := by rw [hw]; norm_num; linarith [ht2.le]
        _ = 3 := by norm_num
    have hw1_norm : ‖w + 1‖ ≤ 2 := by
      rw [hw_eq, show (-1 : ℂ) + (t : ℂ) * I + 1 = (t : ℂ) * I by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact ht2.le
    have hGR_cpt : ‖(Gammaℝ w)⁻¹‖ ≤ Real.exp 120 :=
      (norm_inv_Gammaℝ_strip_le (by linarith) (by linarith)).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hGC_cpt : ‖(Gammaℂ w)⁻¹‖ ≤ Real.exp 360 := by
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, norm_mul]
      have hGR1_cpt : ‖(Gammaℝ (w + 1))⁻¹‖ ≤ Real.exp 240 :=
        (norm_inv_Gammaℝ_strip_le (by simp [hw]) (by simp [hw])).trans
          (Real.exp_le_exp.mpr (by linarith))
      calc ‖(Gammaℝ w)⁻¹‖ * ‖(Gammaℝ (w + 1))⁻¹‖
          ≤ Real.exp 120 * Real.exp 240 :=
            mul_le_mul hGR_cpt hGR1_cpt (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp 360 := by rw [← Real.exp_add]; norm_num
    have harch_cpt :
        ‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M ≤
          (Real.exp 360) ^ d := by
      have h1 : ‖(Gammaℝ w)⁻¹‖ ≤ Real.exp 360 :=
        hGR_cpt.trans (Real.exp_le_exp.mpr (by norm_num))
      calc _ ≤ (Real.exp 360) ^ nrRealPlaces M * (Real.exp 360) ^ nrComplexPlaces M :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
              (pow_le_pow_left₀ (norm_nonneg _) hGC_cpt _) (by positivity) (by positivity)
        _ = (Real.exp 360) ^ (nrRealPlaces M + nrComplexPlaces M) := (pow_add _ _ _).symm
        _ ≤ (Real.exp 360) ^ d := pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hrank
    have hD_cpt : ‖(D : ℂ) ^ (-w / 2)‖ ≤ D := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos]
      have hre : (-w / 2).re ≤ 1 := by simp [hw]; norm_num
      simpa using Real.rpow_le_rpow_of_exponent_le hD_ge1 hre
    have hww1_cpt : ‖w * (w - 1)‖ ≤ 12 := by
      rw [norm_mul]
      have h1 : ‖w - 1‖ ≤ 4 := by
        calc ‖w - 1‖ ≤ |(w - 1).re| + |(w - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ 2 + 2 := by
              rw [Complex.sub_re, Complex.one_re, hw, Complex.sub_im, Complex.one_im, sub_zero]
              norm_num; linarith [ht2.le]
          _ = 4 := by norm_num
      nlinarith [norm_nonneg w, norm_nonneg (w - 1)]
    have hxi_cpt : ‖2 * NumberField.dedekindXi M w‖ ≤ 36 * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) := by
      have hxi0 := norm_two_mul_dedekindXi_strip_le M (by linarith) (by linarith)
      rw [hfin] at hxi0
      calc ‖2 * NumberField.dedekindXi M w‖
          ≤ (2 * ‖w * (w - 1)‖ + 12) * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) := hxi0
        _ ≤ 36 * (D ^ (2 : ℕ) * (2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hG_eq' : ‖zetaStripG M w‖ = ‖(D : ℂ) ^ (-w / 2)‖ *
        (‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M) *
        ‖2 * NumberField.dedekindXi M w‖ := by
      unfold zetaStripG
      have : 2 * (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
          (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M w =
          (D : ℂ) ^ (-w / 2) * ((Gammaℝ w)⁻¹ ^ nrRealPlaces M *
            (Gammaℂ w)⁻¹ ^ nrComplexPlaces M) * (2 * NumberField.dedekindXi M w) := by ring
      change ‖2 * (D : ℂ) ^ (-w / 2) * (Gammaℝ w)⁻¹ ^ nrRealPlaces M *
        (Gammaℂ w)⁻¹ ^ nrComplexPlaces M * NumberField.dedekindXi M w‖ = _
      rw [this, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    rw [hG_eq']
    have ht6_ge1 : (1 : ℝ) ≤ (|t| + 6) ^ (3 * d + 2) := one_le_pow₀ (by linarith [abs_nonneg t])
    calc ‖(D : ℂ) ^ (-w / 2)‖ *
            (‖(Gammaℝ w)⁻¹‖ ^ nrRealPlaces M * ‖(Gammaℂ w)⁻¹‖ ^ nrComplexPlaces M) *
            ‖2 * NumberField.dedekindXi M w‖
        ≤ D * (Real.exp 360) ^ d * (36 * (D ^ (2 : ℕ) * (2 : ℝ) ^ d)) := by gcongr
      _ = C_cpt * D ^ (3 : ℕ) := by dsimp [C_cpt]; ring
      _ ≤ C_cpt * D ^ (3 : ℕ) * (|t| + 6) ^ (3 * d + 2) :=
          le_mul_of_one_le_right (by dsimp [C_cpt]; positivity) ht6_ge1
      _ ≤ max 1 (max C_cpt C_large) * D ^ (3 : ℕ) * (|t| + 6) ^ (3 * d + 2) := by
          have hmax : C_cpt ≤ max 1 (max C_cpt C_large) :=
            (le_max_left _ _).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (by positivity))
            (by positivity)

private theorem exists_dedekindZetaMulSubOne_strip_bound (d : ℕ) :
    ∃ C_strip : ℝ, 1 ≤ C_strip ∧
      ∀ (M : Type*) [Field M] [NumberField M], Module.finrank ℚ M = d →
        ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
          ‖dedekindZetaMulSubOne M s‖ ≤
            C_strip * ((NumberField.discr M).natAbs : ℝ) ^ (3 : ℕ) *
              (|s.im| + 6) ^ (3 * d + 2) := by
  obtain ⟨C_left, hC_left1, hleft_G⟩ := norm_zetaStripG_re_neg_one_le d
  let N_exp : ℕ := 3 * d + 2
  set C_bd : ℝ := (2 : ℝ) ^ N_exp * max C_left ((2 : ℝ) ^ d)
  refine ⟨2 * (2 : ℝ) ^ N_exp * C_bd, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N_exp := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ max C_left ((2 : ℝ) ^ d) := hC_left1.trans (le_max_left _ _)
    have h3 : 1 ≤ C_bd := by dsimp [C_bd]; nlinarith
    nlinarith
  intro M _ _ hfin s hslo hshi
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD_ge1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  let f : ℂ → ℂ := fun z ↦ zetaStripG M z / (z + 7) ^ N_exp
  have hf_diffOn : DifferentiableOn ℂ f {z : ℂ | -3 / 2 < z.re} := by
    intro z hz
    have hz_re : -3 / 2 < z.re := hz
    have hne7 : (z + (7 : ℂ)) ^ N_exp ≠ 0 := pow_ne_zero _ fun h0 ↦ by
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre0
      linarith
    exact (((differentiable_zetaStripG M) z).div (((differentiableAt_id (x := z)).add
      (differentiableAt_const (7 : ℂ))).pow N_exp) hne7).differentiableWithinAt
  have hf_diffCont : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) := by
    have hcl_sub : closure (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) ⊆ {z : ℂ | -3 / 2 < z.re} :=
      (closure_minimal (preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)).trans fun (z : ℂ) hz ↦ by
        change -3 / 2 < z.re
        linarith [hz.1]
    exact ⟨hf_diffOn.mono (subset_closure.trans hcl_sub),
      (hf_diffOn.mono hcl_sub).continuousOn⟩
  have hf_growth := zetaStripF_isBigO_exp M d hfin
  have hbd_right : ∀ w : ℂ, w.re = 2 → ‖f w‖ ≤ C_bd * D ^ (3 : ℕ) := by
    intro w hw
    have hw_gt1 : 1 < w.re := by linarith
    have hw_ne0 : w ≠ 0 := fun h ↦ by rw [h] at hw; norm_num at hw
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h] at hw; norm_num at hw
    have hGw : zetaStripG M w = w * (w - 1) * dedekindZeta M w := by
      rw [zetaStripG_eq_mul_of_re_pos M (by linarith), dedekindZetaMulSubOne_eq_mul hw_ne0 hw_ne1,
        dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw_gt1]
      ring
    have hζw : ‖dedekindZeta M w‖ ≤ (2 : ℝ) ^ d := by
      rw [← hfin]; exact norm_dedekindZeta_re_two_le M hw
    have hww1 : ‖w * (w - 1)‖ ≤ (|w.im| + 6) ^ (2 : ℕ) := by
      rw [norm_mul]
      have h1 : ‖w‖ ≤ |w.im| + 2 := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ = |w.im| + 2 := by rw [hw]; norm_num; ring
      have h2 : ‖w - 1‖ ≤ |w.im| + 1 := by
        calc ‖w - 1‖ ≤ |(w - 1).re| + |(w - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |w.im| + 1 := by simp [hw]; ring
      nlinarith [norm_nonneg w, norm_nonneg (w - 1), abs_nonneg w.im]
    have hw7_lb : ((|w.im| + 6) / 2) ^ N_exp ≤ ‖w + 7‖ ^ N_exp :=
      pow_le_pow_left₀ (by positivity) (norm_add_seven_bounds (by linarith) (by linarith)).1 _
    have hG_bd : ‖zetaStripG M w‖ ≤ (2 : ℝ) ^ d * D ^ (3 : ℕ) * (|w.im| + 6) ^ N_exp := by
      rw [hGw, norm_mul]
      have hpow_le : (|w.im| + 6) ^ (2 : ℕ) ≤ (|w.im| + 6) ^ N_exp :=
        pow_le_pow_right₀ (by linarith [abs_nonneg w.im]) (by dsimp [N_exp]; omega)
      have hD3_ge1 : (1 : ℝ) ≤ D ^ (3 : ℕ) := one_le_pow₀ hD_ge1
      calc ‖w * (w - 1)‖ * ‖dedekindZeta M w‖
          ≤ (|w.im| + 6) ^ (2 : ℕ) * (2 : ℝ) ^ d :=
            mul_le_mul hww1 hζw (norm_nonneg _) (by positivity)
        _ ≤ (|w.im| + 6) ^ N_exp * ((2 : ℝ) ^ d * D ^ (3 : ℕ)) :=
            mul_le_mul hpow_le (le_mul_of_one_le_right (by positivity) hD3_ge1)
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ d * D ^ (3 : ℕ) * (|w.im| + 6) ^ N_exp := by ring
    dsimp [f]; rw [norm_div, norm_pow]
    calc ‖zetaStripG M w‖ / ‖w + 7‖ ^ N_exp
        ≤ ((2 : ℝ) ^ d * D ^ (3 : ℕ) * (|w.im| + 6) ^ N_exp) / ((|w.im| + 6) / 2) ^ N_exp :=
          div_le_div₀ (by positivity) hG_bd (by positivity) hw7_lb
      _ = (2 : ℝ) ^ N_exp * (2 : ℝ) ^ d * D ^ (3 : ℕ) := by
          rw [div_pow]
          have hne : (|w.im| + 6) ^ N_exp ≠ 0 := pow_ne_zero _ (by positivity)
          field_simp [hne]
      _ ≤ C_bd * D ^ (3 : ℕ) := by
          dsimp [C_bd]
          have : 0 ≤ (2 : ℝ) ^ N_exp * D ^ (3 : ℕ) := by positivity
          have : (2 : ℝ) ^ d ≤ max C_left ((2 : ℝ) ^ d) := le_max_right _ _
          nlinarith
  have hbd_left : ∀ w : ℂ, w.re = -1 → ‖f w‖ ≤ C_bd * D ^ (3 : ℕ) := by
    intro w hw
    have hw7_lb : ((|w.im| + 6) / 2) ^ N_exp ≤ ‖w + 7‖ ^ N_exp :=
      pow_le_pow_left₀ (by positivity) (norm_add_seven_bounds (by linarith) (by linarith)).1 _
    have hG_bd := hleft_G M hfin w hw
    dsimp [f]; rw [norm_div, norm_pow]
    calc ‖zetaStripG M w‖ / ‖w + 7‖ ^ N_exp
        ≤ (C_left * D ^ (3 : ℕ) * (|w.im| + 6) ^ N_exp) / ((|w.im| + 6) / 2) ^ N_exp :=
          div_le_div₀ (by positivity) hG_bd (by positivity) hw7_lb
      _ = (2 : ℝ) ^ N_exp * C_left * D ^ (3 : ℕ) := by
          rw [div_pow]
          have hne : (|w.im| + 6) ^ N_exp ≠ 0 := pow_ne_zero _ (by positivity)
          field_simp [hne]
      _ ≤ C_bd * D ^ (3 : ℕ) := by
          dsimp [C_bd]
          have : 0 ≤ (2 : ℝ) ^ N_exp * D ^ (3 : ℕ) := by positivity
          have : C_left ≤ max C_left ((2 : ℝ) ^ d) := le_max_left _ _
          nlinarith
  have hf_le : ‖f s‖ ≤ C_bd * D ^ (3 : ℕ) :=
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num : (-1 : ℝ) < 2)
      hf_diffCont hf_growth hbd_left hbd_right ⟨by linarith, hshi⟩
  have hs7_ub : ‖s + 7‖ ^ N_exp ≤ (2 * (|s.im| + 6)) ^ N_exp :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_seven_bounds (by linarith) hshi).2 _
  have hGs_le : ‖zetaStripG M s‖ ≤ C_bd * D ^ (3 : ℕ) * (2 * (|s.im| + 6)) ^ N_exp := by
    have hne : ‖s + 7‖ ^ N_exp ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith)
    have h1 : ‖zetaStripG M s‖ / ‖s + 7‖ ^ N_exp ≤ C_bd * D ^ (3 : ℕ) := by
      simpa only [f, norm_div, norm_pow] using hf_le
    calc ‖zetaStripG M s‖ = (‖zetaStripG M s‖ / ‖s + 7‖ ^ N_exp) * ‖s + 7‖ ^ N_exp := by
          field_simp [hne]
      _ ≤ (C_bd * D ^ (3 : ℕ)) * (2 * (|s.im| + 6)) ^ N_exp :=
          mul_le_mul h1 hs7_ub (by positivity) (by dsimp [C_bd]; positivity)
  have hs_pos : 0 < s.re := by linarith
  have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ :=
    hslo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  rw [zetaStripG_eq_mul_of_re_pos M hs_pos, norm_mul] at hGs_le
  calc ‖dedekindZetaMulSubOne M s‖
      ≤ 2 * (‖s‖ * ‖dedekindZetaMulSubOne M s‖) := by
        nlinarith [norm_nonneg (dedekindZetaMulSubOne M s)]
    _ ≤ 2 * (C_bd * D ^ (3 : ℕ) * (2 * (|s.im| + 6)) ^ N_exp) :=
        mul_le_mul_of_nonneg_left hGs_le (by norm_num)
    _ = 2 * (2 : ℝ) ^ N_exp * C_bd * D ^ (3 : ℕ) * (|s.im| + 6) ^ N_exp := by
        rw [mul_pow]; ring

private lemma toUnitaryIdealWeight_inv_eq_star {K : Type*} [Field K] [NumberField K]
    {𝔪 : TauCeti.GlobalNumberFields.Modulus K}
    (η : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪) :
    (η⁻¹).toUnitaryIdealWeight = star η.toUnitaryIdealWeight := by
  have hinv_mul : η⁻¹ * η = 1 := by ext x; simp
  apply Subtype.ext
  ext I
  rw [TauCeti.UnitaryIdealWeight.star_eq_conj, TauCeti.UnitaryIdealWeight.val_conj,
    TauCeti.MultiplicativeIdealWeight.conj_apply,
    TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
    TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases hI : Ideal.IsPrimeTo I 𝔪.support
  · have hgood : η.toMultiplicativeIdealWeight.IsGood I := by
      rw [TauCeti.MultiplicativeIdealWeight.IsGood,
        TauCeti.GlobalNumberFields.RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
      exact hI
    have hnorm1 : ‖η.toMultiplicativeIdealWeight I‖ = 1 := by
      rw [← TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight] at hgood ⊢
      exact TauCeti.UnitaryIdealWeight.norm_eq_one η.toUnitaryIdealWeight hgood
    have hmul1 : (η⁻¹).toMultiplicativeIdealWeight I * η.toMultiplicativeIdealWeight I = 1 := by
      have h1 := congrArg (fun w : TauCeti.MultiplicativeIdealWeight K ↦ w I)
        (TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_mul η⁻¹ η)
      rw [hinv_mul, TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_one,
        TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply, ite_eq_left hI] at h1
      exact h1.symm
    have hmul2 : starRingEnd ℂ (η.toMultiplicativeIdealWeight I) *
        η.toMultiplicativeIdealWeight I = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
        Complex.ofReal_one]
    have hne : η.toMultiplicativeIdealWeight I ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
    exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
  · rw [TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
        _ hI,
      TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
        _ hI,
      map_zero]

private lemma continuedLFunction_primitiveArtinChar_inv_real
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    {χ : (L ≃ₐ[K] L) →* ℂˣ} (hχ : χ ≠ 1) {β : ℝ}
    (hβ : 1 - 1 / (Module.finrank ℚ K : ℝ) < β) :
    continuedLFunctionOfWeight
        (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ⁻¹).character.toUnitaryIdealWeight
        (β : ℂ) =
      conj (continuedLFunctionOfWeight
        (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
        (β : ℂ)) := by
  have hχ_inv : χ⁻¹ ≠ 1 := fun h ↦ hχ (by
    ext σ
    have h1 := congrArg (fun f : (L ≃ₐ[K] L) →* ℂˣ ↦ f σ) h
    simpa [MonoidHom.inv_apply] using h1)
  let w := (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
  let w_inv :=
    (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ⁻¹).character.toUnitaryIdealWeight
  have hw_star : w_inv = star w := by
    dsimp [w_inv, w]
    rw [TauCeti.ClassFieldTheory.primitiveArtinCharacter_inv,
      TauCeti.LFunctions.PrimitiveRayClassCharacter.character_inv]
    exact toUnitaryIdealWeight_inv_eq_star _
  let U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℂ → ℂ := continuedLFunctionOfWeight w
  let g : ℂ → ℂ := fun s ↦ conj (F (conj s))
  have hF_diff : DifferentiableOn ℂ F U :=
    TauCeti.ClassFieldTheory.differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hcz : conj z ∈ U := by simpa [U] using hz
    exact (differentiableAt_conj_conj_iff.mpr
      (hF_diff.differentiableAt (hU_open.mem_nhds hcz))).differentiableWithinAt
  have hg_L : ∀ s : ℂ, 1 < s.re →
      g s = LSeries (normCoeff K w_inv.toIdealArithmeticFunction) s := by
    intro s hs
    have hcs : 1 < (conj s).re := by simpa using hs
    dsimp [g, F]
    rw [continuedLFunctionOfWeight_eq_LSeries w hcs, LSeries, LSeries,
      Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
      have hcoeff : normCoeff K w_inv.toIdealArithmeticFunction n =
          conj (normCoeff K w.toIdealArithmeticFunction n) := by
        rw [hw_star]
        have hst : (star w).toIdealArithmeticFunction = star w.toIdealArithmeticFunction := by
          ext I
          rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
            UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
            UnitaryIdealWeight.star_eq_conj, UnitaryIdealWeight.val_conj,
            MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
            Pi.star_apply,
            MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
            MultiplicativeIdealWeight.conj_apply]
          rfl
        rw [hst, normCoeff_star_apply]
        rfl
      have hpow : conj ((n : ℂ) ^ conj s) = (n : ℂ) ^ s := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero
            (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.exp_conj, map_mul, Complex.conj_conj, ← Complex.ofReal_log hn_pos.le,
          Complex.conj_ofReal]
      rw [hcoeff, hpow]
  have heq :=
    TauCeti.ClassFieldTheory.eqOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ_inv
      hg_diff hg_L
  have hβU : (β : ℂ) ∈ U := by simpa [U] using hβ
  have hval := heq hβU
  dsimp [g, F, w, w_inv] at hval
  rw [Complex.conj_ofReal] at hval
  exact hval.symm

private lemma dedekindZetaMulSubOne_eq_mul_prod_artin
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] [DecidableEq ((L ≃ₐ[K] L) →* ℂˣ)]
    (hK_deg : 2 ≤ Module.finrank ℚ K) :
    let U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
    Set.EqOn (dedekindZetaMulSubOne L)
      (fun s ↦ dedekindZetaMulSubOne K s *
        ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ),
          continuedLFunctionOfWeight
            (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
            s) U := by
  intro U
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pos : U ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have h1 : (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hK_deg
      exact one_div_le_one_div_of_le (by norm_num) this
    change 0 < s.re
    have hs' : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re := hs
    linarith
  have hL_an : AnalyticOnNhd ℂ (dedekindZetaMulSubOne L) U :=
    ((differentiableOn_dedekindZetaMulSubOne (K := L)).mono hU_pos).analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ
      (fun s ↦ dedekindZetaMulSubOne K s *
        ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ),
          continuedLFunctionOfWeight
            (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
            s) U :=
    ((differentiableOn_dedekindZetaMulSubOne (K := K)).mono hU_pos).mul
      (DifferentiableOn.fun_finsetProd fun χ hχ ↦
        TauCeti.ClassFieldTheory.differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter
          (Finset.mem_erase.mp hχ).1)
  have hR_an := hR_diff.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := by
    have hpos : 0 < (Module.finrank ℚ K : ℝ)⁻¹ := by
      have : (2 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hK_deg
      positivity
    change 1 - 1 / (Module.finrank ℚ K : ℝ) < (2 : ℂ).re
    rw [one_div, Complex.re_ofNat]
    linarith
  have hev : dedekindZetaMulSubOne L =ᶠ[𝓝 (2 : ℂ)]
      (fun s ↦ dedekindZetaMulSubOne K s *
        ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ),
          continuedLFunctionOfWeight
            (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
            s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s (hs : 1 < s.re)
    have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
    rw [dedekindZetaMulSubOne_eq_mul hs0 hs1, dedekindZetaMulSubOne_eq_mul hs0 hs1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
      TauCeti.ClassFieldTheory.dedekindZeta_eq_dedekindZeta_mul_prod_continuedLFunctionOfWeight
        K L hs]
    ring
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (convex_halfSpace_re_gt _).isPreconnected h2U hev

private theorem exists_no_real_zero_cyc_and_kummer (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hodd : Odd ℓ) :
    ∃ c_real : ℝ, 0 < c_real ∧ c_real ≤ 1 / 8 ∧
      (∀ β : ℝ,
        1 - c_real / Real.log (max 3 ((NumberField.discr (CyclotomicField ℓ ℚ)).natAbs : ℝ)) ≤ β →
        β < 1 → dedekindZetaCont (CyclotomicField ℓ ℚ) (β : ℂ) ≠ 0) ∧
      (∀ u : ℕ, u ≠ 0 → (¬ ∃ m : ℕ, m ^ ℓ = u) →
        ∀ β : ℝ,
          1 - c_real / Real.log (max 3 ((NumberField.discr (KummerField ℓ u)).natAbs : ℝ)) ≤ β →
          β < 1 → dedekindZetaCont (KummerField ℓ u) (β : ℂ) ≠ 0) := by
  classical
  let K := CyclotomicField ℓ ℚ
  have hℓ_ge3 : 3 ≤ ℓ := by
    obtain ⟨k, hk⟩ := hodd
    have := hℓ.out.two_le
    omega
  have hK_deg : Module.finrank ℚ K = ℓ - 1 := finrank_cyclotomicField_prime ℓ
  have hK_deg2 : 2 ≤ Module.finrank ℚ K := by omega
  -- `dedekindZetaMulSubOne K` is continuous and nonzero at `s = 1`:
  have hK_one_ne : dedekindZetaMulSubOne K (1 : ℂ) ≠ 0 := by
    rw [dedekindZetaMulSubOne_one]
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have hK_cont : ContinuousAt (dedekindZetaMulSubOne K) (1 : ℂ) :=
    ((differentiableOn_dedekindZetaMulSubOne (K := K)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
  obtain ⟨δ_K, hδ_K_pos, hδ_K_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hK_cont.eventually_ne hK_one_ne)
  obtain ⟨c₀, hc₀_pos, _, hstark⟩ := exists_atMostOne_real_zero_dedekindZeta
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  set c_real : ℝ :=
    min (1 / 8) (min (1 / (2 * (ℓ : ℝ))) (min (δ_K / 2) (c₀ / (((ℓ - 1 : ℕ) * ℓ : ℝ) + 2))))
  have hc_pos : 0 < c_real := by
    have : 0 < (ℓ : ℝ) := by positivity
    dsimp [c_real]; positivity
  have hc_le8 : c_real ≤ 1 / 8 := min_le_left _ _
  have hc_le_ℓ : c_real ≤ 1 / (2 * (ℓ : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_δ : c_real ≤ δ_K / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_le_stark : c_real ≤ c₀ / (((ℓ - 1 : ℕ) * ℓ : ℝ) + 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c_real, hc_pos, hc_le8, ?_, ?_⟩
  · -- Part 1: `K = CyclotomicField ℓ ℚ`
    intro β hβ_lo hβ_hi hzero
    have hlogK_ge1 : (1 : ℝ) ≤ Real.log (max 3 ((NumberField.discr K).natAbs : ℝ)) :=
      hlog3_ge1.trans (Real.log_le_log (by norm_num) (le_max_left _ _))
    have hsub_le : c_real / Real.log (max 3 ((NumberField.discr K).natAbs : ℝ)) ≤ δ_K / 2 :=
      (div_le_self hc_pos.le hlogK_ge1).trans hc_le_δ
    have hdist : dist (β : ℂ) (1 : ℂ) < δ_K := by
      rw [dist_eq_norm, show (β : ℂ) - 1 = (((β - 1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hβ_pos : 0 < β := by linarith [div_le_self hc_pos.le hlogK_ge1]
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_hi.ne
    have hmul0 : dedekindZetaMulSubOne K (β : ℂ) = 0 := by
      rw [dedekindZetaMulSubOne_eq_mul hβ0 hβ1, hzero, mul_zero]
    exact hδ_K_ball hdist hmul0
  · -- Part 2: `L = KummerField ℓ u`
    intro u hu0 hnot β hβ_lo hβ_hi hzeroL
    let L := KummerField ℓ u
    obtain ⟨hgal, hcyc, hfinKL, hfinQL, _, _⟩ := kummerField_setup (ℓ := ℓ) hu0 hnot
    have : IsGalois K L := hgal
    have : IsCyclic (L ≃ₐ[K] L) := hcyc
    let _ : CommGroup (L ≃ₐ[K] L) := IsCyclic.commGroup
    have : IsMulCommutative (L ≃ₐ[K] L) := ⟨⟨mul_comm⟩⟩
    have : IsAbelianGalois K L := {}
    set M_L : ℝ := Real.log (max 3 ((NumberField.discr L).natAbs : ℝ))
    have hML_ge1 : 1 ≤ M_L := hlog3_ge1.trans (Real.log_le_log (by norm_num) (le_max_left _ _))
    have hDL_ge1 : (1 : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) :=
      Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
    have hlogDL_le : Real.log ((NumberField.discr L).natAbs : ℝ) ≤ M_L :=
      Real.log_le_log (by positivity) (le_max_right _ _)
    -- `β` lies in Stark's simple-zero window `[1 - r_L, 1)` for `L`:
    have hr_le_stark :
        c_real / M_L ≤ c₀ / ((Module.finrank ℚ L : ℝ) +
          Real.log ((NumberField.discr L).natAbs : ℝ) + 1) := by
      have hden_le : (Module.finrank ℚ L : ℝ) +
          Real.log ((NumberField.discr L).natAbs : ℝ) + 1 ≤
          (((ℓ - 1 : ℕ) * ℓ : ℝ) + 2) * M_L := by
        rw [hfinQL]; push_cast
        have h0 : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) := by positivity
        nlinarith
      calc c_real / M_L
          ≤ (c₀ / (((ℓ - 1 : ℕ) * ℓ : ℝ) + 2)) / M_L :=
            div_le_div_of_nonneg_right hc_le_stark (by positivity)
        _ = c₀ / ((((ℓ - 1 : ℕ) * ℓ : ℝ) + 2) * M_L) := div_div _ _ _
        _ ≤ c₀ / ((Module.finrank ℚ L : ℝ) +
              Real.log ((NumberField.discr L).natAbs : ℝ) + 1) :=
            div_le_div_of_nonneg_left hc₀_pos.le
              (by positivity) hden_le
    have hord1 : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 :=
      (hstark L).2 β (by linarith) hβ_hi hzeroL
    -- `β` also lies in `U = {s | 1 - 1 / [K : ℚ] < s.re}` and `ball 1 δ_K`:
    have hβ_in_U : 1 - 1 / (Module.finrank ℚ K : ℝ) < β := by
      have h1 : c_real / M_L ≤ 1 / (2 * (ℓ : ℝ)) :=
        (div_le_self hc_pos.le hML_ge1).trans hc_le_ℓ
      have h2 : 1 / (2 * (ℓ : ℝ)) < 1 / (Module.finrank ℚ K : ℝ) := by
        rw [hK_deg, Nat.cast_sub hℓ.out.pos, Nat.cast_one]
        have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_ge3
        exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
      linarith
    have hK_β_ne : dedekindZetaMulSubOne K (β : ℂ) ≠ 0 := by
      have hsub_le : c_real / M_L ≤ δ_K / 2 := (div_le_self hc_pos.le hML_ge1).trans hc_le_δ
      have hdist : dist (β : ℂ) (1 : ℂ) < δ_K := by
        rw [dist_eq_norm, show (β : ℂ) - 1 = (((β - 1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      exact hδ_K_ball hdist
    have hβ_pos : 0 < β := by linarith [div_le_self hc_pos.le hML_ge1]
    have hL_β_zero : dedekindZetaMulSubOne L (β : ℂ) = 0 := by
      rw [dedekindZetaMulSubOne_eq_mul (Complex.ofReal_ne_zero.mpr hβ_pos.ne')
        (by exact_mod_cast hβ_hi.ne), hzeroL, mul_zero]
    let F : ((L ≃ₐ[K] L) →* ℂˣ) → ℂ → ℂ := fun χ ↦
      continuedLFunctionOfWeight
        (TauCeti.ClassFieldTheory.primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight
    let U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hβU : (β : ℂ) ∈ U := by simpa [U] using hβ_in_U
    have hfac_U := dedekindZetaMulSubOne_eq_mul_prod_artin K L hK_deg2
    have hfac_β : dedekindZetaMulSubOne L (β : ℂ) =
        dedekindZetaMulSubOne K (β : ℂ) *
          ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ), F χ (β : ℂ) :=
      hfac_U hβU
    rw [hL_β_zero] at hfac_β
    have hprod_zero : ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ), F χ (β : ℂ) = 0 :=
      (mul_eq_zero.mp hfac_β.symm).resolve_left hK_β_ne
    obtain ⟨χ₀, hχ₀_mem, hFχ₀_zero⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
    have hχ₀_ne1 : χ₀ ≠ 1 := (Finset.mem_erase.mp hχ₀_mem).1
    have hχ₀_inv_ne1 : χ₀⁻¹ ≠ 1 := fun h ↦ hχ₀_ne1 (by
      ext σ
      have h1 := congrArg (fun f : (L ≃ₐ[K] L) →* ℂˣ ↦ f σ) h
      simpa [MonoidHom.inv_apply] using h1)
    have hχ₀_inv_mem : χ₀⁻¹ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ) :=
      Finset.mem_erase.mpr ⟨hχ₀_inv_ne1, Finset.mem_univ _⟩
    -- Since `|Gal(L/K)| = ℓ` is odd and `χ₀ ≠ 1`, `χ₀⁻¹ ≠ χ₀`:
    have hχ₀_ne_inv : χ₀ ≠ χ₀⁻¹ := by
      intro heq
      have hcardG : Nat.card (L ≃ₐ[K] L) = ℓ := by
        rw [IsGalois.card_aut_eq_finrank K L, hfinKL]
      obtain ⟨k, hk⟩ := hodd
      have h1 : χ₀ = 1 := MonoidHom.ext fun σ ↦ by
        set z : ℂˣ := χ₀ σ
        have hz2 : z ^ 2 = 1 := by
          have hinv_eq : χ₀ σ = (χ₀ σ)⁻¹ := by
            have := congrArg (fun f : (L ≃ₐ[K] L) →* ℂˣ ↦ f σ) heq
            simpa [MonoidHom.inv_apply] using this
          rw [sq]
          dsimp [z]
          nth_rw 2 [hinv_eq]
          exact mul_inv_cancel (χ₀ σ)
        have hσ_card : σ ^ Nat.card (L ≃ₐ[K] L) = 1 := pow_card_eq_one'
        have hzℓ : z ^ ℓ = 1 := by
          rw [← hcardG]
          dsimp [z]
          rw [← map_pow, hσ_card, map_one]
        rw [MonoidHom.one_apply]
        calc z = (1 : ℂˣ) ^ k * z := by simp
          _ = (z ^ 2) ^ k * z := by rw [hz2]
          _ = z ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ]
          _ = 1 := by rw [← hk, hzℓ]
      exact hχ₀_ne1 h1
    have hFχ₀_inv_zero : F χ₀⁻¹ (β : ℂ) = 0 := by
      dsimp [F]
      rw [continuedLFunction_primitiveArtinChar_inv_real K L hχ₀_ne1 hβ_in_U]
      change conj (F χ₀ (β : ℂ)) = 0
      rw [hFχ₀_zero, map_zero]
    -- Factor out both `F χ₀` and `F χ₀⁻¹` near `β` to get `analyticOrderAt ≥ 2`:
    let S_rest := (Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ)).erase χ₀ |>.erase χ₀⁻¹
    let H_rest : ℂ → ℂ := fun s ↦ dedekindZetaMulSubOne K s * ∏ χ ∈ S_rest, F χ s
    have hF_an : ∀ χ : (L ≃ₐ[K] L) →* ℂˣ, χ ≠ 1 → AnalyticAt ℂ (F χ) (β : ℂ) :=
      fun χ hχ ↦ (TauCeti.ClassFieldTheory.differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter
        hχ).analyticOnNhd hU_open (β : ℂ) hβU
    have hK_an : AnalyticAt ℂ (dedekindZetaMulSubOne K) (β : ℂ) :=
      (differentiableOn_dedekindZetaMulSubOne (K := K)).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re) (β : ℂ) (by simp [hβ_pos])
    have hL_an : AnalyticAt ℂ (dedekindZetaMulSubOne L) (β : ℂ) :=
      (differentiableOn_dedekindZetaMulSubOne (K := L)).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re) (β : ℂ) (by simp [hβ_pos])
    have hH_an : AnalyticAt ℂ H_rest (β : ℂ) :=
      hK_an.mul (Finset.analyticAt_fun_prod S_rest fun χ hχ ↦
        hF_an χ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hχ).2).2).1)
    have hχ₀_inv_in_erase :
        χ₀⁻¹ ∈ (Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ)).erase χ₀ :=
      Finset.mem_erase.mpr ⟨hχ₀_ne_inv.symm, hχ₀_inv_mem⟩
    have hev_prod : dedekindZetaMulSubOne L =ᶠ[𝓝 (β : ℂ)]
        F χ₀ * (F χ₀⁻¹ * H_rest) := by
      filter_upwards [hU_open.mem_nhds hβU] with s hs
      have h1 : dedekindZetaMulSubOne L s =
          dedekindZetaMulSubOne K s *
            ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ), F χ s :=
        hfac_U hs
      have hp1 : ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ), F χ s =
          F χ₀ s * ∏ χ ∈ (Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ)).erase χ₀, F χ s :=
        (Finset.mul_prod_erase _ _ hχ₀_mem).symm
      have hp2 : ∏ χ ∈ (Finset.univ.erase (1 : (L ≃ₐ[K] L) →* ℂˣ)).erase χ₀, F χ s =
          F χ₀⁻¹ s * ∏ χ ∈ S_rest, F χ s :=
        (Finset.mul_prod_erase _ _ hχ₀_inv_in_erase).symm
      rw [h1, hp1, hp2]
      dsimp [H_rest, Pi.mul_apply]
      ring
    have hord_L_eq : analyticOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 := by
      rw [hL_an.meromorphicOrderAt_eq] at hord1
      cases h : analyticOrderAt (dedekindZetaMulSubOne L) (β : ℂ) with
      | top => simp [h] at hord1
      | coe n =>
        rw [h] at hord1
        have hn : (n : ℤ) = 1 := WithTop.coe_inj.mp hord1
        have hn1 : n = 1 := by omega
        simp [hn1]
    have hord_ge1_1 : (1 : ENat) ≤ analyticOrderAt (F χ₀) (β : ℂ) := by
      cases h : analyticOrderAt (F χ₀) (β : ℂ) with
      | top => exact le_top
      | coe n =>
        cases n with
        | zero =>
          exact absurd hFχ₀_zero ((hF_an χ₀ hχ₀_ne1).analyticOrderAt_eq_zero.mp h)
        | succ k => exact_mod_cast Nat.succ_pos k
    have hord_ge1_2 : (1 : ENat) ≤ analyticOrderAt (F χ₀⁻¹) (β : ℂ) := by
      cases h : analyticOrderAt (F χ₀⁻¹) (β : ℂ) with
      | top => exact le_top
      | coe n =>
        cases n with
        | zero =>
          exact absurd hFχ₀_inv_zero ((hF_an χ₀⁻¹ hχ₀_inv_ne1).analyticOrderAt_eq_zero.mp h)
        | succ k => exact_mod_cast Nat.succ_pos k
    have hord_sum : analyticOrderAt (dedekindZetaMulSubOne L) (β : ℂ) =
        analyticOrderAt (F χ₀) (β : ℂ) +
          (analyticOrderAt (F χ₀⁻¹) (β : ℂ) + analyticOrderAt H_rest (β : ℂ)) := by
      rw [analyticOrderAt_congr hev_prod,
        analyticOrderAt_mul (hF_an χ₀ hχ₀_ne1) ((hF_an χ₀⁻¹ hχ₀_inv_ne1).mul hH_an),
        analyticOrderAt_mul (hF_an χ₀⁻¹ hχ₀_inv_ne1) hH_an]
    have h2_le : (2 : ENat) ≤ analyticOrderAt (dedekindZetaMulSubOne L) (β : ℂ) := by
      rw [hord_sum]
      calc (2 : ENat) = 1 + (1 + 0) := rfl
        _ ≤ analyticOrderAt (F χ₀) (β : ℂ) +
              (analyticOrderAt (F χ₀⁻¹) (β : ℂ) + analyticOrderAt H_rest (β : ℂ)) :=
            add_le_add hord_ge1_1 (add_le_add hord_ge1_2 (OrderBot.bot_le _))
    rw [hord_L_eq] at h2_le
    exact absurd h2_le (by decide)

private lemma norm_dedekindZeta_le_of_one_add_re (M : Type*) [Field M] [NumberField M]
    {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) {z : ℂ} (hz : z.re = 1 + α) :
    ‖dedekindZeta M z‖ ≤ (2 / α) ^ Module.finrank ℚ M := by
  have hz_gt1 : 1 < z.re := by linarith
  have h1 : ‖dedekindZeta M z‖ ≤ (dedekindZeta M ((1 + α : ℝ) : ℂ)).re := by
    rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
    have hs_sum : LSeriesSummable (fun n ↦ (dedekindZetaCoeff M n : ℂ)) z :=
      (LSeriesSummable_dedekindZetaCoeff_iff M).mpr hz_gt1
    have hsum_c : LSeriesSummable (fun n ↦ (dedekindZetaCoeff M n : ℂ)) ((1 : ℂ) + (α : ℂ)) :=
      (LSeriesSummable_dedekindZetaCoeff_iff M).mpr (by simp; linarith)
    have hterm (n : ℕ) :
        LSeries.term (fun k ↦ (dedekindZetaCoeff M k : ℂ)) ((1 : ℂ) + (α : ℂ)) n =
          (((if n = 0 then (0 : ℝ)
            else (dedekindZetaCoeff M n : ℝ) / (n : ℝ) ^ (1 + α) : ℝ) : ℝ) : ℂ) := by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, Complex.ofReal_div,
          Complex.ofReal_natCast,
          show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hsum_r : Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else (dedekindZetaCoeff M n : ℝ) / (n : ℝ) ^ (1 + α)) :=
      (Complex.reCLM.summable hsum_c).congr fun n ↦ by simp [hterm n]
    rw [show ((1 + α : ℝ) : ℂ) = (1 : ℂ) + (α : ℂ) by push_cast; rfl,
      dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries, tsum_congr hterm,
      ← Complex.ofReal_tsum, Complex.ofReal_re]
    refine (norm_tsum_le_tsum_norm hs_sum.norm).trans
      (Summable.tsum_le_tsum (fun n ↦ ?_) hs_sum.norm hsum_r)
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, norm_div, Complex.norm_natCast,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hz]
  have h1a_le : 1 + 1 / α ≤ 2 / α := by
    have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα_pos]; linarith
    rw [show 2 / α = 1 / α + 1 / α by ring]; linarith
  calc ‖dedekindZeta M z‖ ≤ (dedekindZeta M ((1 + α : ℝ) : ℂ)).re := h1
    _ ≤ (riemannZeta ((1 + α : ℝ) : ℂ)).re ^ Module.finrank ℚ M :=
        dedekindZeta_real_le_riemannZeta_pow (by linarith)
    _ ≤ (1 + 1 / α) ^ Module.finrank ℚ M :=
        pow_le_pow_left₀ (riemannZeta_real_pos (by linarith)).2.le (riemannZeta_real_le hα_pos) _
    _ ≤ (2 / α) ^ Module.finrank ℚ M :=
        pow_le_pow_left₀ (by positivity) h1a_le _

private lemma norm_dedekindZetaMulSubOne_threeFourOne_ge
    (M : Type*) [Field M] [NumberField M] {d : ℕ} (hfin : Module.finrank ℚ M = d)
    {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (t : ℝ) :
    (α / 2) ^ (d + 1) ≤
      ‖dedekindZetaMulSubOne M (((1 + α : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  set s : ℂ := ((1 + α : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 + α := by simp [s]
  have hs_gt1 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs_gt1; norm_num at hs_gt1
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs_gt1; norm_num at hs_gt1
  have h341 := (1 : UnitaryIdealWeight M).norm_dedekindZeta_threeFourOne_ge_one
    (σ := 1 + α) (by linarith) t
  have h1wt : (1 : UnitaryIdealWeight M).toIdealArithmeticFunction = 1 := by
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_one,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
  rw [one_pow, h1wt, ← dedekindZeta_eq_LSeries_normCoeff_one,
    ← dedekindZeta_eq_LSeries_normCoeff_one,
    show (((1 + α : ℝ) : ℂ) + I * (t : ℂ)) = s by dsimp [s]; ring] at h341
  set s₂ : ℂ := ((1 + α : ℝ) : ℂ) + 2 * I * (t : ℂ)
  have hs₂_re : s₂.re = 1 + α := by simp [s₂]
  have hζ0 : ‖dedekindZeta M ((1 + α : ℝ) : ℂ)‖ ≤ (2 / α) ^ d := by
    rw [← hfin]; exact norm_dedekindZeta_le_of_one_add_re M hα_pos hα_le1 (by simp)
  have hζ2 : ‖dedekindZeta M s₂‖ ≤ (2 / α) ^ d := by
    rw [← hfin]; exact norm_dedekindZeta_le_of_one_add_re M hα_pos hα_le1 hs₂_re
  have hpow4 : 1 ≤ ((2 / α) ^ d * ‖dedekindZeta M s‖) ^ (4 : ℕ) := by
    calc (1 : ℝ)
        ≤ ‖dedekindZeta M ((1 + α : ℝ) : ℂ) ^ 3 * dedekindZeta M s ^ 4 * dedekindZeta M s₂‖ := h341
      _ = ‖dedekindZeta M ((1 + α : ℝ) : ℂ)‖ ^ 3 * ‖dedekindZeta M s‖ ^ 4 * ‖dedekindZeta M s₂‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ ((2 / α) ^ d) ^ 3 * ‖dedekindZeta M s‖ ^ 4 * ((2 / α) ^ d) := by gcongr
      _ = ((2 / α) ^ d * ‖dedekindZeta M s‖) ^ (4 : ℕ) := by rw [mul_pow]; ring
  have hprod_ge1 : 1 ≤ (2 / α) ^ d * ‖dedekindZeta M s‖ :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) (by simpa using hpow4)
  have hζ_lb : (α / 2) ^ d ≤ ‖dedekindZeta M s‖ := by
    have hpos : 0 < (2 / α) ^ d := by positivity
    have hinv : ((2 / α) ^ d)⁻¹ = (α / 2) ^ d := by rw [← inv_pow, inv_div]
    rw [← hinv, inv_le_iff_one_le_mul₀' hpos]
    exact hprod_ge1
  have hsm1_lb : α / 2 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = α := by simp [s]
    calc α / 2 ≤ α := by linarith
      _ ≤ |α| := le_abs_self α
      _ = |(s - 1).re| := by rw [hre]
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  rw [dedekindZetaMulSubOne_eq_mul hs0 hs1, dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs_gt1,
    norm_mul, pow_succ']
  exact mul_le_mul hsm1_lb hζ_lb (by positivity) (norm_nonneg _)

private lemma analyticOrderAt_finset_prod' {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    analyticOrderAt (fun w ↦ ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a t ha ih =>
    have hfa : AnalyticAt ℂ (f a) z := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, AnalyticAt ℂ (f i) z := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_an : AnalyticAt ℂ (fun w ↦ ∏ i ∈ t, f i w) z :=
      Finset.analyticAt_fun_prod t fun i hi ↦ hft i hi
    have heq : (fun w ↦ ∏ i ∈ insert a t, f i w) = f a * fun w ↦ ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [heq, Finset.sum_insert ha, analyticOrderAt_mul hfa hprod_an, ih hft]

private lemma logDeriv_finset_prod_pow' {ι : Type*} (s : Finset ι)
    (b : ι → ℂ → ℂ) (m : ι → ℕ) {z : ℂ}
    (hb : ∀ i ∈ s, DifferentiableAt ℂ (b i) z ∧ b i z ≠ 0) :
    logDeriv (fun w ↦ ∏ i ∈ s, (b i w) ^ m i) z =
      ∑ i ∈ s, (m i : ℂ) * logDeriv (b i) z := by
  have h1 := logDeriv_prod (s := s) (f := fun i w ↦ (b i w) ^ m i) (x := z)
    (fun i hi ↦ pow_ne_zero _ (hb i hi).2)
    (fun i hi ↦ (hb i hi).1.pow (m i))
  have hfun : (∏ i ∈ s, fun w ↦ (b i w) ^ m i) = fun w ↦ ∏ i ∈ s, (b i w) ^ m i := by
    ext w; exact Finset.prod_apply w s (fun i w ↦ (b i w) ^ m i)
  rw [← hfun, h1]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hd : HasDerivAt (fun w ↦ (b i w) ^ m i)
      ((m i : ℂ) * (b i z) ^ (m i - 1) * deriv (b i) z) z :=
    (hb i hi).1.hasDerivAt.pow (m i)
  rw [logDeriv_apply, hd.deriv]
  cases m i with
  | zero => simp
  | succ k =>
    have hne : b i z ≠ 0 := (hb i hi).2
    simp only [Nat.succ_sub_one, pow_succ, logDeriv_apply]
    field_simp [hne, pow_ne_zero k hne]

private noncomputable def diskBlaschke (s₀ : ℂ) (R : ℝ) (ρ s : ℂ) : ℂ :=
  (R : ℂ) * (s - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s - s₀))

private lemma diskBlaschke_denom_ne_zero {s₀ ρ s : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hprod : ‖ρ - s₀‖ * R' < R ^ 2) (hs : s ∈ ball s₀ R') :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s - s₀) ≠ 0 := by
  have hs_lt : ‖s - s₀‖ < R' := by simpa [mem_ball, dist_eq_norm] using hs
  have hnorm_lt : ‖starRingEnd ℂ (ρ - s₀) * (s - s₀)‖ < ‖(R : ℂ) ^ 2‖ := by
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc ‖ρ - s₀‖ * ‖s - s₀‖ ≤ ‖ρ - s₀‖ * R' :=
          mul_le_mul_of_nonneg_left hs_lt.le (norm_nonneg _)
      _ < R ^ 2 := hprod
  intro hzero
  rw [sub_eq_zero.mp hzero] at hnorm_lt
  exact lt_irrefl _ hnorm_lt

private lemma diskBlaschke_differentiableOn {s₀ ρ : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hprod : ‖ρ - s₀‖ * R' < R ^ 2) :
    DifferentiableOn ℂ (diskBlaschke s₀ R ρ) (ball s₀ R') := by
  intro s hs
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (R : ℂ) * (w - ρ)) s :=
    (differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (w - s₀)) s :=
    (differentiableAt_const _).sub
      ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _)))
  exact (hnum.div hden (diskBlaschke_denom_ne_zero hR hprod hs)).differentiableWithinAt

private lemma diskBlaschke_analyticOrderAt {s₀ ρ z : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hprod : ‖ρ - s₀‖ * R' < R ^ 2) (hz : z ∈ ball s₀ R') :
    analyticOrderAt (diskBlaschke s₀ R ρ) z = if z = ρ then 1 else 0 := by
  have han : AnalyticAt ℂ (diskBlaschke s₀ R ρ) z :=
    (diskBlaschke_differentiableOn hR hprod).analyticOnNhd isOpen_ball z hz
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 :=
    diskBlaschke_denom_ne_zero hR hprod hz
  by_cases hzr : z = ρ
  · subst hzr
    rw [ite_eq_left rfl]
    have hval : diskBlaschke s₀ R z z = 0 := by simp [diskBlaschke]
    have hnum : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * (w - z)) (R : ℂ) z := by
      simpa using ((hasDerivAt_id z).sub_const z).const_mul (R : ℂ)
    have hden : HasDerivAt
        (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (w - s₀))
        (-starRingEnd ℂ (z - s₀)) z := by
      simpa using (((hasDerivAt_id z).sub_const s₀).const_mul (starRingEnd ℂ (z - s₀))).const_sub
        ((R : ℂ) ^ 2)
    have hdiv := hnum.div hden hden_ne
    have hderiv_ne : deriv (diskBlaschke s₀ R z) z ≠ 0 := by
      have hfun : diskBlaschke s₀ R z =
          (fun w : ℂ ↦ (R : ℂ) * (w - z)) /
            (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (w - s₀)) := rfl
      rw [hfun, hdiv.deriv]
      simp only [sub_self, mul_zero, zero_mul, sub_zero]
      have h1 : ((R : ℂ) * ((R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (z - s₀))) /
          ((R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (z - s₀)) ^ 2 =
          (R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (z - s₀) * (z - s₀)) := by
        field_simp [hden_ne]
      rw [h1]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hden_ne
    exact han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hval hderiv_ne
  · rw [ite_eq_right hzr]
    exact han.analyticOrderAt_eq_zero.mpr
      (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hzr)) hden_ne)

private lemma diskBlaschke_norm_eq_one_on_sphere {s₀ ρ s : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hs : s ∈ sphere s₀ R) :
    ‖diskBlaschke s₀ R ρ s‖ = 1 := by
  have hw : ‖s - s₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hs
  have hwa : s - ρ ≠ 0 := fun h ↦ by
    have hsr : s = ρ := sub_eq_zero.mp h
    rw [hsr] at hw; linarith
  set w : ℂ := s - s₀
  set a : ℂ := ρ - s₀
  have hmul_conj : w * starRingEnd ℂ w = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, Complex.ofReal_pow]
  have hsub : s - ρ = w - a := by dsimp [w, a]; ring
  have hden : (R : ℂ) ^ 2 - starRingEnd ℂ a * w = w * starRingEnd ℂ (w - a) := by
    rw [← hmul_conj, map_sub (starRingEnd ℂ) w a]; ring
  rw [diskBlaschke]
  change ‖(R : ℂ) * (s - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * w)‖ = 1
  rw [hden, hsub, norm_div, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg hR.le, hw]
  exact div_self (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr (hsub ▸ hwa)))

private lemma diskBlaschke_apply_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    diskBlaschke s₀ R ρ s₀ = (s₀ - ρ) / (R : ℂ) := by
  simp only [diskBlaschke, sub_self, mul_zero, sub_zero]
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hR0]

private lemma diskBlaschke_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ≠ s₀) :
    (logDeriv (diskBlaschke s₀ R ρ) s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * (w - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt
      (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (w - s₀))
      (-starRingEnd ℂ (ρ - s₀)) s₀ := by
    simpa using (((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))).const_sub
      ((R : ℂ) ^ 2)
  have hden0 : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by simp [hR0]
  have hdiv := hnum.div hden hden0
  have hld : logDeriv (diskBlaschke s₀ R ρ) s₀ =
      (s₀ - ρ)⁻¹ - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
    have hfun : diskBlaschke s₀ R ρ =
        (fun w : ℂ ↦ (R : ℂ) * (w - ρ)) /
          (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (w - s₀)) := rfl
    rw [logDeriv_apply, hfun, hdiv.deriv]
    change _ / ((R : ℂ) * (s₀ - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀))) = _
    simp only [sub_self, mul_zero, sub_zero]
    have hsr : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
    have hconj : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
      rw [show ρ - s₀ = -(s₀ - ρ) by ring, map_neg]
    rw [hconj]
    field_simp [hR0, hsr]
  rw [hld, Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have h2 : (starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2).re = (s₀ - ρ).re / R ^ 2 := by
    rw [div_eq_mul_inv, show ((R : ℂ) ^ 2)⁻¹ = (((R ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      mul_comm, Complex.re_ofReal_mul, Complex.conj_re, div_eq_inv_mul]
  rw [h2]; ring

private lemma blaschke_disk_logDeriv_bound (M : Type*) [Field M] [NumberField M]
    {α t₀ lb B : ℝ} (hα_pos : 0 < α) (hlb_pos : 0 < lb) (hlb_lt : lb < B)
    (hfs0_lb : lb ≤ ‖dedekindZetaMulSubOne M (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I)‖)
    (hB : ∀ s ∈ closedBall (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I) (9 / 20),
      ‖dedekindZetaMulSubOne M s‖ ≤ B)
    (Z_sub : Finset ℂ)
    (hZ_sub : ∀ ρ ∈ Z_sub, dedekindZetaMulSubOne M ρ = 0 ∧
      ‖ρ - (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I)‖ ≤ 1 / 5) :
    let s₀ : ℂ := ((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I
    ∑ ρ ∈ Z_sub, (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 25 / 4) ≤
      (logDeriv (dedekindZetaMulSubOne M) s₀).re + 10 * Real.log (B / lb) := by
  classical
  intro s₀
  set f : ℂ → ℂ := dedekindZetaMulSubOne M
  have hB_pos : 0 < B := hlb_pos.trans hlb_lt
  have hs0_re : s₀.re = 1 + α := by simp [s₀]
  have hopen_pos : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} :=
    (differentiableOn_dedekindZetaMulSubOne (K := M)).analyticOnNhd hopen_pos
  have hcb_sub_pos : closedBall s₀ (9 / 20) ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    simp only [mem_closedBall, dist_eq_norm] at hs
    have hre : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
    have h1 : s₀.re - s.re ≤ 9 / 20 := by
      have := neg_le_of_abs_le (hre.trans hs)
      rw [Complex.sub_re] at this; linarith
    change 0 < s.re; linarith
  have hs0_pos : s₀ ∈ {s : ℂ | 0 < s.re} := by change 0 < s₀.re; linarith
  have hfs0_ne : f s₀ ≠ 0 := fun h ↦ by
    have h0 : ‖f s₀‖ = 0 := by simp [h]
    have hlb' : lb ≤ ‖f s₀‖ := hfs0_lb
    linarith
  have hZ_fin : (closedBall s₀ (9 / 20) ∩
      Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re})).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact (isCompact_closedBall s₀ (9 / 20))
      hcb_sub_pos Subset.rfl
  let Zfin : Finset ℂ := hZ_fin.toFinset
  let Dset : Finset ℝ := Zfin.image (fun ρ ↦ ‖ρ - s₀‖)
  obtain ⟨R, hR_Ioo, hR_notD⟩ : ∃ R ∈ Set.Ioo (2 / 5 : ℝ) (9 / 20), R ∉ (Dset : Set ℝ) :=
    ((Set.Ioo_infinite (by norm_num : (2 / 5 : ℝ) < 9 / 20)).sdiff Dset.finite_toSet).nonempty
  have hR_pos : 0 < R := by linarith [hR_Ioo.1]
  have hR_avoid : ∀ ρ ∈ Zfin, ‖ρ - s₀‖ ≠ R := fun ρ hρ hEq ↦
    hR_notD (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, hρ, hEq⟩))
  let S : Finset ℂ := Zfin.filter (fun ρ ↦ ‖ρ - s₀‖ < R)
  let U₁ : Finset ℝ := (Zfin.filter (fun ρ ↦ R < ‖ρ - s₀‖)).image (fun ρ ↦ ‖ρ - s₀‖)
  let U₂ : Finset ℝ := (S.filter (fun ρ ↦ 0 < ‖ρ - s₀‖)).image (fun ρ ↦ R ^ 2 / ‖ρ - s₀‖)
  let U : Finset ℝ := insert (9 / 20 : ℝ) (U₁ ∪ U₂)
  have hU_ne : U.Nonempty := Finset.insert_nonempty _ _
  let u_min : ℝ := U.min' hU_ne
  have hR_lt_umin : R < u_min := by
    have hu := Finset.min'_mem U hU_ne
    rcases Finset.mem_insert.mp hu with h1 | hu12
    · linarith [hR_Ioo.2]
    · rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · obtain ⟨ρ, hρ, hEq⟩ := Finset.mem_image.mp hu1
        linarith [(Finset.mem_filter.mp hρ).2]
      · obtain ⟨ρ, hρ, hEq⟩ := Finset.mem_image.mp hu2
        have hρ_pos := (Finset.mem_filter.mp hρ).2
        have hρ_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        dsimp [u_min]
        rw [← hEq, lt_div_iff₀ hρ_pos]; nlinarith
  have humin_le : u_min ≤ 9 / 20 := Finset.min'_le U _ (Finset.mem_insert_self _ _)
  set R' : ℝ := (R + u_min) / 2
  have hR_lt_R' : R < R' := by dsimp [R']; linarith
  have hR'_lt_umin : R' < u_min := by dsimp [R']; linarith
  have hR'_pos : 0 < R' := hR_pos.trans hR_lt_R'
  have hball_sub_cb : ball s₀ R' ⊆ closedBall s₀ (9 / 20) := fun z hz ↦ by
    simp only [mem_ball, mem_closedBall] at hz ⊢; linarith
  have hball_sub_pos : ball s₀ R' ⊆ {s : ℂ | 0 < s.re} := hball_sub_cb.trans hcb_sub_pos
  have hS_prod : ∀ ρ ∈ S, ‖ρ - s₀‖ * R' < R ^ 2 := by
    intro ρ hρ
    by_cases h0 : ‖ρ - s₀‖ = 0
    · rw [h0, zero_mul]; positivity
    · have hpos : 0 < ‖ρ - s₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmem : R ^ 2 / ‖ρ - s₀‖ ∈ U :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hpos⟩, rfl⟩))
      have hlt : R' < R ^ 2 / ‖ρ - s₀‖ := lt_of_lt_of_le hR'_lt_umin (Finset.min'_le U _ hmem)
      exact (lt_div_iff₀ hpos).mp hlt |> fun h ↦ by linarith
  have hS_mem_ball : ∀ ρ ∈ S, ρ ∈ ball s₀ R' := fun ρ hρ ↦ by
    simpa [mem_ball, dist_eq_norm] using ((Finset.mem_filter.mp hρ).2).trans hR_lt_R'
  have hS_ne_s0 : ∀ ρ ∈ S, ρ ≠ s₀ := by
    intro ρ hρ hEq
    subst hEq
    have hsupp := (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have hdiv0 : MeromorphicOn.divisor f {s : ℂ | 0 < s.re} s₀ = 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
        (hf_an s₀ hs0_pos) hs0_pos]
      have hord0 : analyticOrderAt f s₀ = 0 :=
        (hf_an s₀ hs0_pos).analyticOrderAt_eq_zero.mpr hfs0_ne
      simp [analyticOrderNatAt, hord0]
    exact hsupp hdiv0
  have hS_re_le : ∀ ρ ∈ S, ρ.re ≤ 1 := by
    intro ρ hρ
    by_contra hgt
    push Not at hgt
    have hρ_ne0 : ρ ≠ 0 := fun h ↦ by rw [h] at hgt; norm_num at hgt
    have hρ_ne1 : ρ ≠ 1 := fun h ↦ by rw [h] at hgt; norm_num at hgt
    have hfρ_ne : f ρ ≠ 0 := by
      dsimp [f]
      rw [dedekindZetaMulSubOne_eq_mul hρ_ne0 hρ_ne1,
        dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hgt]
      exact mul_ne_zero (sub_ne_zero.mpr hρ_ne1) (dedekindZeta_ne_zero_of_one_lt_re hgt)
    have hsupp := (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have hρ_pos : ρ ∈ {s : ℂ | 0 < s.re} := hball_sub_pos (hS_mem_ball ρ hρ)
    have hdiv0 : MeromorphicOn.divisor f {s : ℂ | 0 < s.re} ρ = 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn (hf_an ρ hρ_pos) hρ_pos]
      have hord0 : analyticOrderAt f ρ = 0 := (hf_an ρ hρ_pos).analyticOrderAt_eq_zero.mpr hfρ_ne
      simp [analyticOrderNatAt, hord0]
    exact hsupp hdiv0
  let m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  let g : ℂ → ℂ := fun s ↦ ∏ ρ ∈ S, (diskBlaschke s₀ R ρ s) ^ m ρ
  have hg_diff : DifferentiableOn ℂ g (ball s₀ R') :=
    DifferentiableOn.fun_finsetProd fun ρ hρ ↦
      (diskBlaschke_differentiableOn hR_pos (hS_prod ρ hρ)).pow (m ρ)
  have hg_an : AnalyticOnNhd ℂ g (ball s₀ R') := hg_diff.analyticOnNhd isOpen_ball
  have hf_an_ball : AnalyticOnNhd ℂ f (ball s₀ R') := hf_an.mono hball_sub_pos
  have hgs0_ne : g s₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ <| by
      rw [diskBlaschke_apply_center hR_pos]
      exact div_ne_zero (sub_ne_zero.mpr (hS_ne_s0 ρ hρ).symm)
        (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hdiv_eq : MeromorphicOn.divisor f (ball s₀ R') = MeromorphicOn.divisor g (ball s₀ R') := by
    ext z
    by_cases hz : z ∈ ball s₀ R'
    · rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an_ball.meromorphicOn (hf_an_ball z hz) hz,
        MeromorphicOn.divisor_eq_analyticOrderNatAt hg_an.meromorphicOn (hg_an z hz) hz]
      have hg_ord : analyticOrderAt g z = if z ∈ S then (m z : ENat) else 0 := by
        dsimp [g]
        rw [analyticOrderAt_finset_prod' S (fun ρ w ↦ (diskBlaschke s₀ R ρ w) ^ m ρ)
          (fun ρ hρ ↦ ((diskBlaschke_differentiableOn hR_pos (hS_prod ρ hρ)).analyticOnNhd
            isOpen_ball z hz).pow (m ρ))]
        have hterm : ∀ ρ ∈ S, analyticOrderAt (fun w ↦ (diskBlaschke s₀ R ρ w) ^ m ρ) z =
            if z = ρ then (m ρ : ENat) else 0 := fun ρ hρ ↦ by
          change analyticOrderAt (diskBlaschke s₀ R ρ ^ m ρ) z = _
          rw [analyticOrderAt_pow ((diskBlaschke_differentiableOn hR_pos
              (hS_prod ρ hρ)).analyticOnNhd isOpen_ball z hz),
            diskBlaschke_analyticOrderAt hR_pos (hS_prod ρ hρ) hz]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm]
        by_cases hzS : z ∈ S
        · rw [ite_eq_left hzS, Finset.sum_eq_single z]
          · simp
          · intro ρ _ hne; exact ite_eq_right hne.symm
          · intro h; exact (h hzS).elim
        · rw [ite_eq_right hzS, Finset.sum_eq_zero]
          intro ρ hρ; exact ite_eq_right fun (h : z = ρ) ↦ hzS (h ▸ hρ)
      have hgm : analyticOrderNatAt g z = if z ∈ S then m z else 0 := by
        simp [analyticOrderNatAt, hg_ord]; split_ifs <;> simp
      rw [hgm]
      by_cases hzS : z ∈ S
      · simp [hzS, m]
      · simp only [hzS, ↓reduceIte, Nat.cast_zero]
        have hz_notZ : z ∉ Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re}) := by
          intro hsupp
          have hzZ : z ∈ Zfin := hZ_fin.mem_toFinset.mpr ⟨hball_sub_cb hz, hsupp⟩
          have hz_neR : ‖z - s₀‖ ≠ R := hR_avoid z hzZ
          have hz_ltR' : ‖z - s₀‖ < R' := by simpa [mem_ball, dist_eq_norm] using hz
          rcases lt_or_gt_of_ne hz_neR with hlt | hgt
          · exact hzS (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
          · have hmemU : ‖z - s₀‖ ∈ U :=
              Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzZ, hgt⟩, rfl⟩))
            linarith [Finset.min'_le U _ hmemU]
        have hdiv0 : MeromorphicOn.divisor f {s : ℂ | 0 < s.re} z = 0 :=
          Function.notMem_support.mp hz_notZ
        rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
          (hf_an z (hball_sub_pos hz)) (hball_sub_pos hz)] at hdiv0
        exact_mod_cast hdiv0
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  have hball_sc : IsSimplyConnected (ball s₀ R') := by
    let _ : ContractibleSpace (ball s₀ R') :=
      ((convex_ball s₀ R').starConvex (mem_ball_self hR'_pos)).contractibleSpace
        ⟨s₀, mem_ball_self hR'_pos⟩
    exact SimplyConnectedSpace.ofContractible (ball s₀ R')
  obtain ⟨L, hL_diff, hf_fac⟩ :=
    TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      hball_sc
      isOpen_ball hf_an_ball hg_an ⟨s₀, mem_ball_self hR'_pos, hfs0_ne⟩
      ⟨s₀, mem_ball_self hR'_pos, hgs0_ne⟩ hdiv_eq
  have hcbR_sub : closedBall s₀ R ⊆ ball s₀ R' := closedBall_subset_ball hR_lt_R'
  have hexpL_diffCont : DiffContOnCl ℂ (fun s ↦ Complex.exp (L s)) (ball s₀ R) := by
    have hdiff : DifferentiableOn ℂ (fun s ↦ Complex.exp (L s)) (closedBall s₀ R) :=
      fun s hs ↦ ((hL_diff.differentiableAt (isOpen_ball.mem_nhds (hcbR_sub hs))).cexp).differentiableWithinAt
    refine ⟨hdiff.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball s₀ hR_pos.ne']; exact hdiff.continuousOn
  have hexpL_le_B : ∀ s ∈ closedBall s₀ R, ‖Complex.exp (L s)‖ ≤ B := by
    intro s hs
    have hs_cl : s ∈ closure (ball s₀ R) := by rwa [closure_ball s₀ hR_pos.ne']
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hexpL_diffCont ?_ hs_cl
    intro z hz
    have hz_sph : z ∈ sphere s₀ R := frontier_ball_subset_sphere hz
    have hz_cb : z ∈ closedBall s₀ R := sphere_subset_closedBall hz_sph
    have hgz_norm : ‖g z‖ = 1 := by
      dsimp [g]; rw [norm_prod]
      refine Finset.prod_eq_one fun ρ hρ ↦ ?_
      rw [norm_pow, diskBlaschke_norm_eq_one_on_sphere hR_pos (Finset.mem_filter.mp hρ).2 hz_sph,
        one_pow]
    have hfz : f z = g z * Complex.exp (L z) := hf_fac (hcbR_sub hz_cb)
    calc ‖Complex.exp (L z)‖ = ‖g z‖ * ‖Complex.exp (L z)‖ := by rw [hgz_norm, one_mul]
      _ = ‖f z‖ := by rw [← norm_mul, ← hfz]
      _ ≤ B := hB z (hball_sub_cb (hcbR_sub hz_cb))
  have hgs0_norm_le : ‖g s₀‖ ≤ 1 := by
    dsimp [g]; rw [norm_prod]
    calc ∏ ρ ∈ S, ‖diskBlaschke s₀ R ρ s₀ ^ m ρ‖
        ≤ ∏ _ρ ∈ S, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ by
          rw [norm_pow, diskBlaschke_apply_center hR_pos, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hR_pos.le]
          have hle1 : ‖s₀ - ρ‖ / R ≤ 1 := by
            rw [div_le_one hR_pos, norm_sub_rev]; exact (Finset.mem_filter.mp hρ).2.le
          exact pow_le_one₀ (by positivity) hle1
      _ = 1 := Finset.prod_const_one
  have hLs0_lower : Real.log lb ≤ (L s₀).re := by
    refine (Real.log_le_iff_le_exp hlb_pos).mpr ?_
    have hfac : f s₀ = g s₀ * Complex.exp (L s₀) := hf_fac (mem_ball_self hR'_pos)
    calc lb ≤ ‖f s₀‖ := hfs0_lb
      _ = ‖g s₀‖ * Real.exp (L s₀).re := by rw [hfac, norm_mul, Complex.norm_exp]
      _ ≤ 1 * Real.exp (L s₀).re := mul_le_mul_of_nonneg_right hgs0_norm_le (Real.exp_pos _).le
      _ = Real.exp (L s₀).re := one_mul _
  set M_bc : ℝ := Real.log (B / lb)
  have hM_pos : 0 < M_bc := Real.log_pos ((one_lt_div hlb_pos).mpr hlb_lt)
  let h : ℂ → ℂ := fun w ↦ L (s₀ + w) - L s₀
  have hh_diff : DifferentiableOn ℂ h (ball 0 R) := by
    intro w hw
    have hw' : s₀ + w ∈ ball s₀ R' := by
      simp only [mem_ball, dist_zero_right] at hw
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw.trans hR_lt_R'
    exact (((hL_diff.differentiableAt (isOpen_ball.mem_nhds hw')).comp w
      (differentiableAt_id.const_add s₀)).sub (differentiableAt_const _)).differentiableWithinAt
  have hh_re : Set.MapsTo h (ball 0 R) {z : ℂ | z.re ≤ M_bc} := by
    intro w hw
    have hw_cb : s₀ + w ∈ closedBall s₀ R := by
      simp only [mem_ball, dist_zero_right] at hw
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw.le
    have hL_le : (L (s₀ + w)).re ≤ Real.log B :=
      (Real.le_log_iff_exp_le hB_pos).mpr (by simpa [Complex.norm_exp] using hexpL_le_B (s₀ + w) hw_cb)
    change (L (s₀ + w) - L s₀).re ≤ M_bc
    rw [Complex.sub_re, show M_bc = Real.log B - Real.log lb from Real.log_div hB_pos.ne' hlb_pos.ne']
    linarith
  have hh_sphere : ∀ w ∈ sphere (0 : ℂ) (R / 2), ‖h w‖ ≤ 2 * M_bc := by
    intro w hw
    have hwnorm : ‖w‖ = R / 2 := by simpa [mem_sphere, dist_zero_right] using hw
    have hw_ball : w ∈ ball (0 : ℂ) R := by simp only [mem_ball, dist_zero_right, hwnorm]; linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hh_diff hh_re hR_pos hw_ball (by simp [h])
    rw [hwnorm] at hbc
    have halg : 2 * M_bc * (R / 2) / (R - R / 2) = 2 * M_bc := by field_simp [hR_pos.ne']; ring
    rwa [halg] at hbc
  have hh_diffCont : DiffContOnCl ℂ h (ball 0 (R / 2)) := by
    have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
    refine ⟨hh_diff.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball (0 : ℂ) (by linarith)]; exact (hh_diff.mono hsub).continuousOn
  have hderiv_h_eq : deriv h 0 = deriv L s₀ := by
    have hdL : HasDerivAt L (deriv L s₀) (s₀ + 0) := by
      simpa [add_zero] using
        (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))).hasDerivAt
    have hdh : HasDerivAt h (deriv L s₀) 0 := by
      simpa [h, mul_one] using
        (hdL.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add s₀)).sub_const (L s₀)
    exact hdh.deriv
  have hderivL_norm : ‖deriv L s₀‖ ≤ 10 * M_bc := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R / 2)
      hh_diffCont hh_sphere
    rw [hderiv_h_eq] at h1
    calc ‖deriv L s₀‖ ≤ 2 * M_bc / (R / 2) := h1
      _ = 4 * M_bc / R := by ring
      _ ≤ 4 * M_bc / (2 / 5) := div_le_div_of_nonneg_left (by linarith) (by norm_num) hR_Ioo.1.le
      _ = 10 * M_bc := by ring
  have hlogDeriv_id :
      ∑ ρ ∈ S, (m ρ : ℝ) * (logDeriv (diskBlaschke s₀ R ρ) s₀).re =
        (logDeriv f s₀).re - (deriv L s₀).re := by
    have hf_ev : f =ᶠ[𝓝 s₀] g * fun s ↦ Complex.exp (L s) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR'_pos)) hf_fac
    have hld1 : logDeriv f s₀ = logDeriv g s₀ + deriv L s₀ := by
      have h0 : logDeriv f s₀ = logDeriv (g * fun s ↦ Complex.exp (L s)) s₀ := by
        rw [logDeriv_apply, logDeriv_apply, hf_ev.deriv_eq, hf_ev.eq_of_nhds]
      have hd_exp : DifferentiableAt ℂ (fun s ↦ Complex.exp (L s)) s₀ :=
        (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))).cexp
      rw [h0, logDeriv_mul (f := g) (g := fun s ↦ Complex.exp (L s)) s₀ hgs0_ne
        (Complex.exp_ne_zero _)
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))) hd_exp]
      congr 1
      have hd := (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'_pos))).hasDerivAt.cexp
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hld_g : logDeriv g s₀ = ∑ ρ ∈ S, (m ρ : ℂ) * logDeriv (diskBlaschke s₀ R ρ) s₀ := by
      refine logDeriv_finset_prod_pow' S (fun ρ ↦ diskBlaschke s₀ R ρ) m fun ρ hρ ↦ ?_
      refine ⟨(diskBlaschke_differentiableOn hR_pos (hS_prod ρ hρ)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hR'_pos)), ?_⟩
      rw [diskBlaschke_apply_center hR_pos]
      exact div_ne_zero (sub_ne_zero.mpr (hS_ne_s0 ρ hρ).symm)
        (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    have hre := congrArg Complex.re hld1
    rw [hld_g, Complex.add_re, Complex.re_sum] at hre
    have hterm : ∀ ρ ∈ S, ((m ρ : ℂ) * logDeriv (diskBlaschke s₀ R ρ) s₀).re =
        (m ρ : ℝ) * (logDeriv (diskBlaschke s₀ R ρ) s₀).re := fun ρ _ ↦ by
      rw [show (m ρ : ℂ) = (((m ρ : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl hterm] at hre; linarith
  have hterm_nonneg : ∀ ρ ∈ S, 0 ≤ (m ρ : ℝ) * (logDeriv (diskBlaschke s₀ R ρ) s₀).re := by
    intro ρ hρ
    rw [diskBlaschke_logDeriv_center_re hR_pos (hS_ne_s0 ρ hρ)]
    have hre_pos : 0 < (s₀ - ρ).re := by
      rw [Complex.sub_re, hs0_re]; linarith [hS_re_le ρ hρ]
    have hnorm_lt : ‖s₀ - ρ‖ < R := by rw [norm_sub_rev]; exact (Finset.mem_filter.mp hρ).2
    have hnorm_pos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne_s0 ρ hρ).symm)
    have hinv_pos : 0 < 1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2 := by
      have h1 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith : ‖s₀ - ρ‖ ^ 2 < R ^ 2)
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) (mul_pos hre_pos hinv_pos).le
  have hZ_sub_S : Z_sub ⊆ S := by
    intro ρ hρ
    obtain ⟨hfρ, hdist⟩ := hZ_sub ρ hρ
    have hlt_R : ‖ρ - s₀‖ < R := lt_of_le_of_lt hdist (by linarith [hR_Ioo.1])
    have hcb : ρ ∈ closedBall s₀ (9 / 20) := by
      simp only [mem_closedBall, dist_eq_norm]; linarith [hR_Ioo.2]
    have hρ_pos : ρ ∈ {s : ℂ | 0 < s.re} := hcb_sub_pos hcb
    have hρ_an : AnalyticAt ℂ f ρ := hf_an ρ hρ_pos
    have hord_ne_top : analyticOrderAt f ρ ≠ ⊤ :=
      hf_an.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected
        hs0_pos hρ_pos
        (by rw [(hf_an s₀ hs0_pos).analyticOrderAt_eq_zero.mpr hfs0_ne]; exact ENat.natCast_ne_top 0)
    have hm_pos : 1 ≤ m ρ := by
      dsimp [m]
      rcases Nat.eq_zero_or_pos (analyticOrderNatAt f ρ) with h0 | hpos
      · exfalso
        have : analyticOrderAt f ρ = 0 := by
          rw [← Nat.cast_analyticOrderNatAt hord_ne_top, h0]; rfl
        exact (hρ_an.analyticOrderAt_eq_zero.mp this) hfρ
      · exact hpos
    have hsupp : ρ ∈ Function.support (MeromorphicOn.divisor f {s : ℂ | 0 < s.re}) := by
      rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
        hρ_an hρ_pos]
      exact Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)
    exact Finset.mem_filter.mpr ⟨hZ_fin.mem_toFinset.mpr ⟨hcb, hsupp⟩, hlt_R⟩
  have hZ_term_le : ∀ ρ ∈ Z_sub,
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 25 / 4) ≤
        (m ρ : ℝ) * (logDeriv (diskBlaschke s₀ R ρ) s₀).re := by
    intro ρ hρ
    have hρS := hZ_sub_S hρ
    obtain ⟨hfρ, hdist⟩ := hZ_sub ρ hρ
    have hρ_pos : ρ ∈ {s : ℂ | 0 < s.re} := hball_sub_pos (hS_mem_ball ρ hρS)
    have hρ_an : AnalyticAt ℂ f ρ := hf_an ρ hρ_pos
    have hord_ne_top : analyticOrderAt f ρ ≠ ⊤ :=
      hf_an.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected
        hs0_pos hρ_pos
        (by rw [(hf_an s₀ hs0_pos).analyticOrderAt_eq_zero.mpr hfs0_ne]; exact ENat.natCast_ne_top 0)
    have hm1 : (1 : ℝ) ≤ (m ρ : ℝ) := by
      have hm_pos : 1 ≤ m ρ := by
        dsimp [m]
        rcases Nat.eq_zero_or_pos (analyticOrderNatAt f ρ) with h0 | hpos
        · exfalso
          have : analyticOrderAt f ρ = 0 := by
            rw [← Nat.cast_analyticOrderNatAt hord_ne_top, h0]; rfl
          exact (hρ_an.analyticOrderAt_eq_zero.mp this) hfρ
        · exact hpos
      exact_mod_cast hm_pos
    rw [diskBlaschke_logDeriv_center_re hR_pos (hS_ne_s0 ρ hρS)]
    have hre_pos : 0 < (s₀ - ρ).re := by
      rw [Complex.sub_re, hs0_re]; linarith [hS_re_le ρ hρS]
    have hRsq : 1 / R ^ 2 ≤ 25 / 4 := by
      rw [one_div_le (by positivity) (by norm_num)]
      have : (4 / 25 : ℝ) ≤ R ^ 2 := by nlinarith [hR_Ioo.1]
      norm_num; linarith
    have hnorm_pos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne_s0 ρ hρS).symm)
    have hnorm_le : ‖s₀ - ρ‖ ≤ 1 / 5 := by rwa [norm_sub_rev]
    have hinv_ge : 25 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
      rw [le_one_div (by norm_num) (by positivity)]
      nlinarith
    have h1 : (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 25 / 4) ≤
        (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hre_pos.le
    calc (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 25 / 4)
        ≤ 1 * ((s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)) := by rw [one_mul]; exact h1
      _ ≤ (m ρ : ℝ) * ((s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)) :=
          mul_le_mul_of_nonneg_right hm1 (mul_nonneg hre_pos.le (by linarith))
  have hre_L : -(deriv L s₀).re ≤ 10 * M_bc :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hderivL_norm)
  calc ∑ ρ ∈ Z_sub, (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 25 / 4)
      ≤ ∑ ρ ∈ Z_sub, (m ρ : ℝ) * (logDeriv (diskBlaschke s₀ R ρ) s₀).re :=
        Finset.sum_le_sum hZ_term_le
    _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) * (logDeriv (diskBlaschke s₀ R ρ) s₀).re :=
        Finset.sum_le_sum_of_subset_of_nonneg hZ_sub_S fun ρ hρ _ ↦ hterm_nonneg ρ hρ
    _ = (logDeriv f s₀).re - (deriv L s₀).re := hlogDeriv_id
    _ ≤ (logDeriv f s₀).re + 10 * M_bc := by linarith

private lemma logDeriv_dedekindZetaMulSubOne_eq_add (M : Type*) [Field M] [NumberField M]
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (dedekindZetaMulSubOne M) s = (s - 1)⁻¹ + logDeriv (dedekindZeta M) s := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : dedekindZetaMulSubOne M =ᶠ[𝓝 s] (fun z : ℂ ↦ z - 1) * dedekindZeta M := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz; norm_num at hz
    rw [Pi.mul_apply, dedekindZetaMulSubOne_eq_mul hz0 hz1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hζ_diff : DifferentiableAt ℂ (dedekindZeta M) s :=
    (analyticOnNhd_dedekindZeta M s hs).differentiableAt
  have hζ_ne : dedekindZeta M s ≠ 0 := dedekindZeta_ne_zero_of_one_lt_re hs
  have h1 : logDeriv (dedekindZetaMulSubOne M) s =
      logDeriv ((fun z : ℂ ↦ z - 1) * dedekindZeta M) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [h1, logDeriv_mul (f := fun z : ℂ ↦ z - 1) (g := dedekindZeta M) s
    (sub_ne_zero.mpr hs1) hζ_ne (differentiableAt_id.sub (differentiableAt_const 1)) hζ_diff]
  have hd : deriv (fun z : ℂ ↦ z - (1 : ℂ)) s = 1 := by simp
  rw [logDeriv_apply, hd, one_div]

private lemma threeFourOne_re_neg_logDeriv_dedekindZeta_nonneg
    (M : Type*) [Field M] [NumberField M] {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    0 ≤ 3 * (-logDeriv (dedekindZeta M) ((1 + α : ℝ) : ℂ)).re +
      4 * (-logDeriv (dedekindZeta M) (((1 + α : ℝ) : ℂ) + (γ : ℂ) * I)).re +
      (-logDeriv (dedekindZeta M) (((1 + α : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re := by
  let a : ℕ → ℂ := fun n ↦ (primeVonMangoldtCoeff M Set.univ n : ℂ)
  set s₀ : ℂ := ((1 + α : ℝ) : ℂ)
  set s₁ : ℂ := ((1 + α : ℝ) : ℂ) + (γ : ℂ) * I
  set s₂ : ℂ := ((1 + α : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I
  have h0 : 1 < s₀.re := by simp [s₀]; linarith
  have h1 : 1 < s₁.re := by simp [s₁]; linarith
  have h2 : 1 < s₂.re := by simp [s₂]; linarith
  have hs0 : HasSum (LSeries.term a s₀) (-logDeriv (dedekindZeta M) s₀) := by
    have h := LSeriesHasSum_primeVonMangoldtCoeff_univ (K := M) h0
    unfold LSeriesHasSum at h
    simpa [a, logDeriv_apply, neg_div] using h
  have hs1 : HasSum (LSeries.term a s₁) (-logDeriv (dedekindZeta M) s₁) := by
    have h := LSeriesHasSum_primeVonMangoldtCoeff_univ (K := M) h1
    unfold LSeriesHasSum at h
    simpa [a, logDeriv_apply, neg_div] using h
  have hs2 : HasSum (LSeries.term a s₂) (-logDeriv (dedekindZeta M) s₂) := by
    have h := LSeriesHasSum_primeVonMangoldtCoeff_univ (K := M) h2
    unfold LSeriesHasSum at h
    simpa [a, logDeriv_apply, neg_div] using h
  have hsum := Complex.hasSum_re (((hs0.mul_left (3 : ℂ)).add (hs1.mul_left (4 : ℂ))).add hs2)
  have hre_comb :
      ((3 : ℂ) * -logDeriv (dedekindZeta M) s₀ +
        (4 : ℂ) * -logDeriv (dedekindZeta M) s₁ +
        -logDeriv (dedekindZeta M) s₂).re =
      3 * (-logDeriv (dedekindZeta M) s₀).re +
        4 * (-logDeriv (dedekindZeta M) s₁).re +
        (-logDeriv (dedekindZeta M) s₂).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [← hre_comb]
  refine hsum.nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm_re : ∀ t : ℝ,
        (LSeries.term a (((1 + α : ℝ) : ℂ) + (t : ℂ) * I) n).re =
          primeVonMangoldtCoeff M Set.univ n * (n : ℝ) ^ (-(1 + α)) *
            Real.cos (t * Real.log (n : ℝ)) := by
      intro t
      rw [LSeries.term_of_ne_zero hn]
      dsimp [a]
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le]
      have hexp_arg : (Real.log (n : ℝ) : ℂ) * -(((1 + α : ℝ) : ℂ) + (t : ℂ) * I) =
          ((-(1 + α) * Real.log (n : ℝ) : ℝ) : ℂ) + ((-t * Real.log (n : ℝ) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hexp_arg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      have hrpow : Real.exp (-(1 + α) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(1 + α)) := by
        rw [Real.rpow_def_of_pos hn_pos]; ring_nf
      rw [hrpow, show -t * Real.log (n : ℝ) = -(t * Real.log (n : ℝ)) by ring, Real.cos_neg]
      ring
    have ht0 := hterm_re 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at ht0
    have ht1 := hterm_re γ
    have ht2 := hterm_re (2 * γ)
    change ((3 : ℂ) * LSeries.term a s₀ n + (4 : ℂ) * LSeries.term a s₁ n +
      LSeries.term a s₂ n).re ≥ 0
    have hcomb_n :
        ((3 : ℂ) * LSeries.term a s₀ n + (4 : ℂ) * LSeries.term a s₁ n +
          LSeries.term a s₂ n).re =
        3 * (LSeries.term a s₀ n).re + 4 * (LSeries.term a s₁ n).re +
          (LSeries.term a s₂ n).re := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hcomb_n, ht0, ht1, ht2, Real.cos_zero]
    set c : ℝ := primeVonMangoldtCoeff M Set.univ n * (n : ℝ) ^ (-(1 + α))
    have hc_nn : 0 ≤ c :=
      mul_nonneg (primeVonMangoldtCoeff_nonneg _ _) (Real.rpow_nonneg hn_pos.le _)
    set θ : ℝ := γ * Real.log (n : ℝ)
    have h2θ : 2 * γ * Real.log (n : ℝ) = 2 * θ := by dsimp [θ]; ring
    rw [h2θ]
    have htrig : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
      nlinarith [Real.cos_two_mul θ, sq_nonneg (1 + Real.cos θ)]
    have hfact : 3 * (c * 1) + 4 * (c * Real.cos θ) + c * Real.cos (2 * θ) =
        c * (3 + 4 * Real.cos θ + Real.cos (2 * θ)) := by ring
    change 0 ≤ 3 * (c * 1) + 4 * (c * Real.cos θ) + c * Real.cos (2 * θ)
    rw [hfact]
    exact mul_nonneg hc_nn htrig

private lemma dedekindZetaMulSubOne_ne_zero_of_one_le_re (M : Type*) [Field M] [NumberField M]
    {s : ℂ} (hs : 1 ≤ s.re) : dedekindZetaMulSubOne M s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [dedekindZetaMulSubOne_one]
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero M)
  · have hs0_re : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs0_re; norm_num at hs0_re
    rw [dedekindZetaMulSubOne_eq_mul hs0 hs1]
    refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
    rw [ne_eq, ← NumberField.dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero hs0_re hs1]
    exact NumberField.dedekindXi_ne_zero_of_one_le_re hs

private lemma dedekindZetaMulSubOne_conj_eq_zero (M : Type*) [Field M] [NumberField M]
    {s : ℂ} (hs_pos : 0 < s.re) (hz : dedekindZetaMulSubOne M s = 0) :
    dedekindZetaMulSubOne M (conj s) = 0 := by
  have hs1 : s ≠ 1 := fun h ↦ dedekindZetaMulSubOne_ne_zero_of_one_le_re M (by rw [h]; norm_num) hz
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs_pos; norm_num at hs_pos
  have hcs_pos : 0 < (conj s).re := by simpa using hs_pos
  have hcs0 : conj s ≠ 0 := fun h ↦ hs0 (by simpa using congrArg conj h)
  have hcs1 : conj s ≠ 1 := fun h ↦ hs1 (by simpa using congrArg conj h)
  rw [dedekindZetaMulSubOne_eq_mul hs0 hs1] at hz
  have hζ0 : dedekindZetaCont M s = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs1)
  have hxi0 : NumberField.dedekindXi M s = 0 :=
    (NumberField.dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero hs_pos hs1).mpr hζ0
  have hxi_conj : NumberField.dedekindXi M (conj s) = 0 := by
    rw [NumberField.dedekindXi_conj, hxi0, map_zero]
  have hζ_conj : dedekindZetaCont M (conj s) = 0 :=
    (NumberField.dedekindXi_eq_zero_iff_dedekindZetaCont_eq_zero hcs_pos hcs1).mp hxi_conj
  rw [dedekindZetaMulSubOne_eq_mul hcs0 hcs1, hζ_conj, mul_zero]

private lemma re_logDeriv_dedekindZetaMulSubOne_real_le (M : Type*) [Field M] [NumberField M]
    {α : ℝ} (hα : 0 < α) :
    (logDeriv (dedekindZetaMulSubOne M) ((1 + α : ℝ) : ℂ)).re ≤ 1 / α := by
  have hs : 1 < ((1 + α : ℝ) : ℂ).re := by simp; linarith
  rw [logDeriv_dedekindZetaMulSubOne_eq_add M hs, Complex.add_re]
  have hinv : ((((1 + α : ℝ) : ℂ) - 1)⁻¹).re = 1 / α := by
    rw [show ((1 + α : ℝ) : ℂ) - 1 = (α : ℂ) by push_cast; ring,
      show (α : ℂ)⁻¹ = ((α⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, one_div]
  have h341 := threeFourOne_re_neg_logDeriv_dedekindZeta_nonneg M hα 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at h341
  have hneg_re : 0 ≤ (-logDeriv (dedekindZeta M) ((1 + α : ℝ) : ℂ)).re := by linarith
  rw [Complex.neg_re] at hneg_re
  linarith

private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hsq : y = Real.sqrt y ^ (2 : ℕ) := (Real.sq_sqrt hy.le).symm
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  calc Real.log y = Real.log (Real.sqrt y ^ (2 : ℕ)) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt y) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt y - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) (by norm_num)
    _ ≤ 2 * Real.sqrt y := by linarith

private lemma strip_disk_upper_and_log_bound
    {d : ℕ} {C_strip : ℝ} (hC_strip : 1 ≤ C_strip)
    (M : Type*) [Field M] [NumberField M] (hfin : Module.finrank ℚ M = d)
    (hstrip : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖dedekindZetaMulSubOne M s‖ ≤
        C_strip * ((NumberField.discr M).natAbs : ℝ) ^ (3 : ℕ) *
          (|s.im| + 6) ^ (3 * d + 2))
    {T α t₀ : ℝ} (hT : 2 ≤ T) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 8)
    (ht₀ : |t₀| ≤ 2 * T + 4) :
    let D : ℝ := ((NumberField.discr M).natAbs : ℝ)
    let L_H : ℝ := Real.log (D * (T + 20))
    let B_top : ℝ := C_strip * (2 : ℝ) ^ (3 * d + 2) * (D * (T + 20)) ^ (3 * d + 5)
    let lb : ℝ := (α / 2) ^ (d + 1)
    3 ≤ L_H ∧ 0 < lb ∧ lb < B_top ∧
      lb ≤ ‖dedekindZetaMulSubOne M (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I)‖ ∧
      (∀ w ∈ closedBall (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I) (9 / 20),
        ‖dedekindZetaMulSubOne M w‖ ≤ B_top) ∧
      Real.log (B_top / lb) ≤
        (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H +
          ((d : ℝ) + 1) * Real.log (2 / α) := by
  intro D L_H B_top lb
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  have hDT_ge22 : 22 ≤ D * (T + 20) := by nlinarith
  have hLH_ge3 : 3 ≤ L_H := by
    dsimp [L_H]
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 < (28 / 10 : ℝ) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    norm_num at he3; linarith
  have hlb_pos : 0 < lb := by dsimp [lb]; positivity
  have hlb_lt1 : lb < 1 := by
    dsimp [lb]
    exact pow_lt_one₀ (by positivity) (by linarith) (by omega)
  have hB_ge1 : 1 ≤ B_top := by
    dsimp [B_top]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * d + 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (D * (T + 20)) ^ (3 * d + 5) := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC_strip h1) h2
  have hlb_lt_B : lb < B_top := hlb_lt1.trans_le hB_ge1
  have hlb_s0 : lb ≤ ‖dedekindZetaMulSubOne M (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I)‖ :=
    norm_dedekindZetaMulSubOne_threeFourOne_ge M hfin hα_pos (by linarith) t₀
  have hdisk : ∀ w ∈ closedBall (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I) (9 / 20),
      ‖dedekindZetaMulSubOne M w‖ ≤ B_top := by
    intro w hw
    simp only [mem_closedBall, dist_eq_norm] at hw
    set s₀ : ℂ := ((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I
    have hs0_re : s₀.re = 1 + α := by simp [s₀]
    have hs0_im : s₀.im = t₀ := by simp [s₀]
    have hw_re_diff : |w.re - (1 + α)| ≤ 9 / 20 := by
      calc |w.re - (1 + α)| = |(w - s₀).re| := by simp [hs0_re]
        _ ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ 9 / 20 := hw
    have hw_im_diff : |w.im - t₀| ≤ 9 / 20 := by
      calc |w.im - t₀| = |(w - s₀).im| := by simp [hs0_im]
        _ ≤ ‖w - s₀‖ := Complex.abs_im_le_norm _
        _ ≤ 9 / 20 := hw
    have hw_lo : 1 / 2 ≤ w.re := by linarith [(abs_le.mp hw_re_diff).1]
    have hw_hi : w.re ≤ 2 := by linarith [(abs_le.mp hw_re_diff).2]
    have hw_im : |w.im| + 6 ≤ 2 * (T + 20) := by
      have : |w.im| ≤ |t₀| + 9 / 20 := by
        calc |w.im| = |(w.im - t₀) + t₀| := by ring_nf
          _ ≤ |w.im - t₀| + |t₀| := abs_add_le _ _
          _ ≤ 9 / 20 + |t₀| := by linarith
          _ = |t₀| + 9 / 20 := by ring
      linarith
    have h1 := hstrip w hw_lo hw_hi
    have hpow_im : (|w.im| + 6) ^ (3 * d + 2) ≤
        (2 : ℝ) ^ (3 * d + 2) * (T + 20) ^ (3 * d + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hw_im _
    have hDT_pow : D ^ (3 : ℕ) * (T + 20) ^ (3 * d + 2) ≤ (D * (T + 20)) ^ (3 * d + 5) := by
      rw [mul_pow]
      have hD_pow : D ^ (3 : ℕ) ≤ D ^ (3 * d + 5) := pow_le_pow_right₀ hD1 (by omega)
      have hT_pow : (T + 20) ^ (3 * d + 2) ≤ (T + 20) ^ (3 * d + 5) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact mul_le_mul hD_pow hT_pow (by positivity) (by positivity)
    calc ‖dedekindZetaMulSubOne M w‖
        ≤ C_strip * D ^ (3 : ℕ) * (|w.im| + 6) ^ (3 * d + 2) := h1
      _ ≤ C_strip * D ^ (3 : ℕ) * ((2 : ℝ) ^ (3 * d + 2) * (T + 20) ^ (3 * d + 2)) :=
          mul_le_mul_of_nonneg_left hpow_im (by positivity)
      _ = C_strip * (2 : ℝ) ^ (3 * d + 2) * (D ^ (3 : ℕ) * (T + 20) ^ (3 * d + 2)) := by ring
      _ ≤ B_top := mul_le_mul_of_nonneg_left hDT_pow (by positivity)
  have hlog_bound :
      Real.log (B_top / lb) ≤
        (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H + ((d : ℝ) + 1) * Real.log (2 / α) := by
    have hB_pos : 0 < B_top := by linarith
    rw [Real.log_div hB_pos.ne' hlb_pos.ne']
    have hlogB : Real.log B_top ≤ (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H := by
      dsimp [B_top]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      have hlogC_nn : 0 ≤ Real.log C_strip := Real.log_nonneg hC_strip
      have h1 : Real.log C_strip + ((3 * d + 2 : ℕ) : ℝ) * Real.log 2 ≤
          (Real.log C_strip + (3 * (d : ℝ) + 2)) * L_H := by
        have hstep : Real.log C_strip + ((3 * d + 2 : ℕ) : ℝ) * Real.log 2 ≤
            (Real.log C_strip + (3 * (d : ℝ) + 2)) * 1 := by
          push_cast; nlinarith
        exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change Real.log C_strip + ((3 * d + 2 : ℕ) : ℝ) * Real.log 2 +
        ((3 * d + 5 : ℕ) : ℝ) * L_H ≤ _
      push_cast at h1 ⊢
      linarith
    have hlog_lb : -Real.log lb = ((d : ℝ) + 1) * Real.log (2 / α) := by
      dsimp [lb]
      rw [Real.log_pow]
      have hinv : -Real.log (α / 2) = Real.log (2 / α) := by
        rw [← Real.log_inv, inv_div]
      push_cast
      linear_combination ((d : ℝ) + 1) * hinv
    linarith
  exact ⟨hLH_ge3, hlb_pos, hlb_lt_B, hlb_s0, hdisk, hlog_bound⟩

end OddPrimeAnalytic

end JSP000813
