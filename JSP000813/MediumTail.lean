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
import all JSP000813.MediumTailCore
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroPerron
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi

/-!
# Medium-Window Nonresidue Tail Bound for JSP-000813 (Erdős Problem #980)

Completes the uniform medium-window nonresidue tail bound
`JSP000813.exists_medium_nonresidue_tail_le` (`Y < n_ℓ(p) ≤ (log x)^4`) for every prime `ℓ`:

1. Classical zero-free region `exists_zeroFree_dedekindZetaMulSubOne` and Borel–Carathéodory
   logarithmic-derivative bound `exists_zeroFree_and_logDeriv_bound` for `(s - 1) ζ_M(s)`.
2. Effective Cesàro-1 Prime Ideal Theorem (`exists_primePsi_sub_self_le`) and Abel summation
   prime-sum cancellation (`exists_kummer_prime_sum_le`) for Kummer extensions `K(u^{1/ℓ})` over
   `K = ℚ(ζ_ℓ)`.
3. Odd-prime fourth-moment single-scale bad-prime bound `exists_single_scale_bound_odd`, combined
   with `exists_single_scale_bound_two` and `exists_medium_nonresidue_tail_le_of_single_scale`.
-/

open Filter Asymptotics Finset Real
open scoped Topology BigOperators NumberField

namespace JSP000813

section ZeroFreeAndLogDeriv

open Complex Metric Set Bornology TauCeti NumberField NumberField.Hecke
  NumberField.InfinitePlace NumberField.BrauerSiegel
open scoped ComplexConjugate

private theorem exists_zeroFree_dedekindZetaMulSubOne (d : ℕ) (_hd : 1 ≤ d)
    {c_real : ℝ} (hc_real : 0 < c_real) (_hc_le : c_real ≤ 1 / 8) :
    ∃ c_zf : ℝ, 0 < c_zf ∧ c_zf ≤ 1 / 16 ∧
      ∀ (M : Type*) [Field M] [NumberField M], Module.finrank ℚ M = d →
        (∀ β : ℝ,
          1 - c_real / Real.log (max 3 ((NumberField.discr M).natAbs : ℝ)) ≤ β →
          β < 1 → dedekindZetaCont M (β : ℂ) ≠ 0) →
        ∀ {T : ℝ}, 2 ≤ T →
          let r : ℝ := c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))
          ∀ s : ℂ, 1 - r ≤ s.re → |s.im| ≤ T + 2 → dedekindZetaMulSubOne M s ≠ 0 := by
  classical
  obtain ⟨C_strip, hC_strip, hstrip⟩ := exists_dedekindZetaMulSubOne_strip_bound d
  set K₀ : ℝ := Real.log C_strip + (6 * (d : ℝ) + 7) + ((d : ℝ) + 1)
  have hK₀_pos : 0 < K₀ := by
    dsimp only [K₀]; have := Real.log_nonneg hC_strip; positivity
  set u_med : ℝ := 40 * (10 * K₀ + 20 * ((d : ℝ) + 1) + 30)
  have hu_med_ge : 1200 ≤ u_med := by
    dsimp only [u_med]; linarith [hK₀_pos, Nat.cast_nonneg (α := ℝ) d]
  have hu_med_pos : 0 < u_med := by linarith only [hu_med_ge]
  set c_med : ℝ := 1 / u_med ^ (2 : ℕ)
  have hc_med_pos : 0 < c_med := by dsimp only [c_med]; positivity
  have hc_med_le : c_med ≤ 1 / 1000000 := by
    dsimp only [c_med]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith only [hu_med_ge]
  set u_zf : ℝ := max (2 / Real.sqrt c_real)
    (max (10 * u_med) (600 * (80 * K₀ + 160 * ((d : ℝ) + 1) + 30)))
  have hu_zf_ge : 12000 ≤ u_zf :=
    (by linarith only [hu_med_ge] : (12000 : ℝ) ≤ 10 * u_med).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hu_zf_pos : 0 < u_zf := by linarith only [hu_zf_ge]
  set c_zf : ℝ := 1 / u_zf ^ (2 : ℕ)
  have hc_zf_pos : 0 < c_zf := by dsimp only [c_zf]; positivity
  have hc_zf_le16 : c_zf ≤ 1 / 16 := by
    dsimp only [c_zf]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hu_zf_ge])
  have hc_zf_lt_real : c_zf < c_real := by
    have h1 : 2 / Real.sqrt c_real ≤ u_zf := le_max_left _ _
    have h2 : 4 / c_real ≤ u_zf ^ (2 : ℕ) := by
      have hsq : (2 / Real.sqrt c_real) ^ (2 : ℕ) = 4 / c_real := by
        rw [div_pow, Real.sq_sqrt hc_real.le]; norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : c_zf ≤ c_real / 4 := by
      dsimp only [c_zf]
      rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity)]
      simpa [div_div] using (show 1 / (c_real / 4) ≤ u_zf ^ (2 : ℕ) by
        rw [one_div_div]; exact h2)
    linarith only [hc_real, h3]
  have hc_zf_le_med : 100 * c_zf ≤ c_med := by
    have h1 : 10 * u_med ≤ u_zf := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 100 * u_med ^ (2 : ℕ) ≤ u_zf ^ (2 : ℕ) := by
      calc 100 * u_med ^ (2 : ℕ) = (10 * u_med) ^ (2 : ℕ) := by ring
        _ ≤ u_zf ^ (2 : ℕ) :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) hu_med_pos.le) h1 2
    dsimp only [c_zf, c_med]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h2]
  refine ⟨c_zf, hc_zf_pos, hc_zf_le16, ?_⟩
  intro M _ _ hfin hno_real T hT r ρ hρ_re hρ_im hρ_zero
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  set L_H : ℝ := Real.log (D * (T + 20))
  have hr_eq : r = c_zf / L_H := rfl
  have hLH_ge3 : 3 ≤ L_H :=
    (strip_disk_upper_and_log_bound hC_strip M hfin (hstrip M hfin) hT
      (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) (t₀ := 0) (by simp; linarith only [hT])).1
  have hLH_pos : 0 < L_H := by linarith only [hLH_ge3]
  have hρ_lt1 : ρ.re < 1 := by
    by_contra hge
    exact dedekindZetaMulSubOne_ne_zero_of_one_le_re M (not_lt.mp hge) hρ_zero
  set β : ℝ := ρ.re
  have hβ_def : β = ρ.re := rfl
  set γ : ℝ := ρ.im
  have hγ_def : γ = ρ.im := rfl
  have hρ_eq : ρ = (β : ℂ) + (γ : ℂ) * I := by apply Complex.ext <;> simp [β, γ]
  rcases eq_or_ne γ 0 with hγ0 | hγ_ne0
  · have hρ_real : ρ = (β : ℂ) := by rw [hρ_eq, hγ0]; simp
    have hmax3_le : Real.log (max 3 D) ≤ L_H := by
      dsimp only [L_H]
      refine Real.log_le_log (by positivity) ?_
      rcases max_choice 3 D with hmax | hmax <;> rw [hmax] <;> nlinarith only [hD1, hT]
    have hβ_lo : 1 - c_real / Real.log (max 3 D) ≤ β := by
      have h1 : c_zf / L_H ≤ c_real / Real.log (max 3 D) :=
        div_le_div₀ hc_real.le hc_zf_lt_real.le
          (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 D))) hmax3_le
      linarith only [hρ_re, hβ_def, hr_eq, h1]
    have hβ_pos : 0 < β := by
      have hr16 : r ≤ 1 / 16 := by
        rw [hr_eq]
        exact (div_le_self hc_zf_pos.le (by linarith only [hLH_ge3])).trans hc_zf_le16
      linarith only [hρ_re, hβ_def, hr16]
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    have hβ1 : (β : ℂ) ≠ 1 := by exact_mod_cast hρ_lt1.ne
    rw [hρ_real, dedekindZetaMulSubOne_eq_mul hβ0 hβ1] at hρ_zero
    exact hno_real β hβ_lo hρ_lt1 ((mul_eq_zero.mp hρ_zero).resolve_left (sub_ne_zero.mpr hβ1))
  set r_med : ℝ := c_med / L_H
  have hr_med_pos : 0 < r_med := div_pos hc_med_pos hLH_pos
  have hr_le_med : 100 * r ≤ r_med := by
    dsimp only [r_med]; rw [hr_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc_zf_le_med hLH_pos.le
  by_cases hγ_med : |γ| ≤ r_med
  · set α : ℝ := 4 * r_med
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hα_le : α ≤ 1 / 100000 := by
      dsimp only [α, r_med]
      have : c_med / L_H ≤ c_med := div_le_self hc_med_pos.le (by linarith only [hLH_ge3])
      linarith only [this, hc_med_le]
    obtain ⟨_, hlb_pos, hlb_lt_B, hlb_s0, hdisk, hlog_bd⟩ :=
      strip_disk_upper_and_log_bound hC_strip M hfin (hstrip M hfin) hT hα_pos
        (by linarith only [hα_le]) (t₀ := 0) (by simp; linarith only [hT])
    set s₀ : ℂ := ((1 + α : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
    have hs₀_eq : s₀ = ((1 + α : ℝ) : ℂ) := by simp [s₀]
    have hρ_pos : 0 < ρ.re := by
      have hrm : r_med ≤ c_med := div_le_self hc_med_pos.le (by linarith only [hLH_ge3])
      linarith only [hρ_re, hβ_def, hr_le_med, hrm, hc_med_le]
    have hcρ_zero : dedekindZetaMulSubOne M (conj ρ) = 0 :=
      dedekindZetaMulSubOne_conj_eq_zero M hρ_pos hρ_zero
    have hρ_ne_cρ : ρ ≠ conj ρ := fun heq ↦ hγ_ne0 <| by
      have := congrArg Complex.im heq
      simp at this; linarith only [this, hγ_def]
    set a : ℝ := 1 + α - β
    have ha_lo : 4 * r_med < a := by dsimp only [a, α]; linarith only [hρ_lt1, hβ_def]
    have ha_hi : a ≤ 5 * r_med := by
      dsimp only [a, α]; linarith only [hρ_re, hβ_def, hr_le_med, hr_med_pos]
    have hdist_sq : ‖s₀ - ρ‖ ^ (2 : ℕ) ≤ 26 * r_med ^ (2 : ℕ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (s₀ - ρ).re = a := by simp [hs₀_eq, β, a]
      have him : (s₀ - ρ).im = -γ := by simp [hs₀_eq, γ]
      rw [hre, him]
      have hγ_sq : (-γ) * (-γ) ≤ r_med ^ (2 : ℕ) := by
        have : |γ| ^ (2 : ℕ) ≤ r_med ^ (2 : ℕ) := pow_le_pow_left₀ (abs_nonneg γ) hγ_med 2
        simpa [sq_abs, sq] using this
      nlinarith only [hγ_sq, ha_lo, ha_hi, hr_med_pos]
    have hdist_ρ : ‖ρ - s₀‖ ≤ 1 / 5 := by
      rw [norm_sub_rev]
      have h1 : ‖s₀ - ρ‖ ^ (2 : ℕ) ≤ (1 / 5 : ℝ) ^ (2 : ℕ) := by
        calc ‖s₀ - ρ‖ ^ (2 : ℕ) ≤ 26 * r_med ^ (2 : ℕ) := hdist_sq
          _ ≤ (1 / 5 : ℝ) ^ (2 : ℕ) := by
              have hrm : r_med ≤ 1 / 400000 := by dsimp only [α] at hα_le; linarith only [hα_le]
              nlinarith only [hrm, hr_med_pos]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) h1
    have hdist_cρ : ‖conj ρ - s₀‖ ≤ 1 / 5 := by
      have : conj ρ - s₀ = conj (ρ - s₀) := by simp [hs₀_eq]
      rw [this, Complex.norm_conj]; exact hdist_ρ
    have hbl := blaschke_disk_logDeriv_bound M hα_pos hlb_pos hlb_lt_B
      (t₀ := 0) hlb_s0 hdisk {ρ, conj ρ}
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨hρ_zero, hdist_ρ⟩
        · exact ⟨hcρ_zero, hdist_cρ⟩)
    set L_bd : ℝ := Real.log (C_strip * (2 : ℝ) ^ (3 * d + 2) *
      (D * (T + 20)) ^ (3 * d + 5) / ((α / 2) ^ (d + 1)))
    change ∑ z ∈ ({ρ, conj ρ} : Finset ℂ), (s₀ - z).re * (1 / ‖s₀ - z‖ ^ (2 : ℕ) - 25 / 4) ≤
      (logDeriv (dedekindZetaMulSubOne M) s₀).re + 10 * L_bd at hbl
    rw [Finset.sum_pair hρ_ne_cρ] at hbl
    have hcρ_norm : ‖s₀ - conj ρ‖ = ‖s₀ - ρ‖ := by
      have : s₀ - conj ρ = conj (s₀ - ρ) := by simp [hs₀_eq]
      rw [this, Complex.norm_conj]
    have hcρ_re : (s₀ - conj ρ).re = a := by simp [hs₀_eq, β, a]
    have hρ_re_diff : (s₀ - ρ).re = a := by simp [hs₀_eq, β, a]
    rw [hcρ_norm, hcρ_re, hρ_re_diff] at hbl
    have hnorm_pos : 0 < ‖s₀ - ρ‖ ^ (2 : ℕ) :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        have := congrArg Complex.re h; simp [hs₀_eq] at this
        linarith only [this, hρ_lt1, hα_pos])) 2
    have hterm_lb : (2 / 13 : ℝ) / r_med - 40 * r_med ≤
        a * (1 / ‖s₀ - ρ‖ ^ (2 : ℕ) - 25 / 4) := by
      have hinv : 1 / (26 * r_med ^ (2 : ℕ)) ≤ 1 / ‖s₀ - ρ‖ ^ (2 : ℕ) :=
        one_div_le_one_div_of_le hnorm_pos hdist_sq
      have ha_inv : a * (1 / (26 * r_med ^ (2 : ℕ))) ≤ a * (1 / ‖s₀ - ρ‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hinv (by linarith only [ha_lo, hr_med_pos])
      have h1 : a * (1 / (26 * r_med ^ (2 : ℕ))) ≥ (4 * r_med) / (26 * r_med ^ (2 : ℕ)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right ha_lo.le (by positivity)
      have h2 : (4 * r_med) / (26 * r_med ^ (2 : ℕ)) = (2 / 13 : ℝ) / r_med := by
        field_simp [hr_med_pos.ne']; norm_num
      have h3 : a * (25 / 4) ≤ 40 * r_med := by linarith only [ha_hi, hr_med_pos]
      linarith only [ha_inv, h1, h2, h3]
    have hld_ub : (logDeriv (dedekindZetaMulSubOne M) s₀).re ≤ (1 / 4 : ℝ) / r_med := by
      rw [hs₀_eq]
      have h1 := re_logDeriv_dedekindZetaMulSubOne_real_le M hα_pos
      have h2 : 1 / α = (1 / 4 : ℝ) / r_med := by dsimp only [α]; ring
      rwa [h2] at h1
    have hlog2a : Real.log (2 / α) ≤ L_H + 2 * u_med := by
      have h2a_le : 2 / α ≤ u_med ^ (2 : ℕ) * L_H := by
        have h2a : 2 / α = (u_med ^ (2 : ℕ) / 2) * L_H := by
          dsimp only [α, r_med, c_med]
          field_simp [hLH_pos.ne', hu_med_pos.ne']
          ring
        rw [h2a]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg u_med]) hLH_pos.le
      calc Real.log (2 / α)
          ≤ Real.log (u_med ^ (2 : ℕ) * L_H) :=
            Real.log_le_log (by positivity) h2a_le
        _ = Real.log (u_med ^ (2 : ℕ)) + Real.log L_H :=
            Real.log_mul (pow_pos hu_med_pos 2).ne' hLH_pos.ne'
        _ = 2 * Real.log u_med + Real.log L_H := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * u_med + L_H := by
            have h1 := Real.log_le_sub_one_of_pos hu_med_pos
            have h2 := Real.log_le_sub_one_of_pos hLH_pos
            linarith only [h1, h2]
        _ = L_H + 2 * u_med := by ring
    have h10log : 10 * L_bd ≤
        (10 * K₀ + 20 * ((d : ℝ) + 1) * u_med) * L_H := by
      have h1 : L_bd ≤ K₀ * L_H + 2 * ((d : ℝ) + 1) * u_med := by
        calc L_bd ≤ (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H +
                ((d : ℝ) + 1) * Real.log (2 / α) := hlog_bd
          _ ≤ (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H +
                ((d : ℝ) + 1) * (L_H + 2 * u_med) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hlog2a (by positivity)) _
          _ = K₀ * L_H + 2 * ((d : ℝ) + 1) * u_med := by dsimp only [K₀]; ring
      have h2 : 2 * ((d : ℝ) + 1) * u_med ≤ 2 * ((d : ℝ) + 1) * u_med * L_H :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hu_med_pos.le)
          (by linarith only [hLH_ge3])
      linarith only [h1, h2]
    have hinv_rmed : 1 / r_med = u_med ^ (2 : ℕ) * L_H := by
      dsimp only [r_med, c_med]
      field_simp [hLH_pos.ne', hu_med_pos.ne']
    have h80_rmed : 80 * r_med ≤ L_H := by
      have : r_med ≤ c_med := div_le_self hc_med_pos.le (by linarith only [hLH_ge3])
      linarith only [this, hc_med_le, hLH_ge3]
    have hcomb1 : (3 / 52 : ℝ) * (1 / r_med) - 80 * r_med ≤
        (10 * K₀ + 20 * ((d : ℝ) + 1) * u_med) * L_H := by
      have halg : 2 * ((2 / 13 : ℝ) / r_med - 40 * r_med) - (1 / 4 : ℝ) / r_med =
          (3 / 52 : ℝ) * (1 / r_med) - 80 * r_med := by ring
      linarith only [hbl, hterm_lb, hld_ub, h10log, halg]
    rw [hinv_rmed] at hcomb1
    have hcomb2 : ((3 / 52 : ℝ) * u_med ^ (2 : ℕ) - 1) * L_H ≤
        (10 * K₀ + 20 * ((d : ℝ) + 1) * u_med) * L_H := by linarith only [hcomb1, h80_rmed]
    have hcomb3 : (3 / 52 : ℝ) * u_med ^ (2 : ℕ) - 1 ≤
        10 * K₀ + 20 * ((d : ℝ) + 1) * u_med :=
      le_of_mul_le_mul_right hcomb2 hLH_pos
    have hu_def : u_med = 40 * (10 * K₀ + 20 * ((d : ℝ) + 1) + 30) := rfl
    have hu_sq_lb : 40 * (10 * K₀ + 20 * ((d : ℝ) + 1) + 30) * u_med ≤ u_med ^ (2 : ℕ) := by
      rw [sq, ← hu_def]
    have hK0_u : 10 * K₀ ≤ 10 * K₀ * u_med :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hu_med_ge])
    have hK0_nn : 0 ≤ K₀ * u_med := mul_nonneg hK₀_pos.le hu_med_pos.le
    have hd_u : 0 ≤ ((d : ℝ) + 1) * u_med := mul_nonneg (by positivity) hu_med_pos.le
    linarith only [hcomb3, hu_sq_lb, hK0_u, hK0_nn, hd_u, hu_med_ge]
  · push Not at hγ_med
    set α : ℝ := 5 * r
    have hr_pos : 0 < r := by rw [hr_eq]; positivity
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hα_le : α ≤ 1 / 100000 := by
      have : r_med ≤ c_med := div_le_self hc_med_pos.le (by linarith only [hLH_ge3])
      dsimp only [α]; linarith only [hr_le_med, this, hc_med_le]
    have h20α_lt : 20 * α < |γ| := by dsimp only [α]; linarith only [hγ_med, hr_le_med]
    set E_zf : ℝ := 10 * K₀ + 20 * ((d : ℝ) + 1) * u_zf
    have hbl_at : ∀ (t₀ : ℝ), |t₀| ≤ 2 * T + 4 →
        ∀ (Z_sub : Finset ℂ),
          (∀ z ∈ Z_sub, dedekindZetaMulSubOne M z = 0 ∧
            ‖z - (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I)‖ ≤ 1 / 5) →
          ∑ z ∈ Z_sub, ((((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I - z).re *
              (1 / ‖(((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I) - z‖ ^ (2 : ℕ) - 25 / 4)) ≤
            (logDeriv (dedekindZetaMulSubOne M) (((1 + α : ℝ) : ℂ) + (t₀ : ℂ) * I)).re +
              E_zf * L_H := by
      intro t₀ ht₀ Z_sub hZ
      obtain ⟨_, hlb_pos, hlb_lt_B, hlb_s0, hdisk, hlog_bd⟩ :=
        strip_disk_upper_and_log_bound hC_strip M hfin (hstrip M hfin) hT hα_pos
          (by linarith only [hα_le]) ht₀
      have h1 := blaschke_disk_logDeriv_bound M hα_pos hlb_pos hlb_lt_B hlb_s0 hdisk Z_sub hZ
      have hlog2a : Real.log (2 / α) ≤ L_H + 2 * u_zf := by
        have h2a_le : 2 / α ≤ u_zf ^ (2 : ℕ) * L_H := by
          have h2a : 2 / α = (2 / 5 : ℝ) * u_zf ^ (2 : ℕ) * L_H := by
            dsimp only [α]; rw [hr_eq]; dsimp only [c_zf]
            field_simp [hLH_pos.ne', hu_zf_pos.ne']
          rw [h2a]
          have : (2 / 5 : ℝ) * u_zf ^ (2 : ℕ) ≤ u_zf ^ (2 : ℕ) := by
            nlinarith only [sq_nonneg u_zf]
          exact mul_le_mul_of_nonneg_right this hLH_pos.le
        calc Real.log (2 / α)
            ≤ Real.log (u_zf ^ (2 : ℕ) * L_H) := Real.log_le_log (by positivity) h2a_le
          _ = 2 * Real.log u_zf + Real.log L_H := by
              rw [Real.log_mul (pow_pos hu_zf_pos 2).ne' hLH_pos.ne', Real.log_pow]; norm_num
          _ ≤ L_H + 2 * u_zf := by
              have h_u := Real.log_le_sub_one_of_pos hu_zf_pos
              have h_l := Real.log_le_sub_one_of_pos hLH_pos
              linarith only [h_u, h_l]
      have h10log : 10 * Real.log (C_strip * (2 : ℝ) ^ (3 * d + 2) *
            (D * (T + 20)) ^ (3 * d + 5) / ((α / 2) ^ (d + 1))) ≤ E_zf * L_H := by
        have hstep : Real.log (C_strip * (2 : ℝ) ^ (3 * d + 2) *
            (D * (T + 20)) ^ (3 * d + 5) / ((α / 2) ^ (d + 1))) ≤
            K₀ * L_H + 2 * ((d : ℝ) + 1) * u_zf := by
          calc _ ≤ (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H +
                  ((d : ℝ) + 1) * (L_H + 2 * u_zf) :=
                hlog_bd.trans (add_le_add_right
                  (mul_le_mul_of_nonneg_left hlog2a (by positivity)) _)
            _ = K₀ * L_H + 2 * ((d : ℝ) + 1) * u_zf := by dsimp only [K₀]; ring
        have h2 : 2 * ((d : ℝ) + 1) * u_zf ≤ 2 * ((d : ℝ) + 1) * u_zf * L_H :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) hu_zf_pos.le)
            (by linarith only [hLH_ge3])
        dsimp only [E_zf]; linarith only [hstep, h2]
      linarith only [h1, h10log]
    have hb1 : (-logDeriv (dedekindZeta M) ((1 + α : ℝ) : ℂ)).re ≤ 1 / α + E_zf * L_H := by
      have h0 := hbl_at 0 (by simp; linarith only [hT]) ∅ (by simp)
      simp only [Finset.sum_empty, Complex.ofReal_zero, zero_mul, add_zero] at h0
      rw [logDeriv_dedekindZetaMulSubOne_eq_add M (by simp; linarith only [hα_pos]),
        Complex.add_re] at h0
      have hinv : ((((1 + α : ℝ) : ℂ) - 1)⁻¹).re = 1 / α := by
        rw [show ((1 + α : ℝ) : ℂ) - 1 = (α : ℂ) by push_cast; ring,
          show (α : ℂ)⁻¹ = ((α⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, one_div]
      rw [hinv] at h0
      rw [Complex.neg_re]; linarith only [h0]
    have hpole_re_le : ∀ t : ℝ, 20 * α ≤ |t| →
        (((((1 + α : ℝ) : ℂ) + (t : ℂ) * I) - 1)⁻¹).re ≤ (1 / 400 : ℝ) / α := by
      intro t ht
      have hsub : (((1 + α : ℝ) : ℂ) + (t : ℂ) * I) - 1 = (α : ℂ) + (t : ℂ) * I := by
        push_cast; ring
      rw [hsub, Complex.inv_re]
      have hnsq : Complex.normSq ((α : ℂ) + (t : ℂ) * I) = α ^ (2 : ℕ) + t ^ (2 : ℕ) := by
        rw [Complex.normSq_apply]; simp; ring
      have hre : ((α : ℂ) + (t : ℂ) * I).re = α := by simp
      rw [hre, hnsq]
      have ht_sq : 400 * α ^ (2 : ℕ) ≤ α ^ (2 : ℕ) + t ^ (2 : ℕ) := by
        have h1 : (20 * α) ^ (2 : ℕ) ≤ |t| ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) ht 2
        rw [sq_abs] at h1; nlinarith only [h1, sq_nonneg α]
      calc α / (α ^ (2 : ℕ) + t ^ (2 : ℕ))
          ≤ α / (400 * α ^ (2 : ℕ)) :=
            div_le_div_of_nonneg_left hα_pos.le (by positivity) ht_sq
        _ = (1 / 400 : ℝ) / α := by field_simp [hα_pos.ne']
    set s₂ : ℂ := ((1 + α : ℝ) : ℂ) + (γ : ℂ) * I
    have hb2 : (-logDeriv (dedekindZeta M) s₂).re ≤ -(4 / 5 : ℝ) / α + 1 + E_zf * L_H := by
      set d_ρ : ℝ := 1 + α - β
      have hd_lo : α < d_ρ := by dsimp only [d_ρ]; linarith only [hρ_lt1, hβ_def]
      have hd_hi : d_ρ ≤ (6 / 5 : ℝ) * α := by dsimp only [d_ρ, α]; linarith only [hρ_re, hβ_def]
      have hd_pos : 0 < d_ρ := by linarith only [hα_pos, hd_lo]
      have hs₂_sub : s₂ - ρ = (d_ρ : ℂ) := by
        rw [hρ_eq]; dsimp only [s₂, d_ρ]; push_cast; ring
      have hdist_s₂ : ‖ρ - s₂‖ ≤ 1 / 5 := by
        rw [norm_sub_rev, hs₂_sub, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
        linarith only [hd_hi, hα_le]
      have h0 := hbl_at γ (by linarith only [hρ_im, hγ_def, hT]) {ρ} (fun z hz ↦ by
        rw [Finset.mem_singleton] at hz; subst hz; exact ⟨hρ_zero, hdist_s₂⟩)
      simp only [Finset.sum_singleton] at h0
      change (s₂ - ρ).re * (1 / ‖s₂ - ρ‖ ^ (2 : ℕ) - 25 / 4) ≤
        (logDeriv (dedekindZetaMulSubOne M) s₂).re + E_zf * L_H at h0
      rw [hs₂_sub, Complex.ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg hd_pos.le] at h0
      have hlhs : (5 / 6 : ℝ) / α - 1 ≤ d_ρ * (1 / d_ρ ^ (2 : ℕ) - 25 / 4) := by
        have h1 : d_ρ * (1 / d_ρ ^ (2 : ℕ) - 25 / 4) = 1 / d_ρ - (25 / 4) * d_ρ := by
          field_simp [hd_pos.ne']
        have h2 : (5 / 6 : ℝ) / α ≤ 1 / d_ρ := by
          have : 1 / ((6 / 5 : ℝ) * α) ≤ 1 / d_ρ := one_div_le_one_div_of_le hd_pos hd_hi
          have halg : 1 / ((6 / 5 : ℝ) * α) = (5 / 6 : ℝ) / α := by
            field_simp [hα_pos.ne']
          rwa [halg] at this
        have h3 : (25 / 4 : ℝ) * d_ρ ≤ 1 := by linarith only [hd_hi, hα_le]
        linarith only [h1, h2, h3]
      rw [logDeriv_dedekindZetaMulSubOne_eq_add M (by simp [s₂]; linarith only [hα_pos]),
        Complex.add_re] at h0
      have hp2 := hpole_re_le γ h20α_lt.le
      have hstep : (5 / 6 : ℝ) / α - (1 / 400 : ℝ) / α ≥ (4 / 5 : ℝ) / α := by
        have hdiff : (5 / 6 : ℝ) / α - (1 / 400 : ℝ) / α - (4 / 5 : ℝ) / α =
            (37 / 1200 : ℝ) / α := by ring
        have hnn : 0 ≤ (37 / 1200 : ℝ) / α := by positivity
        linarith only [hdiff, hnn]
      have hneg45 : -(4 / 5 : ℝ) / α = -((4 / 5 : ℝ) / α) := neg_div _ _
      rw [Complex.neg_re]
      dsimp only [s₂] at h0 ⊢
      linarith only [h0, hlhs, hp2, hstep, hneg45]
    set s₃ : ℂ := ((1 + α : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I
    have hb3 : (-logDeriv (dedekindZeta M) s₃).re ≤ (1 / 100 : ℝ) / α + E_zf * L_H := by
      have h0 := hbl_at (2 * γ)
        (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith only [hρ_im, hγ_def])
        ∅ (by simp)
      simp only [Finset.sum_empty] at h0
      change 0 ≤ (logDeriv (dedekindZetaMulSubOne M) s₃).re + E_zf * L_H at h0
      rw [logDeriv_dedekindZetaMulSubOne_eq_add M (by simp [s₃]; linarith only [hα_pos]),
        Complex.add_re] at h0
      have hp3 : ((s₃ - 1)⁻¹).re ≤ (1 / 100 : ℝ) / α := by
        have h20 : 20 * α ≤ |2 * γ| := by
          rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith only [h20α_lt, hα_pos]
        exact (hpole_re_le (2 * γ) h20).trans
          (div_le_div_of_nonneg_right (by norm_num) hα_pos.le)
      rw [Complex.neg_re]; linarith only [h0, hp3]
    have h341 := threeFourOne_re_neg_logDeriv_dedekindZeta_nonneg M hα_pos γ
    change 0 ≤ 3 * (-logDeriv (dedekindZeta M) ((1 + α : ℝ) : ℂ)).re +
      4 * (-logDeriv (dedekindZeta M) s₂).re +
      (-logDeriv (dedekindZeta M) s₃).re at h341
    have hcomb1 : (19 / 100 : ℝ) * (1 / α) ≤ 4 + 8 * (E_zf * L_H) := by
      have halg : 3 * (1 / α + E_zf * L_H) +
          4 * (-(4 / 5 : ℝ) / α + 1 + E_zf * L_H) +
          ((1 / 100 : ℝ) / α + E_zf * L_H) =
          -(19 / 100 : ℝ) * (1 / α) + 4 + 8 * (E_zf * L_H) := by ring
      linarith only [h341, hb1, hb2, hb3, halg]
    have hinv_α : 1 / α = (1 / 5 : ℝ) * u_zf ^ (2 : ℕ) * L_H := by
      dsimp only [α]; rw [hr_eq]; dsimp only [c_zf]
      field_simp [hLH_pos.ne', hu_zf_pos.ne']
    rw [hinv_α] at hcomb1
    have hcomb2 : (19 / 500 : ℝ) * u_zf ^ (2 : ℕ) * L_H ≤ (8 * E_zf + 4) * L_H := by
      have : 4 ≤ 4 * L_H := le_mul_of_one_le_right (by norm_num) (by linarith only [hLH_ge3])
      linarith only [hcomb1, this]
    have hcomb3 : (19 / 500 : ℝ) * u_zf ^ (2 : ℕ) ≤ 8 * E_zf + 4 :=
      le_of_mul_le_mul_right hcomb2 hLH_pos
    have hu_ge_bound : 600 * (80 * K₀ + 160 * ((d : ℝ) + 1) + 30) ≤ u_zf :=
      (le_max_right _ _).trans (le_max_right _ _)
    have huzf_sq_lb : 600 * (80 * K₀ + 160 * ((d : ℝ) + 1) + 30) * u_zf ≤ u_zf ^ (2 : ℕ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hu_ge_bound hu_zf_pos.le
    have hK0_uzf : 80 * K₀ ≤ 80 * K₀ * u_zf :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hu_zf_ge])
    have hK0_uzf_nn : 0 ≤ K₀ * u_zf := mul_nonneg hK₀_pos.le hu_zf_pos.le
    have hd_uzf : 0 ≤ ((d : ℝ) + 1) * u_zf := mul_nonneg (by positivity) hu_zf_pos.le
    dsimp only [E_zf] at hcomb3
    linarith only [hcomb3, huzf_sq_lb, hK0_uzf, hK0_uzf_nn, hd_uzf, hu_zf_ge]

private theorem exists_zeroFree_and_logDeriv_bound (d : ℕ) (hd : 1 ≤ d)
    {c_real : ℝ} (hc_real : 0 < c_real) (hc_le : c_real ≤ 1 / 8) :
    ∃ (c_zf C_ld : ℝ), 0 < c_zf ∧ c_zf ≤ 1 / 16 ∧ 1 ≤ C_ld ∧
      ∀ (M : Type*) [Field M] [NumberField M], Module.finrank ℚ M = d →
        (∀ β : ℝ,
          1 - c_real / Real.log (max 3 ((NumberField.discr M).natAbs : ℝ)) ≤ β →
          β < 1 → dedekindZetaCont M (β : ℂ) ≠ 0) →
        ∀ {T : ℝ}, 2 ≤ T →
          let r : ℝ := c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))
          (∀ s : ℂ, 1 - r ≤ s.re → |s.im| ≤ T + 2 → dedekindZetaMulSubOne M s ≠ 0) ∧
          (∀ s : ℂ, 1 - r / 4 ≤ s.re → s.re ≤ 1 + r / 2 → |s.im| ≤ T →
            ‖logDeriv (dedekindZetaMulSubOne M) s‖ ≤
              C_ld * (Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) ^ (2 : ℕ)) := by
  classical
  obtain ⟨c_zf, hc_zf_pos, hc_zf_le, hzf⟩ :=
    exists_zeroFree_dedekindZetaMulSubOne d hd hc_real hc_le
  obtain ⟨C_strip, hC_strip, hstrip⟩ := exists_dedekindZetaMulSubOne_strip_bound d
  set K₁ : ℝ := Real.log C_strip + (6 * (d : ℝ) + 7) +
    ((d : ℝ) + 1) * (1 + Real.log (4 / c_zf))
  set C_ld : ℝ := max 1 (16 * K₁ / c_zf)
  have hlog_4czf_pos : 0 < Real.log (4 / c_zf) :=
    Real.log_pos ((one_lt_div hc_zf_pos).mpr (by linarith))
  refine ⟨c_zf, C_ld, hc_zf_pos, hc_zf_le, le_max_left _ _,
    fun M _ _ hfin hno_real T hT ↦ ?_⟩
  have hzf_M := hzf M hfin hno_real hT
  refine ⟨hzf_M, fun s hs_lo hs_hi hs_im ↦ ?_⟩
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  set L_H : ℝ := Real.log (D * (T + 20))
  have hLH_ge3 : 3 ≤ L_H :=
    (strip_disk_upper_and_log_bound hC_strip M hfin (hstrip M hfin) hT
      (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) (t₀ := 0) (by simp; linarith)).1
  have hLH_pos : 0 < L_H := by linarith
  set r : ℝ := c_zf / L_H
  have hr_pos : 0 < r := div_pos hc_zf_pos hLH_pos
  have hr_le : r ≤ 1 / 48 := by
    dsimp [r]
    calc c_zf / L_H ≤ (1 / 16) / 3 :=
          div_le_div₀ (by norm_num) hc_zf_le (by norm_num) hLH_ge3
      _ = 1 / 48 := by norm_num
  set α : ℝ := r / 2
  have hα_pos : 0 < α := half_pos hr_pos
  obtain ⟨_, hlb_pos, hlb_lt_B, hlb_w0, hdisk_w0, hlog_bd⟩ :=
    strip_disk_upper_and_log_bound hC_strip M hfin (hstrip M hfin) hT
      hα_pos (by dsimp [α]; linarith) (t₀ := s.im) (by linarith)
  set B_top : ℝ := C_strip * (2 : ℝ) ^ (3 * d + 2) * (D * (T + 20)) ^ (3 * d + 5)
  set lb : ℝ := (α / 2) ^ (d + 1)
  have hB_pos : 0 < B_top := hlb_pos.trans hlb_lt_B
  set w₀ : ℂ := ((1 + α : ℝ) : ℂ) + (s.im : ℂ) * I
  set R' : ℝ := 3 * r / 2
  have hR'_pos : 0 < R' := by dsimp [R']; positivity
  set f : ℂ → ℂ := dedekindZetaMulSubOne M
  have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_an : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} :=
    (differentiableOn_dedekindZetaMulSubOne (K := M)).analyticOnNhd hopen_pos
  have hball_sub_cb : ball w₀ R' ⊆ closedBall w₀ (9 / 20) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [R']; linarith))
  have hball_sub_pos : ball w₀ R' ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    simp only [mem_ball, dist_eq_norm] at hz
    have hre : |(z - w₀).re| ≤ ‖z - w₀‖ := Complex.abs_re_le_norm _
    have hw0_re : w₀.re = 1 + α := by simp [w₀]
    have h1 : w₀.re - z.re ≤ R' := by
      have := neg_le_of_abs_le (hre.trans hz.le)
      simp only [Complex.sub_re] at this; linarith
    change 0 < z.re
    dsimp [R', α] at h1 hw0_re
    linarith
  have hf_ne_ball : ∀ z ∈ ball w₀ R', f z ≠ 0 := by
    intro z hz
    simp only [mem_ball, dist_eq_norm] at hz
    have hre : |(z - w₀).re| ≤ ‖z - w₀‖ := Complex.abs_re_le_norm _
    have him : |(z - w₀).im| ≤ ‖z - w₀‖ := Complex.abs_im_le_norm _
    have hw0_re : w₀.re = 1 + α := by simp [w₀]
    have hw0_im : w₀.im = s.im := by simp [w₀]
    have hz_re : 1 - r ≤ z.re := by
      have := neg_le_of_abs_le (hre.trans hz.le)
      simp only [Complex.sub_re, hw0_re] at this
      dsimp [R', α] at this; linarith
    have hz_im : |z.im| ≤ T + 2 := by
      have h1 : |z.im| ≤ |s.im| + R' := by
        calc |z.im| = |(z.im - s.im) + s.im| := by ring_nf
          _ ≤ |z.im - s.im| + |s.im| := abs_add_le _ _
          _ = |(z - w₀).im| + |s.im| := by simp [hw0_im]
          _ ≤ R' + |s.im| := by linarith
          _ = |s.im| + R' := by ring
      dsimp [R'] at h1; linarith
    exact hzf_M z hz_re hz_im
  have hf_an_ball : AnalyticOnNhd ℂ f (ball w₀ R') := hf_an.mono hball_sub_pos
  let g1 : ℂ → ℂ := fun _ ↦ 1
  have hg1_an : AnalyticOnNhd ℂ g1 (ball w₀ R') := fun _ _ ↦ analyticAt_const
  have hdiv_eq : MeromorphicOn.divisor f (ball w₀ R') = MeromorphicOn.divisor g1 (ball w₀ R') := by
    ext z
    by_cases hz : z ∈ ball w₀ R'
    · rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an_ball.meromorphicOn
          (hf_an_ball z hz) hz,
        MeromorphicOn.divisor_eq_analyticOrderNatAt hg1_an.meromorphicOn (hg1_an z hz) hz]
      have hord_f : analyticOrderAt f z = 0 :=
        (hf_an_ball z hz).analyticOrderAt_eq_zero.mpr (hf_ne_ball z hz)
      have hord_g : analyticOrderAt g1 z = 0 :=
        (hg1_an z hz).analyticOrderAt_eq_zero.mpr one_ne_zero
      simp [analyticOrderNatAt, hord_f, hord_g]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  have hball_sc : IsSimplyConnected (ball w₀ R') := by
    let _ : ContractibleSpace (ball w₀ R') :=
      ((convex_ball w₀ R').starConvex (mem_ball_self hR'_pos)).contractibleSpace
        ⟨w₀, mem_ball_self hR'_pos⟩
    exact SimplyConnectedSpace.ofContractible (ball w₀ R')
  obtain ⟨L, hL_diff, hf_fac⟩ :=
    TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      hball_sc isOpen_ball hf_an_ball hg1_an
      ⟨w₀, mem_ball_self hR'_pos, hf_ne_ball w₀ (mem_ball_self hR'_pos)⟩
      ⟨w₀, mem_ball_self hR'_pos, one_ne_zero⟩ hdiv_eq
  have hf_exp : ∀ z ∈ ball w₀ R', f z = Complex.exp (L z) := fun z hz ↦ by
    simpa [g1] using hf_fac hz
  have hLw0_lower : Real.log lb ≤ (L w₀).re := by
    refine (Real.log_le_iff_le_exp hlb_pos).mpr ?_
    have h0 := hf_exp w₀ (mem_ball_self hR'_pos)
    calc lb ≤ ‖f w₀‖ := hlb_w0
      _ = Real.exp (L w₀).re := by rw [h0, Complex.norm_exp]
  set M_bc : ℝ := Real.log (B_top / lb)
  have hM_pos : 0 < M_bc := Real.log_pos ((one_lt_div hlb_pos).mpr hlb_lt_B)
  let h : ℂ → ℂ := fun u ↦ L (w₀ + u) - L w₀
  have hh_diff : DifferentiableOn ℂ h (ball 0 R') := by
    intro u hu
    have hu' : w₀ + u ∈ ball w₀ R' := by
      simp only [mem_ball, dist_zero_right] at hu
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu
    exact (((hL_diff.differentiableAt (isOpen_ball.mem_nhds hu')).comp u
      (differentiableAt_id.const_add w₀)).sub (differentiableAt_const _)).differentiableWithinAt
  have hh_re : Set.MapsTo h (ball 0 R') {z : ℂ | z.re ≤ M_bc} := by
    intro u hu
    have hu' : w₀ + u ∈ ball w₀ R' := by
      simp only [mem_ball, dist_zero_right] at hu
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu
    have hL_le : (L (w₀ + u)).re ≤ Real.log B_top :=
      (Real.le_log_iff_exp_le hB_pos).mpr <| by
        rw [← Complex.norm_exp, ← hf_exp (w₀ + u) hu']
        exact hdisk_w0 (w₀ + u) (hball_sub_cb hu')
    change (L (w₀ + u) - L w₀).re ≤ M_bc
    rw [Complex.sub_re, show M_bc = Real.log B_top - Real.log lb from
      Real.log_div hB_pos.ne' hlb_pos.ne']
    linarith
  have hh_cb_r : ∀ u : ℂ, ‖u‖ ≤ r → ‖h u‖ ≤ 4 * M_bc := by
    intro u hu_le
    have hu_ball : u ∈ ball (0 : ℂ) R' := by
      simp only [mem_ball, dist_zero_right]; dsimp [R']; linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hh_diff hh_re hR'_pos hu_ball (by simp [h])
    refine hbc.trans ?_
    have hden_pos : 0 < R' - ‖u‖ := by dsimp [R']; linarith
    rw [div_le_iff₀ hden_pos]
    dsimp [R']
    nlinarith [norm_nonneg u]
  set u₀ : ℂ := s - w₀
  have hu₀_eq : u₀ = ((s.re - (1 + α) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [u₀, w₀]
  have hu₀_norm : ‖u₀‖ ≤ 3 * r / 4 := by
    rw [hu₀_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [α] at hs_hi ⊢
    constructor <;> linarith
  have hs_ball : s ∈ ball w₀ R' := by
    simp only [mem_ball, dist_eq_norm]; dsimp [R']; linarith [hu₀_norm]
  have hh_sphere : ∀ u ∈ sphere u₀ (r / 4), ‖h u‖ ≤ 4 * M_bc := by
    intro u hu
    have hdist : ‖u - u₀‖ = r / 4 := by simpa [mem_sphere, dist_eq_norm] using hu
    refine hh_cb_r u ?_
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by ring_nf
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ r / 4 + 3 * r / 4 := by linarith
      _ = r := by ring
  have hh_diffCont : DiffContOnCl ℂ h (ball u₀ (r / 4)) := by
    have hsub : closedBall u₀ (r / 4) ⊆ ball 0 R' := by
      intro u hu
      simp only [mem_closedBall, dist_eq_norm] at hu
      simp only [mem_ball, dist_zero_right]
      have : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
        calc ‖u‖ = ‖(u - u₀) + u₀‖ := by ring_nf
          _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      dsimp [R']; linarith
    refine ⟨hh_diff.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball u₀ (by positivity)]; exact (hh_diff.mono hsub).continuousOn
  have hderiv_h : deriv h u₀ = logDeriv f s := by
    have hw_eq : w₀ + u₀ = s := by simp [u₀]
    have hdL : HasDerivAt L (deriv L s) (w₀ + u₀) := by
      rw [hw_eq]
      exact (hL_diff.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
    have hdh : HasDerivAt h (deriv L s) u₀ := by
      simpa [h, mul_one] using
        (hdL.comp u₀ ((hasDerivAt_id u₀).const_add w₀)).sub_const (L w₀)
    rw [hdh.deriv]
    have hf_ev : f =ᶠ[𝓝 s] fun z ↦ Complex.exp (L z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hs_ball) hf_exp
    have hd_exp := ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt).cexp
    rw [logDeriv_apply, hf_ev.deriv_eq, hf_ev.eq_of_nhds, hd_exp.deriv,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hnorm_ld : ‖logDeriv f s‖ ≤ 16 * M_bc / r := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity : 0 < r / 4) hh_diffCont hh_sphere
    rw [hderiv_h] at h1
    calc ‖logDeriv f s‖ ≤ 4 * M_bc / (r / 4) := h1
      _ = 16 * M_bc / r := by ring
  have hM_le : M_bc ≤ K₁ * L_H := by
    have h2a : 2 / α = (4 / c_zf) * L_H := by
      dsimp [α, r]; field_simp [hc_zf_pos.ne', hLH_pos.ne']; ring
    have hlog2a : Real.log (2 / α) ≤ (1 + Real.log (4 / c_zf)) * L_H := by
      rw [h2a, Real.log_mul (by positivity) hLH_pos.ne']
      have hlogLH : Real.log L_H ≤ L_H :=
        (Real.log_le_sub_one_of_pos hLH_pos).trans (by linarith)
      have h1 : Real.log (4 / c_zf) ≤ Real.log (4 / c_zf) * L_H :=
        le_mul_of_one_le_right hlog_4czf_pos.le (by linarith)
      linarith
    calc M_bc ≤ (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H +
            ((d : ℝ) + 1) * Real.log (2 / α) := hlog_bd
      _ ≤ (Real.log C_strip + (6 * (d : ℝ) + 7)) * L_H +
            ((d : ℝ) + 1) * ((1 + Real.log (4 / c_zf)) * L_H) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hlog2a (by positivity)) _
      _ = K₁ * L_H := by dsimp [K₁]; ring
  calc ‖logDeriv (dedekindZetaMulSubOne M) s‖
      ≤ 16 * M_bc / r := hnorm_ld
    _ ≤ 16 * (K₁ * L_H) / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hr_pos.le
    _ = (16 * K₁ / c_zf) * L_H ^ (2 : ℕ) := by
        dsimp [r]; field_simp [hc_zf_pos.ne', hLH_pos.ne']
    _ ≤ C_ld * L_H ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ZeroFreeAndLogDeriv

/-! ### 5. Effective Cesàro-1 Prime Ideal Theorem and Kummer Prime-Sum Cancellation -/

section SiegelWalfiszKummer

open Complex MeasureTheory Set TauCeti NumberField NumberField.Hecke NumberField.BrauerSiegel

private noncomputable def cesaroPsi (M : Type*) [Field M] [NumberField M] (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, TauCeti.primeVonMangoldtCoeff M Set.univ n * (z - (n : ℝ))

private lemma primePsi_univ_eq_sum_Icc (M : Type*) [Field M] [NumberField M] (y : ℝ) :
    TauCeti.primePsi M Set.univ y =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, TauCeti.primeVonMangoldtCoeff M Set.univ n := by
  rw [TauCeti.primePsi_eq_sum_range]
  have h0 : Finset.range (⌊y⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

private lemma abs_primePsi_sub_self_le_of_cesaroPsi (M : Type*) [Field M] [NumberField M]
    {y h R : ℝ} (hh_pos : 0 < h) (hhy : h ≤ y)
    (hlo : |cesaroPsi M (y - h) - (y - h) ^ (2 : ℕ) / 2| ≤ R)
    (hmid : |cesaroPsi M y - y ^ (2 : ℕ) / 2| ≤ R)
    (hhi : |cesaroPsi M (y + h) - (y + h) ^ (2 : ℕ) / 2| ≤ R) :
    |TauCeti.primePsi M Set.univ y - y| ≤ h / 2 + 2 * R / h := by
  let c : ℕ → ℝ := TauCeti.primeVonMangoldtCoeff M Set.univ
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := TauCeti.primeVonMangoldtCoeff_nonneg Set.univ
  have hpsi : TauCeti.primePsi M Set.univ y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n :=
    primePsi_univ_eq_sum_Icc M y
  -- Upper sandwich: `primePsi y * h ≤ cesaroPsi (y + h) - cesaroPsi y`
  have hub_mul : TauCeti.primePsi M Set.univ y * h ≤ cesaroPsi M (y + h) - cesaroPsi M y := by
    have hfl1 : ⌊y⌋₊ ≤ ⌊y + h⌋₊ := Nat.floor_mono (by linarith)
    have hsub1 : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y + h⌋₊ := Finset.Icc_subset_Icc_right hfl1
    have hle1 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n * ((y + h) - (n : ℝ)) ≤ cesaroPsi M (y + h) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun n hn _ ↦ ?_
      have hn_le : (n : ℝ) ≤ y + h :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
      exact mul_nonneg (hc_nn n) (by linarith)
    have hdiff1 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n * ((y + h) - (n : ℝ)) - cesaroPsi M y =
        TauCeti.primePsi M Set.univ y * h := by
      rw [hpsi, cesaroPsi, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [c]; ring
    linarith
  -- Lower sandwich: `cesaroPsi y - cesaroPsi (y - h) ≤ primePsi y * h`
  have hlb_mul : cesaroPsi M y - cesaroPsi M (y - h) ≤ TauCeti.primePsi M Set.univ y * h := by
    have hfl2 : ⌊y - h⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (by linarith)
    have hsub2 : Finset.Icc 1 ⌊y - h⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := Finset.Icc_subset_Icc_right hfl2
    have hsdiff : Finset.Icc 1 ⌊y⌋₊ \ Finset.Icc 1 ⌊y - h⌋₊ = Finset.Ioc ⌊y - h⌋₊ ⌊y⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsplit_c : cesaroPsi M y =
        (∑ n ∈ Finset.Icc 1 ⌊y - h⌋₊, c n * (y - (n : ℝ))) +
          ∑ n ∈ Finset.Ioc ⌊y - h⌋₊ ⌊y⌋₊, c n * (y - (n : ℝ)) := by
      rw [cesaroPsi, ← hsdiff, Finset.sum_sdiff_eq_sub hsub2]; dsimp [c]; ring
    have hsplit_p : TauCeti.primePsi M Set.univ y * h =
        (∑ n ∈ Finset.Icc 1 ⌊y - h⌋₊, c n * h) +
          ∑ n ∈ Finset.Ioc ⌊y - h⌋₊ ⌊y⌋₊, c n * h := by
      rw [hpsi, Finset.sum_mul, ← hsdiff, Finset.sum_sdiff_eq_sub hsub2]; ring
    have hpart1 : (∑ n ∈ Finset.Icc 1 ⌊y - h⌋₊, c n * (y - (n : ℝ))) - cesaroPsi M (y - h) =
        ∑ n ∈ Finset.Icc 1 ⌊y - h⌋₊, c n * h := by
      rw [cesaroPsi, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [c]; ring
    have hpart2 : ∑ n ∈ Finset.Ioc ⌊y - h⌋₊ ⌊y⌋₊, c n * (y - (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc ⌊y - h⌋₊ ⌊y⌋₊, c n * h := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hlt : y - h < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn).1
      exact mul_le_mul_of_nonneg_left (by linarith) (hc_nn n)
    linarith
  have hub_alg : cesaroPsi M (y + h) - cesaroPsi M y ≤ y * h + h ^ (2 : ℕ) / 2 + 2 * R := by
    have h1 := (abs_le.mp hhi).2
    have h2 := (abs_le.mp hmid).1
    nlinarith
  have hlb_alg : y * h - h ^ (2 : ℕ) / 2 - 2 * R ≤ cesaroPsi M y - cesaroPsi M (y - h) := by
    have h1 := (abs_le.mp hmid).1
    have h2 := (abs_le.mp hlo).2
    nlinarith
  rw [abs_le]
  constructor
  · have h1 : -(h / 2 + 2 * R / h) * h ≤ (TauCeti.primePsi M Set.univ y - y) * h := by
      have : -(h / 2 + 2 * R / h) * h = -(h ^ (2 : ℕ) / 2 + 2 * R) := by
        field_simp [hh_pos.ne']
      rw [this]; linarith
    exact le_of_mul_le_mul_right h1 hh_pos
  · have h1 : (TauCeti.primePsi M Set.univ y - y) * h ≤ (h / 2 + 2 * R / h) * h := by
      have : (h / 2 + 2 * R / h) * h = h ^ (2 : ℕ) / 2 + 2 * R := by
        field_simp [hh_pos.ne']
      rw [this]; linarith
    exact le_of_mul_le_mul_right h1 hh_pos

private lemma norm_cesaroPerronIntegrand_tail_le {c z T : ℝ} (hc : 0 < c) (hz : 0 < z)
    (hT : 0 < T) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, AnalyticNumberTheory.cesaroPerronIntegrand z c t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, AnalyticNumberTheory.cesaroPerronIntegrand z c t)‖ ≤
      z ^ (c + 1) / (Real.pi * T) := by
  let a₁ : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have hterm : ∀ (s : ℂ) (n : ℕ), LSeries.term a₁ s n = if n = 1 then 1 else 0 := by
    intro s n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0]
      dsimp [a₁]
      split_ifs with hn1
      · subst hn1; simp
      · simp
  have hsum1 : LSeriesSummable a₁ (c : ℂ) := by
    unfold LSeriesSummable
    refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    rw [hterm]
    exact ite_eq_right (by simpa using hn)
  have hL1 : ∀ s : ℂ, LSeries a₁ s = 1 := fun s ↦ by
    change ∑' n : ℕ, LSeries.term a₁ s n = 1
    simp_rw [hterm]
    exact tsum_ite_eq 1 (fun _ ↦ (1 : ℂ))
  have htsum_norm : ∑' n : ℕ, ‖LSeries.term a₁ (c : ℂ) n‖ = 1 := by
    have hnt : ∀ n : ℕ, ‖LSeries.term a₁ (c : ℂ) n‖ = if n = 1 then (1 : ℝ) else 0 := fun n ↦ by
      rw [hterm]; split_ifs <;> simp
    simp_rw [hnt]
    exact tsum_ite_eq 1 (fun _ ↦ (1 : ℝ))
  have hbd := AnalyticNumberTheory.norm_cesaroPerron_tail_le hc hz hT hsum1
  simp only [hL1, one_mul, htsum_norm, mul_one] at hbd
  exact hbd

private lemma abs_cesaroPsi_sub_half_sq_le (M : Type*) [Field M] [NumberField M]
    {c_zf C_ld z T : ℝ} (hc_zf_pos : 0 < c_zf) (hc_zf_le : c_zf ≤ 1 / 16) (hC_ld : 1 ≤ C_ld)
    (hz4 : 4 ≤ z) (hT2 : 2 ≤ T)
    (hzf_M : ∀ s : ℂ,
      1 - c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20)) ≤ s.re →
      |s.im| ≤ T + 2 → dedekindZetaMulSubOne M s ≠ 0)
    (hld_M : ∀ s : ℂ,
      1 - (c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) / 4 ≤ s.re →
      s.re ≤ 1 + (c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) / 2 →
      |s.im| ≤ T →
      ‖logDeriv (dedekindZetaMulSubOne M) s‖ ≤
        C_ld * (Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) ^ (2 : ℕ)) :
    |cesaroPsi M z - z ^ (2 : ℕ) / 2| ≤
      z + z ^ (2 : ℕ) *
        ((3 * Real.log z + (6 / c_zf + 5 * C_ld) *
            (Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) ^ (2 : ℕ)) / T +
          2 * C_ld * (Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) ^ (2 : ℕ) *
            z ^ (-(c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) / 4)) := by
  have hC_ld_pos : 0 < C_ld := lt_of_lt_of_le zero_lt_one hC_ld
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  set L_H : ℝ := Real.log (D * (T + 20))
  have hLH_ge3 : 3 ≤ L_H := by
    dsimp only [L_H]
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he1 : Real.exp 1 < 28 / 10 := by linarith only [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 < (28 / 10 : ℝ) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    norm_num at he3; nlinarith only [hD1, hT2, he3]
  have hLH_pos : 0 < L_H := by linarith only [hLH_ge3]
  set r : ℝ := c_zf / L_H
  have hr_pos : 0 < r := div_pos hc_zf_pos hLH_pos
  have hr_le : r ≤ 1 / 48 := by
    dsimp only [r]
    calc c_zf / L_H ≤ (1 / 16) / 3 := div_le_div₀ (by norm_num) hc_zf_le (by norm_num) hLH_ge3
      _ = 1 / 48 := by norm_num
  have hz_pos : 0 < z := by linarith only [hz4]
  have hz1 : 1 ≤ z := by linarith only [hz4]
  have hT_pos : 0 < T := by linarith only [hT2]
  have hlogz_ge1 : 1 ≤ Real.log z := by
    have hez : Real.exp 1 ≤ z := by linarith only [Real.exp_one_lt_d9, hz4]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hez
  have hlogz_pos : 0 < Real.log z := by linarith only [hlogz_ge1]
  set α₁ : ℝ := min (r / 2) (1 / Real.log z)
  have hα₁_pos : 0 < α₁ := lt_min (half_pos hr_pos) (by positivity)
  have hα₁_le_r2 : α₁ ≤ r / 2 := min_le_left _ _
  have hα₁_le_inv_log : α₁ ≤ 1 / Real.log z := min_le_right _ _
  set σ₁ : ℝ := 1 + α₁
  set σ₀ : ℝ := 1 - r / 4
  have hσ₁_pos : 0 < σ₁ := by dsimp only [σ₁]; linarith only [hα₁_pos]
  have hσ₀_ge_half : 1 / 2 ≤ σ₀ := by dsimp only [σ₀]; linarith only [hr_le]
  have hσ₀_pos : 0 < σ₀ := by linarith only [hσ₀_ge_half]
  have hσ₀_lt_σ₁ : σ₀ < σ₁ := by dsimp only [σ₀, σ₁]; linarith only [hr_pos, hα₁_pos]
  have hz_σ₁ : z ^ (σ₁ + 1) ≤ 3 * z ^ (2 : ℕ) := by
    have hrew : σ₁ + 1 = (2 : ℝ) + α₁ := by dsimp only [σ₁]; ring
    rw [hrew, Real.rpow_add hz_pos, Real.rpow_two, Real.rpow_def_of_pos hz_pos]
    have hprod : Real.log z * α₁ ≤ 1 := by
      calc Real.log z * α₁ ≤ Real.log z * (1 / Real.log z) :=
            mul_le_mul_of_nonneg_left hα₁_le_inv_log hlogz_pos.le
        _ = 1 := mul_one_div_cancel hlogz_pos.ne'
    have hexp3 : Real.exp (Real.log z * α₁) ≤ 3 :=
      (Real.exp_le_exp.mpr hprod).trans (by linarith only [Real.exp_one_lt_d9])
    nlinarith only [sq_nonneg z, hexp3]
  -- Step 1: Dirichlet L¹ sum at `σ₁` via nonnegativity of `primeVonMangoldtCoeff`:
  let a_M : ℕ → ℂ := fun n ↦ (TauCeti.primeVonMangoldtCoeff M Set.univ n : ℂ)
  have hσ₁_re : 1 < (σ₁ : ℂ).re := by simp [σ₁]; linarith only [hα₁_pos]
  have hhas : HasSum (LSeries.term a_M (σ₁ : ℂ)) (-logDeriv (dedekindZeta M) (σ₁ : ℂ)) := by
    have h := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := M) hσ₁_re
    unfold LSeriesHasSum at h
    simpa [a_M, logDeriv_apply, neg_div] using h
  have hsum_M : LSeriesSummable a_M (σ₁ : ℂ) := hhas.summable
  have htsum_M_eq : ∑' n : ℕ, ‖LSeries.term a_M (σ₁ : ℂ) n‖ =
      (-logDeriv (dedekindZeta M) (σ₁ : ℂ)).re := by
    have hterm_eq : ∀ n : ℕ,
        ‖LSeries.term a_M (σ₁ : ℂ) n‖ = (LSeries.term a_M (σ₁ : ℂ) n).re := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0]
        dsimp only [a_M]
        have hcpow : (n : ℂ) ^ (σ₁ : ℂ) = (((n : ℝ) ^ σ₁ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        rw [hcpow, ← Complex.ofReal_div]
        have hnn : 0 ≤ TauCeti.primeVonMangoldtCoeff M Set.univ n / (n : ℝ) ^ σ₁ :=
          div_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg _ _)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        rw [Complex.norm_real, Real.norm_of_nonneg hnn, Complex.ofReal_re]
    simp_rw [hterm_eq]
    exact (Complex.hasSum_re hhas).tsum_eq
  have htsum_M_le : ∑' n : ℕ, ‖LSeries.term a_M (σ₁ : ℂ) n‖ ≤
      Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ) := by
    rw [htsum_M_eq]
    have hld_eq := logDeriv_dedekindZetaMulSubOne_eq_add M hσ₁_re
    have hinv_re : (((σ₁ : ℂ) - 1)⁻¹).re = 1 / α₁ := by
      rw [show (σ₁ : ℂ) - 1 = (α₁ : ℂ) by dsimp only [σ₁]; push_cast; ring,
        show (α₁ : ℂ)⁻¹ = ((α₁⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, one_div]
    have hld_σ₁ := hld_M (σ₁ : ℂ)
      (by rw [Complex.ofReal_re]; change 1 - r / 4 ≤ 1 + α₁; linarith only [hr_pos, hα₁_pos])
      (by rw [Complex.ofReal_re]; change 1 + α₁ ≤ 1 + r / 2; linarith only [hα₁_le_r2])
      (by rw [Complex.ofReal_im, abs_zero]; linarith only [hT2])
    have hre_neg : -(logDeriv (dedekindZetaMulSubOne M) (σ₁ : ℂ)).re ≤ C_ld * L_H ^ (2 : ℕ) :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hld_σ₁)
    have hre_z : (-logDeriv (dedekindZeta M) (σ₁ : ℂ)).re =
        1 / α₁ - (logDeriv (dedekindZetaMulSubOne M) (σ₁ : ℂ)).re := by
      have := congrArg Complex.re hld_eq
      rw [Complex.add_re, hinv_re] at this
      rw [Complex.neg_re]; linarith only [this]
    have hinv_α₁ : 1 / α₁ ≤ Real.log z + (2 / c_zf) * L_H ^ (2 : ℕ) := by
      have hLH_le_sq : L_H ≤ L_H ^ (2 : ℕ) := by nlinarith only [hLH_ge3]
      rcases min_cases (r / 2) (1 / Real.log z) with ⟨heq, _⟩ | ⟨heq, _⟩
      · change α₁ = r / 2 at heq
        have h1 : 1 / α₁ = (2 / c_zf) * L_H := by
          rw [heq]; dsimp only [r]; rw [div_div, one_div_div]; ring
        rw [h1]
        have h2 : (2 / c_zf) * L_H ≤ (2 / c_zf) * L_H ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left hLH_le_sq (by positivity)
        linarith only [h2, hlogz_pos]
      · change α₁ = 1 / Real.log z at heq
        have h1 : 1 / α₁ = Real.log z := by rw [heq, one_div_one_div]
        rw [h1]
        have h2 : 0 ≤ (2 / c_zf) * L_H ^ (2 : ℕ) := by positivity
        linarith only [h2]
    rw [hre_z]; linarith only [hinv_α₁, hre_neg]
  -- Step 2: Cesàro-1 Perron representation and tail bound at `σ₁`:
  set J_trunc : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, LSeries a_M ((σ₁ : ℂ) + t * I) *
      AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t
  have hces_eq : ((cesaroPsi M z : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a_M ((σ₁ : ℂ) + t * I) *
          AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t := by
    have h := AnalyticNumberTheory.cesaroPerron_LSeries hσ₁_pos hz_pos hsum_M
    have hlhs : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, a_M n * ((z - (n : ℝ) : ℝ) : ℂ) =
        ((cesaroPsi M z : ℝ) : ℂ) := by
      dsimp only [cesaroPsi, a_M]; push_cast; rfl
    rwa [hlhs] at h
  have htail_M : ‖((cesaroPsi M z : ℝ) : ℂ) - J_trunc‖ ≤
      (3 * z ^ (2 : ℕ) / T) * (Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ)) := by
    rw [hces_eq]
    have h1 := AnalyticNumberTheory.norm_cesaroPerron_tail_le hσ₁_pos hz_pos hT_pos hsum_M
    have hpi1 : 1 ≤ Real.pi := le_trans one_le_two Real.two_le_pi
    have hdiv : z ^ (σ₁ + 1) / (Real.pi * T) ≤ 3 * z ^ (2 : ℕ) / T := by
      calc z ^ (σ₁ + 1) / (Real.pi * T)
          ≤ z ^ (σ₁ + 1) / (1 * T) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hz_pos.le _) (by positivity)
              (mul_le_mul_of_nonneg_right hpi1 hT_pos.le)
        _ = z ^ (σ₁ + 1) / T := by rw [one_mul]
        _ ≤ 3 * z ^ (2 : ℕ) / T := div_le_div_of_nonneg_right hz_σ₁ hT_pos.le
    exact h1.trans (mul_le_mul hdiv htsum_M_le
      (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity))
  -- Step 3: Decompose `J_trunc = J_pole - J_rem`:
  let P_fn : ℝ → ℂ := fun t ↦ (2 : ℂ)⁻¹ *
    ((z : ℂ) * AnalyticNumberTheory.cesaroPerronIntegrand z α₁ t -
      AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t)
  let F_M : ℂ → ℂ := fun w ↦
    logDeriv (dedekindZetaMulSubOne M) w * ((z : ℂ) ^ (w + 1) / (w * (w + 1)))
  have hdecomp_pt : ∀ t : ℝ,
      LSeries a_M ((σ₁ : ℂ) + t * I) * AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t =
        P_fn t - F_M ((σ₁ : ℂ) + t * I) := fun t ↦ by
    set s : ℂ := (σ₁ : ℂ) + t * I
    have hs1 : 1 < s.re := by simp [s, σ₁]; linarith only [hα₁_pos]
    have hL : LSeries a_M s = -logDeriv (dedekindZeta M) s := by
      rw [TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hs1,
        logDeriv_apply, neg_div]
    have hld := logDeriv_dedekindZetaMulSubOne_eq_add M hs1
    have hneg_ld : -logDeriv (dedekindZeta M) s =
        (s - 1)⁻¹ - logDeriv (dedekindZetaMulSubOne M) s := by
      rw [hld]; ring
    rw [hL, hneg_ld, sub_mul]
    congr 1
    · set u : ℂ := (α₁ : ℂ) + t * I
      have hs_eq : s = u + 1 := by dsimp only [s, u, σ₁]; push_cast; ring
      have hu0 : u ≠ 0 := fun h ↦ hα₁_pos.ne' (by simpa [u] using congrArg Complex.re h)
      have hu1 : u + 1 ≠ 0 := fun h ↦ hσ₁_pos.ne' (by
        have := congrArg Complex.re h; simp [u] at this; dsimp only [σ₁]; linarith only [this])
      have hu2 : u + 1 + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [u] at this; linarith only [this, hα₁_pos]
      have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
      have hpow : (z : ℂ) * (z : ℂ) ^ (u + 1) = (z : ℂ) ^ (u + 1 + 1) := by
        conv_rhs => rw [Complex.cpow_add _ _ hzC, Complex.cpow_one, mul_comm]
      have hpow' : (z : ℂ) * ((z : ℂ) ^ (u + 1) / (u * (u + 1))) =
          (z : ℂ) ^ (u + 1 + 1) / (u * (u + 1)) := by
        rw [← mul_div_assoc, hpow]
      dsimp only [P_fn]
      rw [AnalyticNumberTheory.cesaroPerronIntegrand_def,
        AnalyticNumberTheory.cesaroPerronIntegrand_def]
      have hu_def : (α₁ : ℂ) + (t : ℂ) * I = u := rfl
      have hs_def : (σ₁ : ℂ) + (t : ℂ) * I = s := rfl
      rw [hu_def, hs_def, hs_eq, hpow', show u + 1 - 1 = u by ring]
      field_simp [hu0, hu1, hu2]
      ring
    · dsimp only [F_M, s]
      rw [AnalyticNumberTheory.cesaroPerronIntegrand_def]
  have hU_open : IsOpen {w : ℂ | 1 - r < w.re ∧ |w.im| < T + 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hf_an_pos : AnalyticOnNhd ℂ (dedekindZetaMulSubOne M) {w : ℂ | 0 < w.re} :=
    (differentiableOn_dedekindZetaMulSubOne (K := M)).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hF_diff : DifferentiableOn ℂ F_M {w : ℂ | 1 - r < w.re ∧ |w.im| < T + 2} := by
    intro w hw
    have hw_pos : (0 : ℝ) < w.re := by linarith only [hw.1, hr_le]
    have hw_an : AnalyticAt ℂ (dedekindZetaMulSubOne M) w := hf_an_pos w hw_pos
    have hw_ne : dedekindZetaMulSubOne M w ≠ 0 := hzf_M w hw.1.le hw.2.le
    have hld_diff : DifferentiableAt ℂ (logDeriv (dedekindZetaMulSubOne M)) w := by
      rw [show logDeriv (dedekindZetaMulSubOne M) =
        fun u ↦ deriv (dedekindZetaMulSubOne M) u / dedekindZetaMulSubOne M u from
        funext (logDeriv_apply (dedekindZetaMulSubOne M))]
      exact hw_an.deriv.differentiableAt.div hw_an.differentiableAt hw_ne
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    have hpow_diff : DifferentiableAt ℂ (fun u : ℂ ↦ (z : ℂ) ^ (u + 1)) w :=
      (differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl hzC)
    have hden_diff : DifferentiableAt ℂ (fun u : ℂ ↦ u * (u + 1)) w :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    have hden_ne : w * (w + 1) ≠ 0 := mul_ne_zero
      (fun h ↦ hw_pos.ne' (by rw [h]; simp))
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith only [this, hw_pos])
    exact (hld_diff.mul (hpow_diff.div hden_diff hden_ne)).differentiableWithinAt
  have hP_int : IntervalIntegrable P_fn volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    exact continuous_const.mul
      ((continuous_const.mul
        (AnalyticNumberTheory.continuous_cesaroPerronIntegrand hz_pos hα₁_pos)).sub
        (AnalyticNumberTheory.continuous_cesaroPerronIntegrand hz_pos hσ₁_pos))
  have hF_σ₁_int : IntervalIntegrable (fun t : ℝ ↦ F_M ((σ₁ : ℂ) + t * I)) volume (-T) T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith only [hT2] : -T ≤ T)]
    refine hF_diff.continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro t ht
    refine ⟨by simp [σ₁]; linarith only [hr_pos, hα₁_pos], ?_⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    have htabs := abs_le.mpr ht
    linarith only [htabs]
  set J_pole : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, P_fn t
  set J_rem : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F_M ((σ₁ : ℂ) + t * I)
  have hJ_split : J_trunc = J_pole - J_rem := by
    dsimp only [J_trunc, J_pole, J_rem]
    rw [intervalIntegral.integral_congr (fun t _ ↦ hdecomp_pt t),
      intervalIntegral.integral_sub hP_int hF_σ₁_int, mul_sub]
  -- Step 4: Evaluate `J_pole` up to truncation error `3 * z ^ 2 / T`:
  have hpole_err : ‖(((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole‖ ≤ 3 * z ^ (2 : ℕ) / T := by
    have hii_α := AnalyticNumberTheory.intervalIntegrable_cesaroPerronIntegrand
      hz_pos hα₁_pos (-T) T
    have hii_σ := AnalyticNumberTheory.intervalIntegrable_cesaroPerronIntegrand
      hz_pos hσ₁_pos (-T) T
    have hker_α : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, AnalyticNumberTheory.cesaroPerronIntegrand z α₁ t) = ((z - 1 : ℝ) : ℂ) := by
      rw [AnalyticNumberTheory.cesaroPerron_kernel z α₁ hz_pos hα₁_pos, ite_eq_left hz1]
    have hker_σ : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t) = ((z - 1 : ℝ) : ℂ) := by
      rw [AnalyticNumberTheory.cesaroPerron_kernel z σ₁ hz_pos hσ₁_pos, ite_eq_left hz1]
    set Δ_α : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, AnalyticNumberTheory.cesaroPerronIntegrand z α₁ t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, AnalyticNumberTheory.cesaroPerronIntegrand z α₁ t)
    set Δ_σ : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t)
    have hJpole_eq : J_pole = (2 : ℂ)⁻¹ *
        ((z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, AnalyticNumberTheory.cesaroPerronIntegrand z α₁ t) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, AnalyticNumberTheory.cesaroPerronIntegrand z σ₁ t)) := by
      dsimp only [J_pole, P_fn]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hii_α.const_mul _) hii_σ,
        intervalIntegral.integral_const_mul]
      ring
    have hdiff_eq : (((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole =
        (2 : ℂ)⁻¹ * ((z : ℂ) * Δ_α - Δ_σ) := by
      calc (((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole
          = (2 : ℂ)⁻¹ * ((z : ℂ) * ((z - 1 : ℝ) : ℂ) - ((z - 1 : ℝ) : ℂ)) - J_pole := by
            push_cast; ring
        _ = (2 : ℂ)⁻¹ * ((z : ℂ) * Δ_α - Δ_σ) := by
            rw [hJpole_eq]; dsimp only [Δ_α, Δ_σ]; rw [hker_α, hker_σ]; ring
    have hΔ_α : ‖(z : ℂ) * Δ_α‖ ≤ z ^ (σ₁ + 1) / (Real.pi * T) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      calc z * ‖Δ_α‖ ≤ z * (z ^ (α₁ + 1) / (Real.pi * T)) :=
            mul_le_mul_of_nonneg_left
              (norm_cesaroPerronIntegrand_tail_le hα₁_pos hz_pos hT_pos) hz_pos.le
        _ = (z * z ^ (α₁ + 1)) / (Real.pi * T) := by ring
        _ = z ^ (σ₁ + 1) / (Real.pi * T) := by
            congr 1
            have h1 : σ₁ + 1 = (α₁ + 1) + 1 := by dsimp only [σ₁]; ring
            conv_rhs => rw [h1, Real.rpow_add hz_pos, Real.rpow_one, mul_comm]
    have hΔ_σ : ‖Δ_σ‖ ≤ z ^ (σ₁ + 1) / (Real.pi * T) :=
      norm_cesaroPerronIntegrand_tail_le hσ₁_pos hz_pos hT_pos
    rw [hdiff_eq, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) by norm_num]
    have h1 := (norm_sub_le ((z : ℂ) * Δ_α) Δ_σ).trans (add_le_add hΔ_α hΔ_σ)
    have hpi1 : 1 ≤ Real.pi := le_trans one_le_two Real.two_le_pi
    have hdiv : z ^ (σ₁ + 1) / (Real.pi * T) ≤ 3 * z ^ (2 : ℕ) / T := by
      calc z ^ (σ₁ + 1) / (Real.pi * T)
          ≤ z ^ (σ₁ + 1) / (1 * T) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hz_pos.le _) (by positivity)
              (mul_le_mul_of_nonneg_right hpi1 hT_pos.le)
        _ = z ^ (σ₁ + 1) / T := by rw [one_mul]
        _ ≤ 3 * z ^ (2 : ℕ) / T := div_le_div_of_nonneg_right hz_σ₁ hT_pos.le
    linarith only [h1, hdiv]
  -- Step 5: Bound `‖J_rem‖` via Cauchy–Goursat on `[σ₀, σ₁] × [-T, T]`:
  have hrem_err : ‖J_rem‖ ≤
      z ^ (2 : ℕ) * (C_ld * L_H ^ (2 : ℕ) / T + 2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4)) := by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F_M ⟨σ₀, -T⟩ ⟨σ₁, T⟩ (hF_diff.mono fun w hw ↦ by
        have hw1 := hw.1; rw [Set.uIcc_of_le hσ₀_lt_σ₁.le] at hw1
        have hw2 := hw.2; rw [Set.uIcc_of_le (by linarith only [hT2] : -T ≤ T)] at hw2
        refine ⟨by dsimp only [σ₀] at hw1; linarith only [hw1.1, hr_pos], ?_⟩
        have htabs := abs_le.mpr hw2
        linarith only [htabs])
    simp only [smul_eq_mul] at hrect
    have hshift : I * ∫ t in (-T)..T, F_M ((σ₁ : ℂ) + (t : ℂ) * I) =
        I * (∫ t in (-T)..T, F_M ((σ₀ : ℂ) + (t : ℂ) * I)) +
          (∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
      linear_combination hrect
    have hnorm_rhs : ‖∫ t in (-T)..T, F_M ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        ‖∫ t in (-T)..T, F_M ((σ₀ : ℂ) + (t : ℂ) * I)‖ +
          ‖∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + (T : ℂ) * I)‖ +
          ‖∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
      have hI : ‖∫ t in (-T)..T, F_M ((σ₁ : ℂ) + (t : ℂ) * I)‖ =
          ‖I * ∫ t in (-T)..T, F_M ((σ₁ : ℂ) + (t : ℂ) * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      rw [hI, hshift]
      have h1 := norm_sub_le
        (I * (∫ t in (-T)..T, F_M ((σ₀ : ℂ) + (t : ℂ) * I)) +
          ∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + (T : ℂ) * I))
        (∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))
      have h2 := norm_add_le (I * ∫ t in (-T)..T, F_M ((σ₀ : ℂ) + (t : ℂ) * I))
        (∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + (T : ℂ) * I))
      rw [norm_mul, Complex.norm_I, one_mul] at h2
      linarith only [h1, h2]
    have hv_le : ‖∫ t in (-T)..T, F_M ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        4 * Real.pi * C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4) := by
      set K_v : ℝ := 4 * C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4)
      have hK_v_nn : 0 ≤ K_v := by dsimp only [K_v]; positivity
      have hz_σ₀ : z ^ (σ₀ + 1) = z ^ (2 : ℕ) * z ^ (-r / 4) := by
        have : σ₀ + 1 = (2 : ℝ) + (-r / 4) := by dsimp only [σ₀]; ring
        rw [this, Real.rpow_add hz_pos, Real.rpow_two]
      have hcont_inv : Continuous fun x : ℝ ↦ (1 + x ^ (2 : ℕ))⁻¹ :=
        Continuous.inv₀ (f := fun x : ℝ ↦ 1 + x ^ (2 : ℕ))
          (continuous_const.add (continuous_id'.pow 2)) (fun x ↦ by positivity)
      have hg_ii : IntervalIntegrable (fun t : ℝ ↦ K_v * (1 + t ^ (2 : ℕ))⁻¹) volume (-T) T :=
        (hcont_inv.intervalIntegrable (μ := volume) (-T) T).const_mul K_v
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hT2] : -T ≤ T)
        (f := fun t : ℝ ↦ F_M ((σ₀ : ℂ) + (t : ℂ) * I))
        (g := fun t : ℝ ↦ K_v * (1 + t ^ (2 : ℕ))⁻¹)
        (Filter.Eventually.of_forall fun t ht ↦ by
          have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
          have hre_t : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
          have him_t : ((σ₀ : ℂ) + (t : ℂ) * I).im = t := by simp
          have hld_t := hld_M ((σ₀ : ℂ) + (t : ℂ) * I)
            (by rw [hre_t])
            (by rw [hre_t]; dsimp only [σ₀]; linarith only [hr_pos])
            (by rw [him_t]; exact ht_abs)
          have hces_t := AnalyticNumberTheory.norm_cesaroPerronIntegrand_le hz_pos hσ₀_pos t
          have hden : (σ₀ ^ 2 + t ^ 2)⁻¹ ≤ 4 * (1 + t ^ (2 : ℕ))⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hσ₀_ge_half, sq_nonneg t]
          have hFM_eq : F_M ((σ₀ : ℂ) + (t : ℂ) * I) =
              logDeriv (dedekindZetaMulSubOne M) ((σ₀ : ℂ) + (t : ℂ) * I) *
                AnalyticNumberTheory.cesaroPerronIntegrand z σ₀ t := by
            dsimp only [F_M]
            rw [AnalyticNumberTheory.cesaroPerronIntegrand_def]
          rw [hFM_eq, norm_mul]
          calc ‖logDeriv (dedekindZetaMulSubOne M) ((σ₀ : ℂ) + (t : ℂ) * I)‖ *
                ‖AnalyticNumberTheory.cesaroPerronIntegrand z σ₀ t‖
              ≤ (C_ld * L_H ^ (2 : ℕ)) * (z ^ (σ₀ + 1) / (σ₀ ^ 2 + t ^ 2)) :=
                mul_le_mul hld_t hces_t (norm_nonneg _) (by positivity)
            _ = (C_ld * L_H ^ (2 : ℕ) * z ^ (σ₀ + 1)) * (σ₀ ^ 2 + t ^ 2)⁻¹ := by ring
            _ ≤ (C_ld * L_H ^ (2 : ℕ) * z ^ (σ₀ + 1)) * (4 * (1 + t ^ (2 : ℕ))⁻¹) :=
                mul_le_mul_of_nonneg_left hden (by positivity)
            _ = K_v * (1 + t ^ (2 : ℕ))⁻¹ := by dsimp only [K_v]; rw [hz_σ₀]; ring)
        hg_ii
      have harc : ∫ t in (-T)..T, (1 + t ^ (2 : ℕ))⁻¹ = Real.arctan T - Real.arctan (-T) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ by simpa [one_div] using Real.hasDerivAt_arctan t)
          (hcont_inv.intervalIntegrable (-T) T)
      have harc_le : Real.arctan T - Real.arctan (-T) ≤ Real.pi := by
        linarith only [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan (-T)]
      rw [intervalIntegral.integral_const_mul, harc] at h1
      calc ‖∫ t in (-T)..T, F_M ((σ₀ : ℂ) + (t : ℂ) * I)‖
          ≤ K_v * (Real.arctan T - Real.arctan (-T)) := h1
        _ ≤ K_v * Real.pi := mul_le_mul_of_nonneg_left harc_le hK_v_nn
        _ = 4 * Real.pi * C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4) := by
            dsimp only [K_v]; ring
    have hh_le : ∀ u : ℝ, |u| = T →
        ‖∫ σ in σ₀..σ₁, F_M ((σ : ℂ) + (u : ℂ) * I)‖ ≤
          3 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T) := by
      intro u hu
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun σ : ℝ ↦ F_M ((σ : ℂ) + (u : ℂ) * I))
        (C := 3 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T))
        (a := σ₀) (b := σ₁) fun σ hσ ↦ by
          rw [Set.uIoc_of_le hσ₀_lt_σ₁.le] at hσ
          set w : ℂ := (σ : ℂ) + (u : ℂ) * I
          have hld_w := hld_M w
            (by have : w.re = σ := by simp [w]
                rw [this]; change 1 - r / 4 ≤ σ; dsimp only [σ₀] at hσ; linarith only [hσ.1])
            (by have : w.re = σ := by simp [w]
                rw [this]; change σ ≤ 1 + r / 2; dsimp only [σ₁] at hσ
                linarith only [hσ.2, hα₁_le_r2])
            (by simp [w, hu])
          have hpow_w : ‖(z : ℂ) ^ (w + 1)‖ ≤ 3 * z ^ (2 : ℕ) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]
            have hre_w : (w + 1).re ≤ σ₁ + 1 := by simp [w]; linarith only [hσ.2]
            exact (Real.rpow_le_rpow_of_exponent_le hz1 hre_w).trans hz_σ₁
          have hden_w : T ≤ ‖w * (w + 1)‖ := by
            rw [norm_mul]
            have him1 : T ≤ ‖w‖ := by
              have : |w.im| = T := by simp [w, hu]
              rw [← this]; exact Complex.abs_im_le_norm w
            have him2 : 1 ≤ ‖w + 1‖ := by
              have him_eq : |(w + 1).im| = T := by simp [w, hu]
              have hle := Complex.abs_im_le_norm (w + 1)
              linarith only [him_eq, hle, hT2]
            nlinarith only [him1, him2, hT2]
          dsimp only [F_M]
          change ‖logDeriv (dedekindZetaMulSubOne M) w * ((z : ℂ) ^ (w + 1) / (w * (w + 1)))‖ ≤ _
          rw [norm_mul, norm_div]
          calc ‖logDeriv (dedekindZetaMulSubOne M) w‖ * (‖(z : ℂ) ^ (w + 1)‖ / ‖w * (w + 1)‖)
              ≤ (C_ld * L_H ^ (2 : ℕ)) * (3 * z ^ (2 : ℕ) / T) :=
                mul_le_mul hld_w (div_le_div₀ (by positivity) hpow_w hT_pos hden_w)
                  (by positivity) (by positivity)
            _ = 3 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T) := by ring
      have hlen : |σ₁ - σ₀| ≤ 1 := by
        rw [abs_of_pos (sub_pos.mpr hσ₀_lt_σ₁)]
        dsimp only [σ₁, σ₀]; linarith only [hα₁_le_r2, hr_le]
      exact h1.trans (mul_le_of_le_one_right (by positivity) hlen)
    have hh_top := hh_le T (abs_of_pos hT_pos)
    have hh_bot := hh_le (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    dsimp only [J_rem]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have h6pi : (2 * Real.pi)⁻¹ * 6 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith only [hpi3]
    have h4pi : (2 * Real.pi)⁻¹ * (4 * Real.pi) = 2 := by
      field_simp [Real.pi_pos.ne']; ring
    have htot_int : ‖∫ t in (-T)..T, F_M ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        4 * Real.pi * C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4) +
          6 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T) := by
      linarith only [hnorm_rhs, hv_le, hh_top, hh_bot]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F_M ((σ₁ : ℂ) + (t : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ *
            (4 * Real.pi * C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4) +
              6 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T)) :=
          mul_le_mul_of_nonneg_left htot_int (by positivity)
      _ = ((2 * Real.pi)⁻¹ * (4 * Real.pi)) *
            (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4)) +
          ((2 * Real.pi)⁻¹ * 6) * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T) := by ring
      _ ≤ 2 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) * z ^ (-r / 4)) +
          1 * (C_ld * L_H ^ (2 : ℕ) * z ^ (2 : ℕ) / T) := by
          rw [h4pi]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h6pi (by positivity))
      _ = z ^ (2 : ℕ) * (C_ld * L_H ^ (2 : ℕ) / T +
            2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4)) := by ring
  -- Step 6: Combine all bounds by triangle inequality:
  have hmain_diff : ((cesaroPsi M z : ℝ) : ℂ) - ((z ^ (2 : ℕ) / 2 : ℝ) : ℂ) =
      (((cesaroPsi M z : ℝ) : ℂ) - J_trunc) -
        ((((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole) -
        J_rem +
        ((((z - 1) ^ (2 : ℕ) / 2 - z ^ (2 : ℕ) / 2 : ℝ)) : ℂ) := by
    rw [hJ_split]; push_cast; ring
  have hnorm_eq : |cesaroPsi M z - z ^ (2 : ℕ) / 2| =
      ‖((cesaroPsi M z : ℝ) : ℂ) - ((z ^ (2 : ℕ) / 2 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hpoly_diff : ‖((((z - 1) ^ (2 : ℕ) / 2 - z ^ (2 : ℕ) / 2 : ℝ)) : ℂ)‖ ≤ z := by
    have hpoly_eq : (z - 1) ^ (2 : ℕ) / 2 - z ^ (2 : ℕ) / 2 = 1 / 2 - z := by ring
    rw [hpoly_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hz4]
  rw [hnorm_eq, hmain_diff]
  have htri1 := norm_add_le
    ((((cesaroPsi M z : ℝ) : ℂ) - J_trunc) -
      ((((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole) - J_rem)
    ((((z - 1) ^ (2 : ℕ) / 2 - z ^ (2 : ℕ) / 2 : ℝ)) : ℂ)
  have htri2 := norm_sub_le
    ((((cesaroPsi M z : ℝ) : ℂ) - J_trunc) -
      ((((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole)) J_rem
  have htri3 := norm_sub_le (((cesaroPsi M z : ℝ) : ℂ) - J_trunc)
    ((((z - 1) ^ (2 : ℕ) / 2 : ℝ) : ℂ) - J_pole)
  have h3_le : (3 : ℝ) ≤ C_ld * L_H ^ (2 : ℕ) := by nlinarith only [hC_ld, hLH_ge3]
  have halg : (3 * z ^ (2 : ℕ) / T) * (Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ)) +
      3 * z ^ (2 : ℕ) / T +
      z ^ (2 : ℕ) * (C_ld * L_H ^ (2 : ℕ) / T + 2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4)) + z ≤
      z + z ^ (2 : ℕ) *
        ((3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) / T +
          2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4)) := by
    have hnum : 3 * (Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ)) + 3 +
        C_ld * L_H ^ (2 : ℕ) ≤
        3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ) := by
      have hdiff : (3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) -
          (3 * (Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ)) + 3 + C_ld * L_H ^ (2 : ℕ)) =
          C_ld * L_H ^ (2 : ℕ) - 3 := by ring
      linarith only [h3_le, hdiff]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (sq_nonneg z)) hT_pos.le
    have hrew1 : (3 * z ^ (2 : ℕ) / T) * (Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ)) +
        3 * z ^ (2 : ℕ) / T + z ^ (2 : ℕ) * (C_ld * L_H ^ (2 : ℕ) / T) =
        z ^ (2 : ℕ) * (3 * (Real.log z + (2 / c_zf + C_ld) * L_H ^ (2 : ℕ)) + 3 +
          C_ld * L_H ^ (2 : ℕ)) / T := by ring
    have hrew2 : z ^ (2 : ℕ) * (3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) / T =
        z ^ (2 : ℕ) * ((3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) / T) :=
      mul_div_assoc _ _ _
    linarith only [hdiv, hrew1, hrew2]
  have hneg_r : -r / 4 =
      -(c_zf / Real.log (((NumberField.discr M).natAbs : ℝ) * (T + 20))) / 4 := rfl
  rw [← hneg_r]
  linarith only [htri1, htri2, htri3, htail_M, hpole_err, hrem_err, hpoly_diff, halg]

private theorem exists_primePsi_sub_self_le (d : ℕ) (hd : 1 ≤ d)
    {c_real : ℝ} (hc_real : 0 < c_real) (hc_le : c_real ≤ 1 / 8) :
    ∃ (c_sw Y_sw : ℝ), 0 < c_sw ∧ 16 ≤ Y_sw ∧
      ∀ (M : Type*) [Field M] [NumberField M], Module.finrank ℚ M = d →
        (∀ β : ℝ,
          1 - c_real / Real.log (max 3 ((NumberField.discr M).natAbs : ℝ)) ≤ β →
          β < 1 → dedekindZetaCont M (β : ℂ) ≠ 0) →
        ∀ {y : ℝ}, Y_sw ≤ y →
          Real.log (((NumberField.discr M).natAbs : ℝ)) ≤
            3 * c_sw * Real.sqrt (Real.log y) →
          |TauCeti.primePsi M Set.univ y - y| ≤
            y * Real.exp (-c_sw * Real.sqrt (Real.log y)) := by
  obtain ⟨c_zf, C_ld, hc_zf_pos, hc_zf_le, hC_ld1, hzf_ld⟩ :=
    exists_zeroFree_and_logDeriv_bound d hd hc_real hc_le
  have hC_ld_pos : 0 < C_ld := lt_of_lt_of_le zero_lt_one hC_ld1
  set a : ℝ := Real.sqrt c_zf / 5
  set c_sw : ℝ := a / 3
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hc_sw_pos : 0 < c_sw := by dsimp only [c_sw]; positivity
  have ha_le : a ≤ 1 / 20 := by
    have hs : Real.sqrt c_zf ≤ 1 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hc_zf_le]
    dsimp only [a]; linarith only [hs]
  have ha_sq : 25 * a ^ (2 : ℕ) = c_zf := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt hc_zf_pos.le]; ring
  set C_poly : ℝ := 2 + 4 * (6 + (6 / c_zf + 7 * C_ld))
  have hlim0 : Tendsto (fun y : ℝ ↦
      C_poly * Real.log y * Real.exp (-c_sw * Real.sqrt (Real.log y))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun u : ℝ ↦ C_poly * u ^ (2 : ℕ) * Real.exp (-c_sw * u)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Tendsto.const_mul_atTop hc_sw_pos tendsto_id)
      have h2 := h1.const_mul (C_poly / c_sw ^ (2 : ℕ))
      rw [mul_zero] at h2
      refine h2.congr fun u ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      field_simp [hc_sw_pos.ne']
    refine (hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
    dsimp only [Function.comp_def]
    rw [Real.sq_sqrt (Real.log_nonneg hy1)]
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim0).2 (1 / 4) (by norm_num))
  set Y_sw : ℝ := max (max 16 Y₀) (Real.exp ((4 / c_sw) ^ (2 : ℕ)))
  refine ⟨c_sw, Y_sw, hc_sw_pos, (le_max_left 16 Y₀).trans (le_max_left _ _),
    fun M _ _ hfin hno_real y hy hlogD ↦ ?_⟩
  have hy16 : 16 ≤ y := ((le_max_left 16 Y₀).trans (le_max_left _ _)).trans hy
  have hy_pos : 0 < y := by linarith only [hy16]
  have hyY₀ : Y₀ ≤ y := ((le_max_right 16 Y₀).trans (le_max_left _ _)).trans hy
  have hy_exp : Real.exp ((4 / c_sw) ^ (2 : ℕ)) ≤ y := (le_max_right _ _).trans hy
  have hpoly_small : C_poly * Real.log y * Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤ 1 / 4 :=
    (hY₀ y hyY₀).le
  have hlogy_ge : (4 / c_sw) ^ (2 : ℕ) ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy_exp
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hlogy_ge
  have hsqrt_ge : 4 / c_sw ≤ Real.sqrt (Real.log y) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / c_sw)]
    exact Real.sqrt_le_sqrt hlogy_ge
  have hcsw_sqrt : 4 ≤ c_sw * Real.sqrt (Real.log y) := by
    have := mul_le_mul_of_nonneg_left hsqrt_ge hc_sw_pos.le
    rwa [mul_div_cancel₀ _ hc_sw_pos.ne'] at this
  have ha_sqrt : 12 ≤ a * Real.sqrt (Real.log y) := by
    dsimp only [c_sw] at hcsw_sqrt; linarith only [hcsw_sqrt]
  have hlogy_ge4 : 4 ≤ Real.log y := by
    have hsq2 : 2 ≤ Real.sqrt (Real.log y) := by
      have hc1 : c_sw ≤ 1 := by dsimp only [c_sw]; linarith only [ha_le]
      nlinarith only [hc1, hcsw_sqrt, Real.sqrt_nonneg (Real.log y)]
    nlinarith only [hsq2, Real.sq_sqrt hlogy_pos.le]
  set T : ℝ := Real.exp (a * Real.sqrt (Real.log y))
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT20 : 20 ≤ T := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have he5 : (32 : ℝ) ≤ Real.exp 5 := by
      have hp : (2 : ℝ) ^ (5 : ℕ) ≤ (Real.exp 1) ^ (5 : ℕ) := pow_le_pow_left₀ zero_le_two he1 5
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    have h5T : Real.exp 5 ≤ T := Real.exp_le_exp.mpr (by linarith only [ha_sqrt])
    linarith only [he5, h5T]
  have hT2 : 2 ≤ T := by linarith only [hT20]
  obtain ⟨hzf_M, hld_M⟩ := hzf_ld M hfin hno_real hT2
  set D : ℝ := ((NumberField.discr M).natAbs : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
  set L_H : ℝ := Real.log (D * (T + 20))
  have hLH_le : L_H ≤ 3 * a * Real.sqrt (Real.log y) := by
    have hDT_le : D * (T + 20) ≤ 2 * D * T := by nlinarith only [hD_pos, hT20]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hlogD' : Real.log D ≤ a * Real.sqrt (Real.log y) := by
      dsimp only [c_sw] at hlogD; linarith only [hlogD]
    calc L_H ≤ Real.log (2 * D * T) := Real.log_le_log (by positivity) hDT_le
      _ = Real.log 2 + Real.log D + Real.log T := by
          rw [Real.log_mul (by positivity) hT_pos.ne',
            Real.log_mul two_ne_zero hD_pos.ne']
      _ = Real.log 2 + Real.log D + a * Real.sqrt (Real.log y) := by
          rw [show Real.log T = a * Real.sqrt (Real.log y) from Real.log_exp _]
      _ ≤ 3 * a * Real.sqrt (Real.log y) := by linarith only [hlog2, hlogD', ha_sqrt]
  have hLH_ge3 : 3 ≤ L_H := by
    dsimp only [L_H]
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he1 : Real.exp 1 < 28 / 10 := by linarith only [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 < (28 / 10 : ℝ) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero M))
    norm_num at he3; nlinarith only [hD1, hT20, he3]
  have hLH_sq_le : L_H ^ (2 : ℕ) ≤ Real.log y := by
    have h1 : L_H ^ (2 : ℕ) ≤ (3 * a * Real.sqrt (Real.log y)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hLH_ge3]) hLH_le 2
    have h2 : (3 * a * Real.sqrt (Real.log y)) ^ (2 : ℕ) = 9 * a ^ (2 : ℕ) * Real.log y := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlogy_pos.le]; ring
    have h9a : 9 * a ^ (2 : ℕ) ≤ 1 := by nlinarith only [ha_le, ha_pos]
    nlinarith only [h1, h2, h9a, hlogy_pos]
  set R : ℝ := (1 / 4 : ℝ) * y ^ (2 : ℕ) * Real.exp (-2 * c_sw * Real.sqrt (Real.log y))
  have hces_bd : ∀ z : ℝ, y / 2 ≤ z → z ≤ 2 * y →
      |cesaroPsi M z - z ^ (2 : ℕ) / 2| ≤ R := by
    intro z hz_lo hz_hi
    have hz4 : 4 ≤ z := by linarith only [hy16, hz_lo]
    have hz_pos : 0 < z := by linarith only [hz4]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hlogz_lo : (1 / 2 : ℝ) * Real.log y ≤ Real.log z := by
      have h1 : Real.log (y / 2) ≤ Real.log z := Real.log_le_log (by positivity) hz_lo
      rw [Real.log_div hy_pos.ne' two_ne_zero] at h1
      linarith only [h1, hlog2, hlogy_ge4]
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (by positivity) hlogz_lo
    have hlogz_hi : Real.log z ≤ 2 * Real.log y := by
      have h1 : Real.log z ≤ Real.log (2 * y) := Real.log_le_log hz_pos hz_hi
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
      linarith only [h1, hlog2, hlogy_ge4]
    set r : ℝ := c_zf / L_H
    have hr_logz : a * Real.sqrt (Real.log y) ≤ (r / 4) * Real.log z := by
      have hsqrt_pos : 0 < Real.sqrt (Real.log y) := Real.sqrt_pos.mpr hlogy_pos
      have hr_lb : (25 / 3 : ℝ) * a / Real.sqrt (Real.log y) ≤ r := by
        dsimp only [r]
        calc (25 / 3 : ℝ) * a / Real.sqrt (Real.log y)
            = c_zf / (3 * a * Real.sqrt (Real.log y)) := by
              rw [← ha_sq]; field_simp [ha_pos.ne', hsqrt_pos.ne']
          _ ≤ c_zf / L_H :=
              div_le_div_of_nonneg_left hc_zf_pos.le (by linarith only [hLH_ge3]) hLH_le
      calc a * Real.sqrt (Real.log y)
          ≤ (25 / 24 : ℝ) * a * Real.sqrt (Real.log y) := by
            have := mul_pos ha_pos hsqrt_pos
            linarith only [this]
        _ = (((25 / 3 : ℝ) * a / Real.sqrt (Real.log y)) / 4) * ((1 / 2 : ℝ) * Real.log y) := by
            field_simp [hsqrt_pos.ne']
            rw [Real.sq_sqrt hlogy_pos.le]
            ring
        _ ≤ (r / 4) * Real.log z :=
            mul_le_mul (div_le_div_of_nonneg_right hr_lb (by norm_num)) hlogz_lo
              (by positivity) (div_nonneg (div_nonneg hc_zf_pos.le (by linarith only [hLH_ge3]))
                (by norm_num))
    have hz_rpow : z ^ (-r / 4) ≤ Real.exp (-a * Real.sqrt (Real.log y)) := by
      rw [Real.rpow_def_of_pos hz_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hr_logz])
    have hinv_T : 1 / T = Real.exp (-a * Real.sqrt (Real.log y)) := by
      dsimp only [T]; rw [one_div, ← Real.exp_neg, neg_mul]
    have hz_lin : z ≤ 2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y)) := by
      have ha_le_logy : a * Real.sqrt (Real.log y) ≤ Real.log y := by
        have h1_sq : 1 ≤ Real.sqrt (Real.log y) := by
          have := mul_le_mul_of_nonneg_right ha_le (Real.sqrt_nonneg (Real.log y))
          linarith only [this, ha_sqrt]
        have h1 : Real.sqrt (Real.log y) ≤ Real.log y := by
          calc Real.sqrt (Real.log y) = 1 * Real.sqrt (Real.log y) := (one_mul _).symm
            _ ≤ Real.sqrt (Real.log y) * Real.sqrt (Real.log y) :=
                mul_le_mul_of_nonneg_right h1_sq (Real.sqrt_nonneg _)
            _ = Real.log y := Real.mul_self_sqrt hlogy_pos.le
        calc a * Real.sqrt (Real.log y)
            ≤ 1 * Real.log y :=
              mul_le_mul (by linarith only [ha_le]) h1 (Real.sqrt_nonneg _) zero_le_one
          _ = Real.log y := one_mul _
      have hexp_le_y : Real.exp (a * Real.sqrt (Real.log y)) ≤ y :=
        (Real.exp_le_exp.mpr ha_le_logy).trans_eq (Real.exp_log hy_pos)
      have h1_le : 1 ≤ y * Real.exp (-a * Real.sqrt (Real.log y)) := by
        rw [neg_mul, Real.exp_neg]
        exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by rwa [one_mul])
      calc z ≤ 2 * y := hz_hi
        _ = (2 * y) * 1 := (mul_one _).symm
        _ ≤ (2 * y) * (y * Real.exp (-a * Real.sqrt (Real.log y))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = 2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y)) := by ring
    have hz_sq : z ^ (2 : ℕ) ≤ 4 * y ^ (2 : ℕ) :=
      (pow_le_pow_left₀ hz_pos.le hz_hi 2).trans_eq (by ring)
    have hstep0 := abs_cesaroPsi_sub_half_sq_le M hc_zf_pos hc_zf_le hC_ld1 hz4 hT2 hzf_M hld_M
    change |cesaroPsi M z - z ^ (2 : ℕ) / 2| ≤
      z + z ^ (2 : ℕ) *
        ((3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) / T +
          2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4)) at hstep0
    have hinner_nn : 0 ≤ (3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) / T +
        2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4) :=
      add_nonneg
        (div_nonneg (add_nonneg (by positivity) (by positivity)) hT_pos.le)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hz_pos.le _))
    have hinner :
        (3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ)) / T +
          2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4) ≤
        (6 + (6 / c_zf + 7 * C_ld)) * Real.log y * Real.exp (-a * Real.sqrt (Real.log y)) := by
      rw [div_eq_mul_one_div, hinv_T]
      have h1 : 3 * Real.log z + (6 / c_zf + 5 * C_ld) * L_H ^ (2 : ℕ) ≤
          (6 + (6 / c_zf + 5 * C_ld)) * Real.log y := by
        have hmul := mul_le_mul_of_nonneg_left hLH_sq_le (by positivity : 0 ≤ 6 / c_zf + 5 * C_ld)
        linarith only [hmul, hlogz_hi]
      have h2 : 2 * C_ld * L_H ^ (2 : ℕ) * z ^ (-r / 4) ≤
          (2 * C_ld * Real.log y) * Real.exp (-a * Real.sqrt (Real.log y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLH_sq_le (by positivity)) hz_rpow
          (Real.rpow_nonneg hz_pos.le _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a * Real.sqrt (Real.log y))).le
      linarith only [h2, h3]
    have hexp_split : Real.exp (-a * Real.sqrt (Real.log y)) =
        Real.exp (-c_sw * Real.sqrt (Real.log y)) *
          Real.exp (-2 * c_sw * Real.sqrt (Real.log y)) := by
      rw [← Real.exp_add]
      congr 1; dsimp only [c_sw]; ring
    calc |cesaroPsi M z - z ^ (2 : ℕ) / 2|
        ≤ 2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y)) +
            (4 * y ^ (2 : ℕ)) *
              ((6 + (6 / c_zf + 7 * C_ld)) * Real.log y *
                Real.exp (-a * Real.sqrt (Real.log y))) := by
          refine hstep0.trans (add_le_add hz_lin ?_)
          exact mul_le_mul hz_sq hinner hinner_nn (by positivity)
      _ ≤ y ^ (2 : ℕ) * (C_poly * Real.log y * Real.exp (-a * Real.sqrt (Real.log y))) := by
          have hlin_y : 2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y)) ≤
              2 * y ^ (2 : ℕ) * Real.log y * Real.exp (-a * Real.sqrt (Real.log y)) := by
            calc 2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y))
                = (2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y))) * 1 := (mul_one _).symm
              _ ≤ (2 * y ^ (2 : ℕ) * Real.exp (-a * Real.sqrt (Real.log y))) * Real.log y :=
                  mul_le_mul_of_nonneg_left (by linarith only [hlogy_ge4]) (by positivity)
              _ = 2 * y ^ (2 : ℕ) * Real.log y * Real.exp (-a * Real.sqrt (Real.log y)) := by ring
          have heq_poly : 2 * y ^ (2 : ℕ) * Real.log y * Real.exp (-a * Real.sqrt (Real.log y)) +
              (4 * y ^ (2 : ℕ)) *
                ((6 + (6 / c_zf + 7 * C_ld)) * Real.log y *
                  Real.exp (-a * Real.sqrt (Real.log y))) =
              y ^ (2 : ℕ) * (C_poly * Real.log y * Real.exp (-a * Real.sqrt (Real.log y))) := by
            dsimp only [C_poly]; ring
          linarith only [hlin_y, heq_poly]
      _ = y ^ (2 : ℕ) *
            (C_poly * Real.log y * Real.exp (-c_sw * Real.sqrt (Real.log y))) *
            Real.exp (-2 * c_sw * Real.sqrt (Real.log y)) := by
          rw [hexp_split]; ring
      _ ≤ R := by
          dsimp only [R]
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly_small (sq_nonneg y))
            (Real.exp_pos (-2 * c_sw * Real.sqrt (Real.log y))).le
          linarith only [hmul]
  set h : ℝ := y * Real.exp (-c_sw * Real.sqrt (Real.log y))
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le_half : h ≤ y / 2 := by
    have hexp2 : 2 ≤ Real.exp (c_sw * Real.sqrt (Real.log y)) := by
      have h1 := Real.add_one_le_exp (c_sw * Real.sqrt (Real.log y))
      linarith only [h1, hcsw_sqrt]
    have hinv_half : Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤ 1 / 2 := by
      rw [neg_mul, Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ two_pos hexp2
    dsimp only [h]
    calc y * Real.exp (-c_sw * Real.sqrt (Real.log y))
        ≤ y * (1 / 2) := mul_le_mul_of_nonneg_left hinv_half hy_pos.le
      _ = y / 2 := by ring
  have hsand := abs_primePsi_sub_self_le_of_cesaroPsi M hh_pos
    (by linarith only [hy16, hh_le_half])
    (hces_bd (y - h) (by linarith only [hh_le_half]) (by linarith only [hy_pos, hh_pos]))
    (hces_bd y (by linarith only [hy_pos]) (by linarith only [hy_pos]))
    (hces_bd (y + h) (by linarith only [hy_pos, hh_pos]) (by linarith only [hy_pos, hh_le_half]))
  refine hsand.trans_eq ?_
  dsimp only [h, R]
  have hexp_sq : Real.exp (-2 * c_sw * Real.sqrt (Real.log y)) =
      Real.exp (-c_sw * Real.sqrt (Real.log y)) *
        Real.exp (-c_sw * Real.sqrt (Real.log y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_sq]
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have he_ne : Real.exp (-c_sw * Real.sqrt (Real.log y)) ≠ 0 := (Real.exp_pos _).ne'
  generalize Real.exp (-c_sw * Real.sqrt (Real.log y)) = e at he_ne ⊢
  field_simp [hy_ne, he_ne]
  ring

private theorem exists_kummer_prime_sum_le (ℓ : ℕ) (hℓ : ℓ.Prime) (hodd : Odd ℓ) :
    ∃ (c_kum : ℝ), 0 < c_kum ∧ ∀ᶠ x : ℝ in atTop,
      ∀ u : ℕ, u ≠ 0 → (¬ ∃ m : ℕ, m ^ ℓ = u) →
        (u : ℝ) ≤ (Real.log x) ^ (8 * ℓ) →
        |∑ p ∈ (primesCongruentOneBelow ℓ x).filter (fun p ↦ ⌊Real.sqrt x⌋₊ < p),
            ((ℓ : ℝ) * powResInd ℓ p u - 1)| ≤
          7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ3 : 3 ≤ ℓ := by
    rcases hodd with ⟨k, hk⟩; have := hℓ.two_le; omega
  obtain ⟨c_real, hc_real_pos, hc_real_le, hno_K, hno_L⟩ :=
    exists_no_real_zero_cyc_and_kummer ℓ hodd
  obtain ⟨c_swK, Y_swK, hc_swK_pos, _, hswK⟩ :=
    exists_primePsi_sub_self_le (ℓ - 1) (by omega) hc_real_pos hc_real_le
  obtain ⟨c_swL, Y_swL, hc_swL_pos, _, hswL⟩ :=
    exists_primePsi_sub_self_le ((ℓ - 1) * ℓ) (Nat.mul_pos (by omega) (by omega))
      hc_real_pos hc_real_le
  set c_0 : ℝ := min c_swK c_swL
  have hc_0_pos : 0 < c_0 := lt_min hc_swK_pos hc_swL_pos
  set c_kum : ℝ := c_0 / 2
  have hc_kum_pos : 0 < c_kum := half_pos hc_0_pos
  let K := CyclotomicField ℓ ℚ
  set D_K : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hDK_pos : 0 < D_K := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  set C_DL : ℝ := D_K ^ ℓ * ((ℓ : ℝ) ^ ℓ) ^ (ℓ - 1)
  have hCDL_pos : 0 < C_DL := by dsimp [C_DL]; positivity
  set N_deg : ℕ := 8 * ℓ * (ℓ - 1) * (ℓ - 1)
  -- Eventual growth conditions on `x`:
  have hev_sqrt_Y : ∀ᶠ x : ℝ in atTop, max 16 (max Y_swK Y_swL) ≤ Real.sqrt x :=
    (Real.tendsto_sqrt_atTop.eventually_ge_atTop _)
  have hev_discr : ∀ᶠ x : ℝ in atTop,
      max (Real.log D_K) (Real.log C_DL + (N_deg : ℝ) * Real.log (Real.log x)) ≤
        (3 * c_0 / 2) * Real.sqrt (Real.log x) := by
    have hlim : Tendsto (fun x : ℝ ↦
        (Real.log C_DL + (N_deg : ℝ) * Real.log (Real.log x)) / Real.sqrt (Real.log x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun v : ℝ ↦ Real.log C_DL / Real.sqrt v) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have h2 : Tendsto (fun v : ℝ ↦ (N_deg : ℝ) * (Real.log v / v ^ (1 / 2 : ℝ)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using
          ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).const_mul
            (N_deg : ℝ)
      have hsum := (h1.add h2).comp Real.tendsto_log_atTop
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      dsimp only [Function.comp_def]
      rw [← Real.sqrt_eq_rpow]
      ring
    have hlimK : Tendsto (fun x : ℝ ↦ Real.log D_K / Real.sqrt (Real.log x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    filter_upwards [(tendsto_order.mp hlim).2 (3 * c_0 / 2) (by positivity),
      (tendsto_order.mp hlimK).2 (3 * c_0 / 2) (by positivity),
      eventually_ge_atTop (Real.exp 1)] with x h1 h2 hx1
    have hsqrt_pos : 0 < Real.sqrt (Real.log x) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
        (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx1))
    exact max_le ((div_lt_iff₀ hsqrt_pos).mp h2).le ((div_lt_iff₀ hsqrt_pos).mp h1).le
  have hev_maxu : ∀ᶠ x : ℝ in atTop,
      max (ℓ : ℝ) ((Real.log x) ^ (8 * ℓ)) < (⌊Real.sqrt x⌋₊ : ℝ) := by
    have hlim : Tendsto (fun x : ℝ ↦ ((Real.log x) ^ (8 * ℓ) + (ℓ : ℝ) + 2) / Real.sqrt x)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / (16 * (ℓ : ℝ)) : ℝ)) ^ (8 * ℓ))
          atTop (𝓝 0) := by
        have h0 := (isLittleO_log_rpow_atTop
          (show (0 : ℝ) < 1 / (16 * (ℓ : ℝ)) by positivity)).tendsto_div_nhds_zero
        simpa [zero_pow (by omega : 8 * ℓ ≠ 0)] using h0.pow (8 * ℓ)
      have h2 : Tendsto (fun x : ℝ ↦ ((ℓ : ℝ) + 2) / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [div_pow, ← Real.rpow_natCast (x ^ _) (8 * ℓ), ← Real.rpow_mul hx0.le]
      have hexp : (1 / (16 * (ℓ : ℝ))) * ((8 * ℓ : ℕ) : ℝ) = 1 / 2 := by
        push_cast; field_simp [(by positivity : (ℓ : ℝ) ≠ 0)]; ring
      rw [hexp, ← Real.sqrt_eq_rpow]
      ring
    filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one,
      eventually_gt_atTop (1 : ℝ)] with x h1 hx1
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlt := (div_lt_iff₀ hsqrt_pos).mp h1
    have hfl : Real.sqrt x - 1 < (⌊Real.sqrt x⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt x)]
    have hlog_nn : 0 ≤ (Real.log x) ^ (8 * ℓ) := pow_nonneg (Real.log_nonneg hx1.le) _
    exact max_lt (by linarith) (by linarith)
  have hev_nonprime : ∀ᶠ x : ℝ in atTop,
      4 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt x * (Real.log x) ^ (2 : ℕ) + 4 * Real.sqrt x ≤
        x * Real.exp (-c_kum * Real.sqrt (Real.log x)) ∧
      (ℓ : ℝ) ≤ x * Real.exp (-c_kum * Real.sqrt (Real.log x)) := by
    have hlim : Tendsto (fun x : ℝ ↦
        (4 * (ℓ : ℝ) ^ (2 : ℕ) * (Real.log x) ^ (2 : ℕ) + 4 + (ℓ : ℝ)) *
          Real.exp (c_kum * Real.sqrt (Real.log x)) / Real.sqrt x) atTop (𝓝 0) := by
      -- Substitute `v = log x`: `exp(c_kum * √v - v / 2) ≤ exp(-v / 4)` for large `v`:
      have hv_lim : Tendsto (fun v : ℝ ↦
          (4 * (ℓ : ℝ) ^ (2 : ℕ) * v ^ (2 : ℕ) + 4 + (ℓ : ℝ)) * Real.exp (-(1 / 4 : ℝ) * v))
          atTop (𝓝 0) := by
        have hp2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) tendsto_id)
        have hp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) tendsto_id)
        have hcomb := (hp2.const_mul (64 * (ℓ : ℝ) ^ (2 : ℕ))).add
          (hp0.const_mul (4 + (ℓ : ℝ)))
        simp only [mul_zero, add_zero] at hcomb
        refine hcomb.congr fun v ↦ ?_
        dsimp only [Function.comp_def, id_eq]
        ring_nf
      refine squeeze_zero_norm' ?_ (hv_lim.comp Real.tendsto_log_atTop)
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (max 1 ((4 * c_kum) ^ (2 : ℕ))), eventually_gt_atTop (0 : ℝ)] with x hv hx0
      have hv1 : 1 ≤ Real.log x := (le_max_left _ _).trans hv
      have hv_ck : (4 * c_kum) ^ (2 : ℕ) ≤ Real.log x := (le_max_right _ _).trans hv
      have hsqrt_le : 4 * c_kum ≤ Real.sqrt (Real.log x) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * c_kum)]
        exact Real.sqrt_le_sqrt hv_ck
      have hexp_le : Real.exp (c_kum * Real.sqrt (Real.log x)) / Real.sqrt x ≤
          Real.exp (-(1 / 4 : ℝ) * Real.log x) := by
        have hsq_exp : Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
        rw [hsq_exp, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hck_le : c_kum * Real.sqrt (Real.log x) ≤ (1 / 4 : ℝ) * Real.log x := by
          calc c_kum * Real.sqrt (Real.log x)
              = (1 / 4 : ℝ) * ((4 * c_kum) * Real.sqrt (Real.log x)) := by ring
            _ ≤ (1 / 4 : ℝ) * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)) (by norm_num)
            _ = (1 / 4 : ℝ) * Real.log x := by rw [Real.mul_self_sqrt (by linarith)]
        linarith
      dsimp only [Function.comp_def]
      rw [Real.norm_of_nonneg (by positivity), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one,
      eventually_ge_atTop (16 : ℝ)] with x h1 hx16
    have hx_pos : 0 < x := by linarith
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hmul := (div_lt_iff₀ hsqrt_pos).mp h1
    have hmul2 : (4 * (ℓ : ℝ) ^ (2 : ℕ) * (Real.log x) ^ (2 : ℕ) + 4 + (ℓ : ℝ)) * Real.sqrt x ≤
        x * Real.exp (-c_kum * Real.sqrt (Real.log x)) := by
      have hexp_inv : Real.exp (-c_kum * Real.sqrt (Real.log x)) =
          (Real.exp (c_kum * Real.sqrt (Real.log x)))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hexp_inv, le_mul_inv_iff₀ (Real.exp_pos _)]
      calc (4 * (ℓ : ℝ) ^ (2 : ℕ) * (Real.log x) ^ (2 : ℕ) + 4 + (ℓ : ℝ)) * Real.sqrt x *
              Real.exp (c_kum * Real.sqrt (Real.log x))
          = ((4 * (ℓ : ℝ) ^ (2 : ℕ) * (Real.log x) ^ (2 : ℕ) + 4 + (ℓ : ℝ)) *
              Real.exp (c_kum * Real.sqrt (Real.log x))) * Real.sqrt x := by ring
        _ ≤ (1 * Real.sqrt x) * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hmul.le hsqrt_pos.le
        _ = x := by rw [one_mul, Real.mul_self_sqrt hx_pos.le]
    have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
      rw [Real.le_sqrt zero_le_one hx_pos.le]; linarith
    constructor
    · have : 0 ≤ (ℓ : ℝ) * Real.sqrt x := by positivity
      linarith
    · calc (ℓ : ℝ) = (ℓ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (ℓ : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_left hsqrt_ge1 (Nat.cast_nonneg ℓ)
        _ ≤ (4 * (ℓ : ℝ) ^ (2 : ℕ) * (Real.log x) ^ (2 : ℕ) + 4 + (ℓ : ℝ)) * Real.sqrt x := by
            have : 0 ≤ (4 * (ℓ : ℝ) ^ (2 : ℕ) * (Real.log x) ^ (2 : ℕ) + 4) * Real.sqrt x := by
              positivity
            linarith
        _ ≤ x * Real.exp (-c_kum * Real.sqrt (Real.log x)) := hmul2
  refine ⟨c_kum, hc_kum_pos, ?_⟩
  filter_upwards [hev_sqrt_Y, hev_discr, hev_maxu, hev_nonprime,
    eventually_ge_atTop (16 : ℝ)] with x hsqrtY hdiscr hmaxu hnonprime hx16 u hu0 hnot hu_log
  have hlog_ge2 : 2 ≤ Real.log x := by
    have he2 : Real.exp 2 ≤ 16 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 16 := by norm_num
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hx16)
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hab_sqrt : Real.sqrt x ≤ x := by
    have h1 : 1 ≤ Real.sqrt x := (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
    calc Real.sqrt x = 1 * Real.sqrt x := (one_mul _).symm
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt (by linarith)
  let L := KummerField ℓ u
  have hfinK : Module.finrank ℚ K = ℓ - 1 := finrank_cyclotomicField_prime ℓ
  obtain ⟨_, _, _, hfinL, _, hdiscrL_nat⟩ := kummerField_setup hu0 hnot
  -- Discriminant bound for `L = KummerField ℓ u`:
  have hlogDL_le : Real.log (((NumberField.discr L).natAbs : ℝ)) ≤
      (3 * c_0 / 2) * Real.sqrt (Real.log x) := by
    have hDL_pos : (0 : ℝ) < ((NumberField.discr L).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
    have hcast : ((NumberField.discr L).natAbs : ℝ) ≤
        D_K ^ ℓ * ((ℓ : ℝ) ^ ℓ * (u : ℝ) ^ (ℓ - 1)) ^ (ℓ - 1) := by
      dsimp only [D_K]
      exact_mod_cast hdiscrL_nat
    have hu_pow : ((u : ℝ) ^ (ℓ - 1)) ^ (ℓ - 1) ≤ (Real.log x) ^ N_deg := by
      rw [← pow_mul]
      calc (u : ℝ) ^ ((ℓ - 1) * (ℓ - 1))
          ≤ ((Real.log x) ^ (8 * ℓ)) ^ ((ℓ - 1) * (ℓ - 1)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg u) hu_log _
        _ = (Real.log x) ^ N_deg := by rw [← pow_mul]; dsimp [N_deg]; ring_nf
    have hDL_ub : ((NumberField.discr L).natAbs : ℝ) ≤ C_DL * (Real.log x) ^ N_deg := by
      calc ((NumberField.discr L).natAbs : ℝ)
          ≤ D_K ^ ℓ * ((ℓ : ℝ) ^ ℓ * (u : ℝ) ^ (ℓ - 1)) ^ (ℓ - 1) := hcast
        _ = C_DL * ((u : ℝ) ^ (ℓ - 1)) ^ (ℓ - 1) := by dsimp [C_DL]; rw [mul_pow]; ring
        _ ≤ C_DL * (Real.log x) ^ N_deg := mul_le_mul_of_nonneg_left hu_pow hCDL_pos.le
    calc Real.log (((NumberField.discr L).natAbs : ℝ))
        ≤ Real.log (C_DL * (Real.log x) ^ N_deg) := Real.log_le_log hDL_pos hDL_ub
      _ = Real.log C_DL + (N_deg : ℝ) * Real.log (Real.log x) := by
          rw [Real.log_mul hCDL_pos.ne' (pow_pos hlog_pos _).ne', Real.log_pow]
      _ ≤ (3 * c_0 / 2) * Real.sqrt (Real.log x) := (le_max_right _ _).trans hdiscr
  -- Siegel–Walfisz bound for `K` and `L` at every `t ∈ [√x, x]`:
  have hpsi_KL : ∀ t : ℝ, Real.sqrt x ≤ t → t ≤ x →
      |TauCeti.primePsi L Set.univ t - t| ≤ t * Real.exp (-c_kum * Real.sqrt (Real.log x)) ∧
      |TauCeti.primePsi K Set.univ t - t| ≤ t * Real.exp (-c_kum * Real.sqrt (Real.log x)) := by
    intro t ht_lo _
    have ht16 : 16 ≤ t := ((le_max_left 16 _).trans hsqrtY).trans ht_lo
    have hlogt_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log t := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) ht_lo
      rw [Real.log_sqrt (by linarith)] at h1; linarith
    have hsqrt_t : (1 / 2 : ℝ) * Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log t) := by
      have h1 : ((1 / 2 : ℝ) * Real.sqrt (Real.log x)) ^ (2 : ℕ) ≤ Real.log t := by
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]; linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log x))]
      exact Real.sqrt_le_sqrt h1
    have hDL_t : Real.log (((NumberField.discr L).natAbs : ℝ)) ≤
        3 * c_swL * Real.sqrt (Real.log t) := by
      have hc0L : c_0 ≤ c_swL := min_le_right _ _
      calc Real.log (((NumberField.discr L).natAbs : ℝ))
          ≤ (3 * c_0 / 2) * Real.sqrt (Real.log x) := hlogDL_le
        _ = 3 * c_0 * ((1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by ring
        _ ≤ 3 * c_swL * Real.sqrt (Real.log t) :=
            mul_le_mul (by linarith) hsqrt_t (by positivity) (by positivity)
    have hDK_t : Real.log D_K ≤ 3 * c_swK * Real.sqrt (Real.log t) := by
      have hc0K : c_0 ≤ c_swK := min_le_left _ _
      calc Real.log D_K ≤ (3 * c_0 / 2) * Real.sqrt (Real.log x) :=
            (le_max_left _ _).trans hdiscr
        _ = 3 * c_0 * ((1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by ring
        _ ≤ 3 * c_swK * Real.sqrt (Real.log t) :=
            mul_le_mul (by linarith) hsqrt_t (by positivity) (by positivity)
    have hbL := hswL L hfinL (hno_L u hu0 hnot)
      (((le_max_right _ _).trans (le_max_right 16 _)).trans (hsqrtY.trans ht_lo)) hDL_t
    have hbK := hswK K hfinK hno_K
      (((le_max_left _ _).trans (le_max_right 16 _)).trans (hsqrtY.trans ht_lo)) hDK_t
    have hexpL : Real.exp (-c_swL * Real.sqrt (Real.log t)) ≤
        Real.exp (-c_kum * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc0L : c_0 ≤ c_swL := min_le_right _ _
      have := mul_le_mul hc0L hsqrt_t (by positivity) hc_swL_pos.le
      dsimp [c_kum]; linarith
    have hexpK : Real.exp (-c_swK * Real.sqrt (Real.log t)) ≤
        Real.exp (-c_kum * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc0K : c_0 ≤ c_swK := min_le_left _ _
      have := mul_le_mul hc0K hsqrt_t (by positivity) hc_swK_pos.le
      dsimp [c_kum]; linarith
    exact ⟨hbL.trans (mul_le_mul_of_nonneg_left hexpL (by linarith)),
      hbK.trans (mul_le_mul_of_nonneg_left hexpK (by linarith))⟩
  -- Define sequence `b` supported on primes `p > ⌊√x⌋₊` with `p % ℓ = 1`:
  let w : ℕ → ℝ := fun p ↦ (ℓ : ℝ) * powResInd ℓ p u - 1
  let b : ℕ → ℝ := fun n ↦
    if n.Prime ∧ ⌊Real.sqrt x⌋₊ < n ∧ n % ℓ = 1 then
      ((ℓ - 1 : ℕ) : ℝ) * w n * Real.log (n : ℝ)
    else 0
  set E : ℝ := x * Real.exp (-c_kum * Real.sqrt (Real.log x))
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hB_zero_sqrt : ∑ k ∈ Finset.Icc 0 ⌊Real.sqrt x⌋₊, b k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hle : k ≤ ⌊Real.sqrt x⌋₊ := (Finset.mem_Icc.mp hk).2
      dsimp [b]; exact ite_eq_right fun h ↦ absurd h.2.1 (not_lt.mpr hle)
  have hB_bound : ∀ t : ℝ, Real.sqrt x ≤ t → t ≤ x →
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, b k| ≤ 3 * E := by
    intro t ht_lo ht_hi
    have ht4 : 4 ≤ t := by linarith [(le_max_left 16 _).trans hsqrtY]
    have hfl_le : ⌊Real.sqrt x⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono ht_lo
    have hsum_b : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, b k =
        ∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊).filter Nat.Prime,
          (TauCeti.primeVonMangoldtCoeff L Set.univ p -
            TauCeti.primeVonMangoldtCoeff K Set.univ p) := by
      have hsplit0 : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, b k =
          ∑ k ∈ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊, b k := by
        have hsub : Finset.Icc 0 ⌊Real.sqrt x⌋₊ ⊆ Finset.Icc 0 ⌊t⌋₊ :=
          Finset.Icc_subset_Icc_right hfl_le
        have hsdiff : Finset.Icc 0 ⌊t⌋₊ \ Finset.Icc 0 ⌊Real.sqrt x⌋₊ =
            Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊ := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [← Finset.sum_sdiff hsub, hsdiff, hB_zero_sqrt, add_zero]
      rw [hsplit0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_gt_fl : ⌊Real.sqrt x⌋₊ < p := (Finset.mem_Ioc.mp hp).1
      by_cases hp_pr : p.Prime
      · have hmax_lt_p : max ℓ u < p := by
          have hp_fl_r : (⌊Real.sqrt x⌋₊ : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp_gt_fl
          have hlt_p : max (ℓ : ℝ) ((Real.log x) ^ (8 * ℓ)) < (p : ℝ) := hmaxu.trans hp_fl_r
          exact max_lt (Nat.cast_lt.mp ((le_max_left _ _).trans_lt hlt_p))
            (Nat.cast_lt.mp (hu_log.trans_lt ((le_max_right _ _).trans_lt hlt_p)))
        rw [ite_eq_left hp_pr, primeVonMangoldtCoeff_kummerField_sub_cycField hu0 hnot hp_pr
          hmax_lt_p]
        dsimp [b]
        by_cases hmod : p % ℓ = 1
        · simp [hp_pr, hp_gt_fl, hmod, w]
        · simp [hp_pr, hp_gt_fl, hmod]
      · simp [b, hp_pr]
    have hprime_diff :
        ∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊).filter Nat.Prime,
          (TauCeti.primeVonMangoldtCoeff L Set.univ p -
            TauCeti.primeVonMangoldtCoeff K Set.univ p) =
        ((TauCeti.primePsi L Set.univ t - t) - (TauCeti.primePsi K Set.univ t - t)) -
        (∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ ¬ n.Prime),
          TauCeti.primeVonMangoldtCoeff L Set.univ n -
         ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ ¬ n.Prime),
          TauCeti.primeVonMangoldtCoeff K Set.univ n) -
        ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          (TauCeti.primeVonMangoldtCoeff L Set.univ p -
            TauCeti.primeVonMangoldtCoeff K Set.univ p) := by
      have hsub_pr : (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime ⊆
          (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
      have hsdiff_pr : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime \
          (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime =
          (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊).filter Nat.Prime := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnot⟩
          exact ⟨⟨Nat.lt_of_not_le fun hle ↦ hnot ⟨⟨h1, hle⟩, hpr⟩, h2⟩, hpr⟩
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          exact ⟨⟨⟨Nat.one_le_of_lt h1, h2⟩, hpr⟩, fun h ↦ Nat.not_le_of_gt h1 h.1.2⟩
      have h1 := Finset.sum_sdiff hsub_pr
        (f := fun p ↦ TauCeti.primeVonMangoldtCoeff L Set.univ p -
          TauCeti.primeVonMangoldtCoeff K Set.univ p)
      rw [hsdiff_pr] at h1
      have hpsiL := primePsi_univ_eq_sum_Icc L t
      rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime] at hpsiL
      have hpsiK := primePsi_univ_eq_sum_Icc K t
      rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime] at hpsiK
      simp only [Finset.sum_sub_distrib] at h1 ⊢
      linarith
    obtain ⟨hL_t0, hK_t0⟩ := hpsi_KL t ht_lo ht_hi
    have hL_t : |TauCeti.primePsi L Set.univ t - t| ≤ E :=
      hL_t0.trans (mul_le_mul_of_nonneg_right ht_hi (Real.exp_pos _).le)
    have hK_t : |TauCeti.primePsi K Set.univ t - t| ≤ E :=
      hK_t0.trans (mul_le_mul_of_nonneg_right ht_hi (Real.exp_pos _).le)
    obtain ⟨hL_sq, hK_sq⟩ := hpsi_KL (Real.sqrt x) le_rfl hab_sqrt
    have hexp_le1 : Real.exp (-c_kum * Real.sqrt (Real.log x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hnp_L : ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ ¬ n.Prime),
        TauCeti.primeVonMangoldtCoeff L Set.univ n ≤
        2 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt x * (Real.log x) ^ (2 : ℕ) := by
      have h1 := sum_nonPrime_primeVonMangoldtCoeff_le L ht4
      rw [hfinL] at h1
      have hdeg : (((ℓ - 1) * ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast (calc (ℓ - 1) * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ (Nat.sub_le ℓ 1)
          _ = ℓ ^ 2 := (sq ℓ).symm)
      have hsq_le : Real.sqrt t ≤ Real.sqrt x := Real.sqrt_le_sqrt ht_hi
      have hlog_le : Real.log t ≤ Real.log x := Real.log_le_log (by linarith) ht_hi
      have hp : (Real.log t) ^ (2 : ℕ) ≤ (Real.log x) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
      calc _ ≤ 2 * (((ℓ - 1) * ℓ : ℕ) : ℝ) * Real.sqrt t * (Real.log t) ^ (2 : ℕ) := h1
        _ ≤ 2 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt t * (Real.log t) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdeg zero_le_two) (Real.sqrt_nonneg t)) (by positivity)
        _ ≤ 2 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt x * (Real.log x) ^ (2 : ℕ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hp
              (by positivity) (by positivity)
    have hnp_K : ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ ¬ n.Prime),
        TauCeti.primeVonMangoldtCoeff K Set.univ n ≤
        2 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt x * (Real.log x) ^ (2 : ℕ) := by
      have h1 := sum_nonPrime_primeVonMangoldtCoeff_le K ht4
      rw [hfinK] at h1
      have hdeg : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast ((Nat.sub_le ℓ 1).trans (Nat.le_self_pow two_ne_zero ℓ))
      have hsq_le : Real.sqrt t ≤ Real.sqrt x := Real.sqrt_le_sqrt ht_hi
      have hlog_le : Real.log t ≤ Real.log x := Real.log_le_log (by linarith) ht_hi
      have hp : (Real.log t) ^ (2 : ℕ) ≤ (Real.log x) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
      calc _ ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) * Real.sqrt t * (Real.log t) ^ (2 : ℕ) := h1
        _ ≤ 2 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt t * (Real.log t) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdeg zero_le_two) (Real.sqrt_nonneg t)) (by positivity)
        _ ≤ 2 * (ℓ : ℝ) ^ (2 : ℕ) * Real.sqrt x * (Real.log x) ^ (2 : ℕ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hp
              (by positivity) (by positivity)
    have hnp_L_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ ¬ n.Prime),
        TauCeti.primeVonMangoldtCoeff L Set.univ n :=
      Finset.sum_nonneg fun _ _ ↦ TauCeti.primeVonMangoldtCoeff_nonneg _ _
    have hnp_K_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ ¬ n.Prime),
        TauCeti.primeVonMangoldtCoeff K Set.univ n :=
      Finset.sum_nonneg fun _ _ ↦ TauCeti.primeVonMangoldtCoeff_nonneg _ _
    have hsmall_L : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          TauCeti.primeVonMangoldtCoeff L Set.univ p ∧
        ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          TauCeti.primeVonMangoldtCoeff L Set.univ p ≤ 2 * Real.sqrt x := by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ TauCeti.primeVonMangoldtCoeff_nonneg _ _, ?_⟩
      have h1 : ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          TauCeti.primeVonMangoldtCoeff L Set.univ p ≤
          TauCeti.primePsi L Set.univ (Real.sqrt x) := by
        rw [primePsi_univ_eq_sum_Icc]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ TauCeti.primeVonMangoldtCoeff_nonneg _ _
      have h2 := (abs_le.mp hL_sq).2
      have h3 : Real.sqrt x * Real.exp (-c_kum * Real.sqrt (Real.log x)) ≤ Real.sqrt x :=
        mul_le_of_le_one_right (Real.sqrt_nonneg x) hexp_le1
      linarith
    have hsmall_K : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          TauCeti.primeVonMangoldtCoeff K Set.univ p ∧
        ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          TauCeti.primeVonMangoldtCoeff K Set.univ p ≤ 2 * Real.sqrt x := by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ TauCeti.primeVonMangoldtCoeff_nonneg _ _, ?_⟩
      have h1 : ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
          TauCeti.primeVonMangoldtCoeff K Set.univ p ≤
          TauCeti.primePsi K Set.univ (Real.sqrt x) := by
        rw [primePsi_univ_eq_sum_Icc]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ TauCeti.primeVonMangoldtCoeff_nonneg _ _
      have h2 := (abs_le.mp hK_sq).2
      have h3 : Real.sqrt x * Real.exp (-c_kum * Real.sqrt (Real.log x)) ≤ Real.sqrt x :=
        mul_le_of_le_one_right (Real.sqrt_nonneg x) hexp_le1
      linarith
    rw [hsum_b, hprime_diff, Finset.sum_sub_distrib, abs_le]
    have hL_abs := abs_le.mp hL_t
    have hK_abs := abs_le.mp hK_t
    have hnp_sum := hnonprime.1
    change _ ≤ E at hnp_sum
    constructor <;> linarith
  -- Apply Abel summation to `b` against `(Real.log ·)⁻¹` on `[√x, x]`:
  have hsqrt16 : 16 ≤ Real.sqrt x := (le_max_left 16 _).trans hsqrtY
  have hdiff_inv_log : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      DifferentiableAt ℝ (fun v : ℝ ↦ (Real.log v)⁻¹) t :=
    fun t ht ↦ Real.differentiableAt_inv_log (by linarith [ht.1] : (0 : ℝ) < t).ne'
      (by linarith [ht.1] : (1 : ℝ) < t).ne' (by linarith [ht.1] : (-1 : ℝ) < t).ne'
  have hint_inv_log : IntegrableOn (deriv fun v : ℝ ↦ (Real.log v)⁻¹)
      (Set.Icc (Real.sqrt x) x) := by
    simp only [Real.deriv_inv_log, neg_div]
    exact ((Real.continuousOn_inv_div_log_pow 2).neg.mono
      fun t (ht : t ∈ Set.Icc (Real.sqrt x) x) ↦ (by linarith [ht.1] : (1 : ℝ) < t)).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul b (Real.sqrt_nonneg x) hab_sqrt
    hdiff_inv_log hint_inv_log
  rw [hB_zero_sqrt, mul_zero, sub_zero] at habel
  have hlhs_abel : ∑ k ∈ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * b k =
      ((ℓ - 1 : ℕ) : ℝ) *
        ∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1), w p := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_gt : ⌊Real.sqrt x⌋₊ < k := (Finset.mem_Ioc.mp hk).1
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by
      have : (15 : ℝ) < (⌊Real.sqrt x⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.sqrt x)]
      have hlt : (⌊Real.sqrt x⌋₊ : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
      linarith
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk_gt1).ne'
    dsimp [b]
    by_cases hpr : k.Prime <;> by_cases hmod : k % ℓ = 1
    · simp [hpr, hk_gt, hmod]; field_simp [hlogk_ne]
    · simp [hpr, hk_gt, hmod]
    · simp [hpr]
    · simp [hpr]
  have hbdry_abel : |(Real.log x)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, b k| ≤ 3 * E := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlog_pos)]
    have hinv_le1 : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hlog_ge2])
    calc (Real.log x)⁻¹ * |∑ k ∈ Finset.Icc 0 ⌊x⌋₊, b k|
        ≤ 1 * (3 * E) := mul_le_mul hinv_le1 (hB_bound x hab_sqrt le_rfl) (abs_nonneg _) zero_le_one
      _ = 3 * E := one_mul _
  have hint_abel :
      |∫ t in Set.Ioc (Real.sqrt x) x,
        deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, b k| ≤ 3 * E := by
    rw [← intervalIntegral.integral_of_le hab_sqrt, ← Real.norm_eq_abs]
    have hg_ii : IntervalIntegrable
        (fun t : ℝ ↦ (3 * E) * (-deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t)) volume
        (Real.sqrt x) x :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab_sqrt).mpr hint_inv_log).neg.const_mul
        (3 * E)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hab_sqrt
      (f := fun t : ℝ ↦ deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, b k)
      (g := fun t : ℝ ↦ (3 * E) * (-deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t))
      (Filter.Eventually.of_forall fun t ht ↦ by
        have ht_lo : Real.sqrt x ≤ t := ht.1.le
        have ht_hi : t ≤ x := ht.2
        have ht_pos : 0 < t := by linarith only [hsqrt16, ht_lo]
        have hderiv_nonpos : deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t ≤ 0 := by
          have hfun := congrFun Real.deriv_inv_log t
          rw [hfun, neg_div, neg_nonpos]
          exact div_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hderiv_nonpos]
        calc (-deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t) * |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, b k|
            ≤ (-deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t) * (3 * E) :=
              mul_le_mul_of_nonneg_left (hB_bound t ht_lo ht_hi) (by linarith only [hderiv_nonpos])
          _ = (3 * E) * (-deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t) := mul_comm _ _)
      hg_ii
    have hftc : ∫ t in (Real.sqrt x)..x, (-deriv (fun v : ℝ ↦ (Real.log v)⁻¹) t) =
        (Real.log (Real.sqrt x))⁻¹ - (Real.log x)⁻¹ := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_deriv_eq_sub
          (fun t ht ↦ hdiff_inv_log t (by rwa [Set.uIcc_of_le hab_sqrt] at ht))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab_sqrt).mpr hint_inv_log)]
      ring
    rw [intervalIntegral.integral_const_mul, hftc] at h1
    have hlog_sq_ge1 : 1 ≤ Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (by linarith only [hx16])]; linarith only [hlog_ge2]
    have hdiff_inv_le1 : (Real.log (Real.sqrt x))⁻¹ - (Real.log x)⁻¹ ≤ 1 := by
      have h_a : (Real.log (Real.sqrt x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog_sq_ge1
      have h_b : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.mpr hlog_pos.le
      linarith only [h_a, h_b]
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) hE_nn) hdiff_inv_le1)
  have hsum_Ioc_le :
      |∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1), w p| ≤
        6 * E := by
    have h1 : |((ℓ - 1 : ℕ) : ℝ) *
        ∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1), w p| ≤
        6 * E := by
      rw [← hlhs_abel, habel]
      exact (abs_sub _ _).trans (by linarith)
    have hℓ1_ge1 : (1 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.le_sub_of_add_le (by linarith [hℓ3]))
    rw [abs_mul, abs_of_nonneg (by positivity)] at h1
    calc |∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1), w p|
        = 1 * |∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1), w p| :=
          (one_mul _).symm
      _ ≤ ((ℓ - 1 : ℕ) : ℝ) *
            |∑ p ∈ (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1), w p| :=
          mul_le_mul_of_nonneg_right hℓ1_ge1 (abs_nonneg _)
      _ ≤ 6 * E := h1
  -- Compare `S₁` (`p < ⌈x⌉₊`) with `S₂` (`p ≤ ⌊x⌋₊`), differing by at most `{⌊x⌋₊}`:
  set S₁ := (primesCongruentOneBelow ℓ x).filter (fun p ↦ ⌊Real.sqrt x⌋₊ < p)
  set S₂ := (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % ℓ = 1)
  have hS_sub : S₁ ⊆ S₂ := by
    intro p hp
    obtain ⟨hp_cong, hp_gt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_bel, hp_mod⟩ := Finset.mem_filter.mp hp_cong
    obtain ⟨hp_lt_ceil, hp_pr⟩ := Nat.mem_primesBelow.mp hp_bel
    have hp_lt_x : (p : ℝ) < x := Nat.lt_ceil.mp hp_lt_ceil
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, Nat.le_floor hp_lt_x.le⟩,
      hp_pr, hp_mod⟩
  have hS_sdiff : S₂ \ S₁ ⊆ {⌊x⌋₊} := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hp2, hp1_not⟩ := hp
    obtain ⟨hp_Ioc, hp_pr, hp_mod⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hp_gt, hp_le_fl⟩ := Finset.mem_Ioc.mp hp_Ioc
    have hnot_lt : ¬ ((p : ℝ) < x) := fun hlt ↦ hp1_not <|
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hlt, hp_pr⟩, hp_mod⟩, hp_gt⟩
    have hpx_eq : (p : ℝ) = x :=
      le_antisymm ((Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le (by linarith)))
        (not_lt.mp hnot_lt)
    rw [Finset.mem_singleton, ← hpx_eq, Nat.floor_natCast]
  have hw_abs : ∀ p : ℕ, |w p| ≤ (ℓ : ℝ) := fun p ↦ by
    dsimp [w]
    rw [abs_le]
    have h0 : 0 ≤ (ℓ : ℝ) * powResInd ℓ p u :=
      mul_nonneg (Nat.cast_nonneg ℓ) (powResInd_nonneg ℓ p u)
    have h1 : (ℓ : ℝ) * powResInd ℓ p u ≤ (ℓ : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg ℓ) (powResInd_le_one ℓ p u)
    have hℓ_r : (3 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ3
    constructor <;> linarith
  have hsdiff_err : |∑ p ∈ S₂ \ S₁, w p| ≤ E := by
    calc |∑ p ∈ S₂ \ S₁, w p|
        ≤ ∑ p ∈ S₂ \ S₁, |w p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S₂ \ S₁, (ℓ : ℝ) := Finset.sum_le_sum fun p _ ↦ hw_abs p
      _ = ((S₂ \ S₁).card : ℝ) * (ℓ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (ℓ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg ℓ)
          exact_mod_cast (Finset.card_le_card hS_sdiff).trans (by simp)
      _ ≤ E := by rw [one_mul]; exact hnonprime.2
  have hsplit_S : ∑ p ∈ S₁, w p = (∑ p ∈ S₂, w p) - ∑ p ∈ S₂ \ S₁, w p := by
    have h1 := Finset.sum_sdiff hS_sub (f := w)
    linarith only [h1]
  have hS₁_le : |∑ p ∈ S₁, w p| ≤ 7 * E := by
    rw [hsplit_S]
    exact (abs_sub _ _).trans (by linarith only [hsum_Ioc_le, hsdiff_err])
  calc |∑ p ∈ S₁, ((ℓ : ℝ) * powResInd ℓ p u - 1)|
      = |∑ p ∈ S₁, w p| := rfl
    _ ≤ 7 * E := hS₁_le
    _ = 7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) := by dsimp only [E]; ring

end SiegelWalfiszKummer

/-! ### 6. Odd-Prime Single-Scale Bad-Prime Bound and Final Medium-Window Theorem -/

private theorem exists_single_scale_bound_odd (ℓ : ℕ) (hℓ : ℓ.Prime) (hodd : Odd ℓ) :
    ∃ (C_ℓ : ℝ) (y_min : ℕ), 0 < C_ℓ ∧ 3 ≤ y_min ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℕ, y_min ≤ y → (y : ℝ) ≤ (Real.log x) ^ (4 : ℕ) →
        (((primesCongruentOneBelow ℓ x).filter
          (fun p ↦ (y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ))).card : ℝ) ≤
          C_ℓ * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) := by
  classical
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  obtain ⟨y_min, hy_min4, hQ_ge⟩ := exists_auxPrimes_card_ge
  obtain ⟨c_kum, hc_kum_pos, hkum⟩ := exists_kummer_prime_sum_le ℓ hℓ hodd
  have hpi_ub : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * (x / Real.log x) := by
    have h := (tendsto_order.mp tendsto_primeCounting_mul_log_div_atTop_real).2 2 one_lt_two
    filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with x hx hx3
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hmul := (div_lt_iff₀ hx_pos).mp hx
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]; linarith
  have hev_y_sqrt : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (4 : ℕ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by
    have hlim : Tendsto (fun x : ℝ ↦ ((Real.log x) ^ (4 : ℕ) + 2) / Real.sqrt x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 8 : ℝ)) ^ (4 : ℕ)) atTop (𝓝 0) := by
        simpa using
          ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero).pow 4
      have h2 : Tendsto (fun x : ℝ ↦ (2 : ℝ) / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hx0.le]
      norm_num
      rw [← Real.sqrt_eq_rpow]; ring
    filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one,
      eventually_gt_atTop (1 : ℝ)] with x h1 hx1
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlt := (div_lt_iff₀ hsqrt_pos).mp h1
    have hfl : Real.sqrt x - 1 < (⌊Real.sqrt x⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt x)]
    linarith
  have hoff_ev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (16 : ℕ) *
        (7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) + (ℓ : ℝ) * Real.sqrt x) ≤
        x / (Real.log x) ^ (9 : ℕ) := by
    have hlim1 : Tendsto (fun x : ℝ ↦
        7 * (Real.log x) ^ (25 : ℕ) * Real.exp (-c_kum * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ ↦ 7 * u ^ (50 : ℕ) * Real.exp (-c_kum * u))
          atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 50).comp
          (Tendsto.const_mul_atTop hc_kum_pos tendsto_id)
        have h2 := h1.const_mul (7 / c_kum ^ (50 : ℕ))
        rw [mul_zero] at h2
        refine h2.congr fun u ↦ ?_
        dsimp only [Function.comp_def, id_eq]
        field_simp [hc_kum_pos.ne']
      refine (hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      dsimp only [Function.comp_def]
      have hpow : (Real.sqrt (Real.log x)) ^ (50 : ℕ) = (Real.log x) ^ (25 : ℕ) := by
        rw [show (50 : ℕ) = 2 * 25 by norm_num, pow_mul, Real.sq_sqrt (Real.log_nonneg hx1)]
      rw [hpow]
    have hlim2 : Tendsto (fun x : ℝ ↦ (ℓ : ℝ) * (Real.log x) ^ (25 : ℕ) / Real.sqrt x)
        atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_atTop (r := (1 / 50 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
      have hm := (h0.pow 25).const_mul (ℓ : ℝ)
      simp only [zero_pow (by norm_num : 25 ≠ 0), mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 50 : ℝ)) 25, ← Real.rpow_mul hx0.le]
      norm_num
      rw [← Real.sqrt_eq_rpow]; ring
    filter_upwards [(tendsto_order.mp hlim1).2 (1 / 2) (by norm_num),
      (tendsto_order.mp hlim2).2 (1 / 2) (by norm_num),
      eventually_ge_atTop (Real.exp 1)] with x h1 h2 hx1
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one
      (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx1)
    rw [le_div_iff₀ (pow_pos hlog_pos 9)]
    have h1' : 7 * (Real.log x) ^ (25 : ℕ) * Real.exp (-c_kum * Real.sqrt (Real.log x)) * x ≤
        (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_right h1.le hx_pos.le
    have h2' : (ℓ : ℝ) * (Real.log x) ^ (25 : ℕ) * Real.sqrt x ≤ (1 / 2 : ℝ) * x := by
      have hlt := (div_lt_iff₀ hsqrt_pos).mp h2
      calc (ℓ : ℝ) * (Real.log x) ^ (25 : ℕ) * Real.sqrt x
          ≤ ((1 / 2 : ℝ) * Real.sqrt x) * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hlt.le hsqrt_pos.le
        _ = (1 / 2 : ℝ) * (Real.sqrt x * Real.sqrt x) := by ring
        _ = (1 / 2 : ℝ) * x := by rw [Real.mul_self_sqrt hx_pos.le]
    calc (Real.log x) ^ (16 : ℕ) *
          (7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) + (ℓ : ℝ) * Real.sqrt x) *
          (Real.log x) ^ (9 : ℕ)
        = 7 * (Real.log x) ^ (25 : ℕ) * Real.exp (-c_kum * Real.sqrt (Real.log x)) * x +
            (ℓ : ℝ) * (Real.log x) ^ (25 : ℕ) * Real.sqrt x := by ring
      _ ≤ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x := by linarith
      _ = x := by ring
  refine ⟨16 * (ℓ : ℝ) + 1, y_min, by positivity, by omega, ?_⟩
  filter_upwards [hkum, hpi_ub, hev_y_sqrt, hoff_ev,
    eventually_ge_atTop (Real.exp 4)] with x hkum_x hpi hy_sqrt hoff hx4 y hy_min hy_log4
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx4
  have hlog_ge4 : 4 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hx4
  have hlog_pos : 0 < Real.log x := by linarith
  set Q := auxPrimes ℓ y
  have hy4 : 4 ≤ y := hy_min4.trans hy_min
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlogy_ge1 : 1 ≤ Real.log (y : ℝ) := by
    have he_le_y : Real.exp 1 ≤ (y : ℝ) := by
      have hy4_r : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
      linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le_y
  have hQ_lb : (y : ℝ) / (2 * Real.log (y : ℝ)) ≤ (Q.card : ℝ) := hQ_ge ℓ y hy_min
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
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  set bad := (primesCongruentOneBelow ℓ x).filter
    (fun p ↦ (y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ))
  set P_good := (primesCongruentOneBelow ℓ x).filter (fun p ↦ y < p)
  have hbad_sub : bad ⊆ P_good := by
    intro p hp
    obtain ⟨hp_cong, hy_lt_nr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_bel, hp_mod⟩ := Finset.mem_filter.mp hp_cong
    have hp_pr : p.Prime := (Nat.mem_primesBelow.mp hp_bel).2
    have hnr_lt_p : Erdos980.leastNonresidue ℓ p < p :=
      leastNonresidue_lt_prime hℓ2 hp_pr hp_mod
    have hy_lt_nr_nat : y < Erdos980.leastNonresidue ℓ p := by exact_mod_cast hy_lt_nr
    exact Finset.mem_filter.mpr ⟨hp_cong, hy_lt_nr_nat.trans hnr_lt_p⟩
  set Quad := (Q ×ˢ Q) ×ˢ (Q ×ˢ Q)
  let u_of : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
    fun t ↦ t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1)
  have hmoment_lb : (bad.card : ℝ) * (Q.card : ℝ) ^ (4 : ℕ) ≤
      ∑ t ∈ Quad, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) := by
    calc (bad.card : ℝ) * (Q.card : ℝ) ^ (4 : ℕ)
        = ∑ _p ∈ bad, (Q.card : ℝ) ^ (4 : ℕ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ bad, ∑ t ∈ Quad, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hp_cong, hy_lt_nr⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp_bel, hp_mod⟩ := Finset.mem_filter.mp hp_cong
          have hp_pr : p.Prime := (Nat.mem_primesBelow.mp hp_bel).2
          have hyp : y < p := (Finset.mem_filter.mp (hbad_sub hp)).2
          exact (fourth_moment_char_eq hℓ hp_pr hp_mod hyp).2 hy_lt_nr
      _ ≤ ∑ p ∈ P_good, ∑ t ∈ Quad, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun p hp _ ↦ ?_
          obtain ⟨hp_cong, hyp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp_bel, hp_mod⟩ := Finset.mem_filter.mp hp_cong
          exact (fourth_moment_char_eq hℓ (Nat.mem_primesBelow.mp hp_bel).2 hp_mod hyp).1
      _ = ∑ t ∈ Quad, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) := Finset.sum_comm
  set Quad_pow := Quad.filter (fun t ↦ ∃ m : ℕ, m ^ ℓ = u_of t)
  set Quad_npow := Quad.filter (fun t ↦ ¬ ∃ m : ℕ, m ^ ℓ = u_of t)
  rw [← Finset.sum_filter_add_sum_filter_not Quad
    (fun t ↦ ∃ m : ℕ, m ^ ℓ = u_of t)] at hmoment_lb
  -- Diagonal bound on `Quad_pow`:
  have hPgood_card : (P_good.card : ℝ) ≤ 2 * (x / Real.log x) := by
    have hsub : P_good ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp_cong, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_bel, _⟩ := Finset.mem_filter.mp hp_cong
      obtain ⟨hp_lt_ceil, hp_pr⟩ := Nat.mem_primesBelow.mp hp_bel
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, Nat.le_floor (Nat.lt_ceil.mp hp_lt_ceil).le⟩, hp_pr⟩
    have hle : (P_good.card : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans hpi
  have hdiag : ∑ t ∈ Quad_pow, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) ≤
      4 * (ℓ : ℝ) * (Q.card : ℝ) ^ (2 : ℕ) * (x / Real.log x) := by
    have hinner : ∀ t ∈ Quad_pow,
        ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) ≤
          2 * (ℓ : ℝ) * (x / Real.log x) := by
      intro t _
      calc ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1)
          ≤ ∑ _p ∈ P_good, (ℓ : ℝ) := Finset.sum_le_sum fun p _ ↦ by
            have := powResInd_le_one ℓ p (u_of t)
            nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
        _ = (P_good.card : ℝ) * (ℓ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (x / Real.log x)) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hPgood_card (Nat.cast_nonneg ℓ)
        _ = 2 * (ℓ : ℝ) * (x / Real.log x) := by ring
    have hcard_pow : (Quad_pow.card : ℝ) ≤ 2 * (Q.card : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast card_isPow_quadruples_le hℓ hodd hQ_prime
    calc ∑ t ∈ Quad_pow, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1)
        ≤ ∑ _t ∈ Quad_pow, 2 * (ℓ : ℝ) * (x / Real.log x) := Finset.sum_le_sum hinner
      _ = (Quad_pow.card : ℝ) * (2 * (ℓ : ℝ) * (x / Real.log x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Q.card : ℝ) ^ (2 : ℕ)) * (2 * (ℓ : ℝ) * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_right hcard_pow (by positivity)
      _ = 4 * (ℓ : ℝ) * (Q.card : ℝ) ^ (2 : ℕ) * (x / Real.log x) := by ring
  -- Off-diagonal bound on `Quad_npow`:
  have hoff_sum : ∑ t ∈ Quad_npow, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) ≤
      x / (Real.log x) ^ (9 : ℕ) := by
    have hy_le_fl : y ≤ ⌊Real.sqrt x⌋₊ := by exact_mod_cast hy_log4.trans hy_sqrt
    have hinner : ∀ t ∈ Quad_npow,
        ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) ≤
          7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) + (ℓ : ℝ) * Real.sqrt x := by
      intro t ht
      obtain ⟨ht_mem, hnpow⟩ := Finset.mem_filter.mp ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at ht_mem
      obtain ⟨⟨hq₁, hq₂⟩, ⟨hq₃, hq₄⟩⟩ := ht_mem
      have hle_y : ∀ q ∈ Q, q ≤ y := fun q hq ↦
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1).2
      have hu_ne0 : u_of t ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ_prime _ hq₁).ne_zero (hQ_prime _ hq₂).ne_zero)
          (pow_ne_zero _ (hQ_prime _ hq₃).ne_zero)) (pow_ne_zero _ (hQ_prime _ hq₄).ne_zero)
      have hu_le_y : u_of t ≤ y ^ (2 * ℓ) := by
        dsimp [u_of]
        have h1 : t.1.1 * t.1.2 * t.2.1 ^ (ℓ - 1) * t.2.2 ^ (ℓ - 1) ≤
            y * y * y ^ (ℓ - 1) * y ^ (ℓ - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hle_y _ hq₁) (hle_y _ hq₂))
            (Nat.pow_le_pow_left (hle_y _ hq₃) _)) (Nat.pow_le_pow_left (hle_y _ hq₄) _)
        have h2 : y * y * y ^ (ℓ - 1) * y ^ (ℓ - 1) = y ^ (2 * ℓ) := by
          have hexp : 1 + 1 + (ℓ - 1) + (ℓ - 1) = 2 * ℓ := by omega
          calc y * y * y ^ (ℓ - 1) * y ^ (ℓ - 1)
              = y ^ 1 * y ^ 1 * y ^ (ℓ - 1) * y ^ (ℓ - 1) := by simp
            _ = y ^ (1 + 1 + (ℓ - 1) + (ℓ - 1)) := by
                rw [pow_add, pow_add, pow_add]
            _ = y ^ (2 * ℓ) := by rw [hexp]
        exact h1.trans_eq h2
      have hu_le_log : (u_of t : ℝ) ≤ (Real.log x) ^ (8 * ℓ) := by
        calc (u_of t : ℝ) ≤ (y : ℝ) ^ (2 * ℓ) := by exact_mod_cast hu_le_y
          _ ≤ ((Real.log x) ^ (4 : ℕ)) ^ (2 * ℓ) := pow_le_pow_left₀ hy_pos.le hy_log4 _
          _ = (Real.log x) ^ (8 * ℓ) := by rw [← pow_mul]; ring_nf
      rw [← Finset.sum_filter_add_sum_filter_not P_good (fun p ↦ ⌊Real.sqrt x⌋₊ < p)]
      have hfilt_eq : P_good.filter (fun p ↦ ⌊Real.sqrt x⌋₊ < p) =
          (primesCongruentOneBelow ℓ x).filter (fun p ↦ ⌊Real.sqrt x⌋₊ < p) := by
        ext p; simp only [P_good, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hy_le_fl.trans_lt h3⟩, h3⟩⟩
      rw [hfilt_eq]
      have hlarge := (le_abs_self _).trans (hkum_x (u_of t) hu_ne0 hnpow hu_le_log)
      have hsmall : ∑ p ∈ P_good.filter (fun p ↦ ¬ ⌊Real.sqrt x⌋₊ < p),
          ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) ≤ (ℓ : ℝ) * Real.sqrt x := by
        have hsub_sm : P_good.filter (fun p ↦ ¬ ⌊Real.sqrt x⌋₊ < p) ⊆
            Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
          intro p hp
          obtain ⟨hp_pg, hnot_gt⟩ := Finset.mem_filter.mp hp
          have hp_pr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hp_pg).1).1).2
          exact Finset.mem_Icc.mpr ⟨hp_pr.pos, not_lt.mp hnot_gt⟩
        have hcard_sm : ((P_good.filter (fun p ↦ ¬ ⌊Real.sqrt x⌋₊ < p)).card : ℝ) ≤
            Real.sqrt x := by
          have h1 := Finset.card_le_card hsub_sm
          rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
          exact (show (_ : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) by exact_mod_cast h1).trans
            (Nat.floor_le (Real.sqrt_nonneg x))
        calc ∑ p ∈ P_good.filter (fun p ↦ ¬ ⌊Real.sqrt x⌋₊ < p),
              ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1)
            ≤ ∑ _p ∈ P_good.filter (fun p ↦ ¬ ⌊Real.sqrt x⌋₊ < p), (ℓ : ℝ) :=
              Finset.sum_le_sum fun p _ ↦ by
                have := powResInd_le_one ℓ p (u_of t)
                nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
          _ = ((P_good.filter (fun p ↦ ¬ ⌊Real.sqrt x⌋₊ < p)).card : ℝ) * (ℓ : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.sqrt x * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hcard_sm (Nat.cast_nonneg ℓ)
          _ = (ℓ : ℝ) * Real.sqrt x := mul_comm _ _
      linarith
    have hcard_npow : (Quad_npow.card : ℝ) ≤ (Real.log x) ^ (16 : ℕ) := by
      have h1 : Quad_npow.card ≤ Quad.card := Finset.card_filter_le _ _
      have h2 : (Quad.card : ℝ) = (Q.card : ℝ) ^ (4 : ℕ) := by
        simp only [Quad, Finset.card_product]; push_cast; ring
      calc (Quad_npow.card : ℝ) ≤ (Quad.card : ℝ) := by exact_mod_cast h1
        _ = (Q.card : ℝ) ^ (4 : ℕ) := h2
        _ ≤ (y : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le_y 4
        _ ≤ ((Real.log x) ^ (4 : ℕ)) ^ (4 : ℕ) := pow_le_pow_left₀ hy_pos.le hy_log4 4
        _ = (Real.log x) ^ (16 : ℕ) := by ring
    calc ∑ t ∈ Quad_npow, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1)
        ≤ ∑ _t ∈ Quad_npow,
            (7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) + (ℓ : ℝ) * Real.sqrt x) :=
          Finset.sum_le_sum hinner
      _ = (Quad_npow.card : ℝ) *
            (7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) + (ℓ : ℝ) * Real.sqrt x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x) ^ (16 : ℕ) *
            (7 * x * Real.exp (-c_kum * Real.sqrt (Real.log x)) + (ℓ : ℝ) * Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hcard_npow (by positivity)
      _ ≤ x / (Real.log x) ^ (9 : ℕ) := hoff
  -- Divide by `Q.card ^ 4`:
  have hQ4_pos : 0 < (Q.card : ℝ) ^ (4 : ℕ) := pow_pos hQ_pos 4
  have hQ4_ge1 : (1 : ℝ) ≤ (Q.card : ℝ) ^ (4 : ℕ) := one_le_pow₀ hQ_ge1
  have hbad_div : (bad.card : ℝ) ≤
      (4 * (ℓ : ℝ) / (Q.card : ℝ) ^ (2 : ℕ)) * (x / Real.log x) + x / (Real.log x) ^ (9 : ℕ) := by
    rw [← le_div_iff₀ hQ4_pos] at hmoment_lb
    refine hmoment_lb.trans ?_
    have hadd : (∑ t ∈ Quad_pow, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1) +
        ∑ t ∈ Quad_npow, ∑ p ∈ P_good, ((ℓ : ℝ) * powResInd ℓ p (u_of t) - 1)) /
          (Q.card : ℝ) ^ (4 : ℕ) ≤
        (4 * (ℓ : ℝ) * (Q.card : ℝ) ^ (2 : ℕ) * (x / Real.log x)) / (Q.card : ℝ) ^ (4 : ℕ) +
          (x / (Real.log x) ^ (9 : ℕ)) / (Q.card : ℝ) ^ (4 : ℕ) := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right hdiag hQ4_pos.le)
        (div_le_div_of_nonneg_right hoff_sum hQ4_pos.le)
    refine hadd.trans (add_le_add ?_ ?_)
    · have hQ_ne : (Q.card : ℝ) ≠ 0 := hQ_pos.ne'
      field_simp [hQ_ne]; exact le_rfl
    · exact div_le_self (by positivity) hQ4_ge1
  have hinv_Q2 : 4 * (ℓ : ℝ) / (Q.card : ℝ) ^ (2 : ℕ) ≤
      16 * (ℓ : ℝ) * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) := by
    have hsq : ((y : ℝ) / (2 * Real.log (y : ℝ))) ^ (2 : ℕ) ≤ (Q.card : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hQ_lb 2
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (ℓ : ℝ))
      (by positivity) hsq
    refine h1.trans_eq ?_
    have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
    have hly_ne : Real.log (y : ℝ) ≠ 0 := by linarith
    field_simp [hy_ne, hly_ne]; ring
  have hlog9_le : x / (Real.log x) ^ (9 : ℕ) ≤
      ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) := by
    have hy2_le : (y : ℝ) ^ (2 : ℕ) ≤ (Real.log x) ^ (8 : ℕ) := by
      calc (y : ℝ) ^ (2 : ℕ) ≤ ((Real.log x) ^ (4 : ℕ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hy_pos.le hy_log4 2
        _ = (Real.log x) ^ (8 : ℕ) := by ring
    have h1 : 1 / (Real.log x) ^ (8 : ℕ) ≤ (Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ) := by
      calc 1 / (Real.log x) ^ (8 : ℕ)
          ≤ 1 / (y : ℝ) ^ (2 : ℕ) := one_div_le_one_div_of_le (pow_pos hy_pos 2) hy2_le
        _ ≤ (Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right (one_le_pow₀ hlogy_ge1) (by positivity)
    calc x / (Real.log x) ^ (9 : ℕ)
        = (1 / (Real.log x) ^ (8 : ℕ)) * (x / Real.log x) := by field_simp [hlog_pos.ne']
      _ ≤ ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  calc (bad.card : ℝ)
      ≤ (4 * (ℓ : ℝ) / (Q.card : ℝ) ^ (2 : ℕ)) * (x / Real.log x) +
          x / (Real.log x) ^ (9 : ℕ) := hbad_div
    _ ≤ (16 * (ℓ : ℝ) * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ))) *
          (x / Real.log x) +
          ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) * (x / Real.log x) :=
        add_le_add (mul_le_mul_of_nonneg_right hinv_Q2 (by positivity)) hlog9_le
    _ = (16 * (ℓ : ℝ) + 1) * ((Real.log (y : ℝ)) ^ (2 : ℕ) / (y : ℝ) ^ (2 : ℕ)) *
          (x / Real.log x) := by ring

@[expose] public section

/-- Uniform medium-window nonresidue tail bound (`Y < n_ℓ(p) ≤ (Real.log x) ^ 4`):
for every prime `ℓ` and every `ε > 0`, there exists `Y₀ : ℕ` such that for all `Y ≥ Y₀`,
eventually as `x → ∞`, the contribution to `∑ p ∈ primesCongruentOneBelow ℓ x, leastNonresidue ℓ p`
from primes with `(Y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ)` and
`(Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ)` is at most `ε * (x / Real.log x)`. -/
theorem exists_medium_nonresidue_tail_le (ℓ : ℕ) (hℓ : ℓ.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ (primesCongruentOneBelow ℓ x).filter
        (fun p ↦ (Y : ℝ) < (Erdos980.leastNonresidue ℓ p : ℝ) ∧
          (Erdos980.leastNonresidue ℓ p : ℝ) ≤ (Real.log x) ^ (4 : ℕ)),
          (Erdos980.leastNonresidue ℓ p : ℝ)) ≤ ε * (x / Real.log x) := by
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · exact exists_medium_nonresidue_tail_le_of_single_scale 2 exists_single_scale_bound_two hε
  · exact exists_medium_nonresidue_tail_le_of_single_scale ℓ
      (exists_single_scale_bound_odd ℓ hℓ hodd) hε

end

end JSP000813
