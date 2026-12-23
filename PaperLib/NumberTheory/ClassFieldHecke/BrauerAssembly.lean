module

public import PaperLib.NumberTheory.ClassFieldHecke.BrauerDescent
public import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound

import PaperLib.NumberTheory.ClassFieldHecke.SiegelQuadratic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Assembly of the Uniform Dedekind Zeta Residue Asymptotic

Combines the five pillars of the Brauer–Siegel theorem:
1. Unconditional residue upper bound (`exists_dedekindZeta_residue_le`).
2. Siegel–Lang lower bound (`siegel_lang_residue_lower_bound`).
3. Stark zero-uniqueness and simplicity near `s = 1` (`exists_atMostOne_real_zero_dedekindZeta`).
4. Brauer–Heilbronn–Stark descent to a quadratic subfield
   (`exists_quadratic_subfield_zero_of_simple_zero`).
5. Siegel's ineffective lower bound for real zeros of quadratic Dedekind zeta functions
   (`siegel_quadratic_zero_lower_bound`).

We first prove the uniform `(ε, δ, D₀)` bound on `|log κ_K / log |d_K||` for Galois number fields
`K : Type` and then lift it to an arbitrary universe `K : Type u` via an embedding `K →ₐ[ℚ] ℂ`.
-/

noncomputable section

open NumberField NumberField.Hecke

namespace NumberField.BrauerSiegel

/-- Elementary linear-over-logarithm bound: `Real.log t ≤ a * t - Real.log a` for `a, t > 0`. -/
private theorem log_le_mul_sub_log {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.log t ≤ a * t - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ha ht)
  rw [Real.log_mul ha.ne' ht.ne'] at h
  linarith

/-- Uniform upper bound on `Real.log (dedekindZeta_residue K) / Real.log |d_K|` for all number
fields `K : Type u`. -/
private theorem exists_log_dedekindZeta_residue_div_log_discr_le.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ D₀ > (1 : ℝ),
      ∀ (K : Type u) [Field K] [NumberField K],
        D₀ ≤ ((discr K).natAbs : ℝ) →
        (Module.finrank ℚ K : ℝ) / Real.log ((discr K).natAbs : ℝ) ≤ δ →
        Real.log (dedekindZeta_residue K) / Real.log ((discr K).natAbs : ℝ) ≤ ε := by
  obtain ⟨M₁, hM₁, hres_le⟩ := exists_dedekindZeta_residue_le
  set α : ℝ := min 1 ε
  have hα_pos : 0 < α := lt_min zero_lt_one hε
  have hα_le1 : α ≤ 1 := min_le_left 1 ε
  have hα_leε : α ≤ ε := min_le_right 1 ε
  have hratio_ge2 : 2 ≤ 2 * M₁ / α := by
    rw [le_div_iff₀ hα_pos]
    nlinarith
  set L : ℝ := Real.log (2 * M₁ / α)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  refine ⟨ε / (4 * L), by positivity, max (Real.exp 1) (Real.exp (4 * Real.log 2 / ε)),
    lt_of_lt_of_le (by exact_mod_cast Real.one_lt_exp_iff.mpr zero_lt_one) (le_max_left _ _), ?_⟩
  intro K _ _ hD_ge hd_le
  set D : ℝ := ((discr K).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ K
  have hD_ge_e : Real.exp 1 ≤ D := (le_max_left _ _).trans hD_ge
  have hD_pos : 0 < D := (Real.exp_pos 1).trans_le hD_ge_e
  have hlogD_ge1 : 1 ≤ Real.log D := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hD_ge_e
  have hlogD_pos : 0 < Real.log D := zero_lt_one.trans_le hlogD_ge1
  have hlogD_ge2 : 4 * Real.log 2 / ε ≤ Real.log D := by
    rw [← Real.log_exp (4 * Real.log 2 / ε)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hD_ge)
  have hbound := hres_le K hα_pos hα_le1
  have hlog_le : Real.log (dedekindZeta_residue K) ≤
      Real.log 2 + (α / 2) * Real.log D + (n : ℝ) * L := by
    have h := Real.log_le_log (dedekindZeta_residue_pos K) hbound
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hD_pos, Real.log_pow] at h
    dsimp [L, D, n] at h ⊢
    linarith
  have hdiv : Real.log (dedekindZeta_residue K) / Real.log D ≤
      Real.log 2 / Real.log D + α / 2 + ((n : ℝ) / Real.log D) * L := by
    rw [div_le_iff₀ hlogD_pos]
    have hmul : (Real.log 2 / Real.log D + α / 2 + ((n : ℝ) / Real.log D) * L) * Real.log D =
        Real.log 2 + (α / 2) * Real.log D + (n : ℝ) * L := by
      field_simp [hlogD_pos.ne']
    linarith
  have hterm1 : Real.log 2 / Real.log D ≤ ε / 4 := by
    rw [div_le_iff₀ hlogD_pos]
    have hmul := (div_le_iff₀ hε).mp hlogD_ge2
    linarith
  have hterm3 : ((n : ℝ) / Real.log D) * L ≤ ε / 4 := by
    have hmul : ((n : ℝ) / Real.log D) * L ≤ (ε / (4 * L)) * L :=
      mul_le_mul_of_nonneg_right hd_le hL_pos.le
    have hsimp : (ε / (4 * L)) * L = ε / 4 := by field_simp [hL_pos.ne']
    linarith
  linarith

/-- Uniform lower bound on `Real.log (dedekindZeta_residue K) / Real.log |d_K|` for Galois number
fields `K : Type`. -/
private theorem exists_neg_le_log_dedekindZeta_residue_div_log_discr_typeZero
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ D₀ > (1 : ℝ),
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
        D₀ ≤ ((discr K).natAbs : ℝ) →
        (Module.finrank ℚ K : ℝ) / Real.log ((discr K).natAbs : ℝ) ≤ δ →
        -ε ≤ Real.log (dedekindZeta_residue K) / Real.log ((discr K).natAbs : ℝ) := by
  obtain ⟨C₂, hC₂, hlang⟩ := siegel_lang_residue_lower_bound
  obtain ⟨c₀, hc₀_pos, hc₀_le, hstark⟩ := exists_atMostOne_real_zero_dedekindZeta
  obtain ⟨C_S, hCS_pos, hsiegel⟩ := siegel_quadratic_zero_lower_bound (η := ε / 8) (by linarith)
  set c₁ : ℝ := min (min (ε / 48) (1 / 4)) (c₀ / 3)
  have hc₁_pos : 0 < c₁ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hlogC₂_nonneg : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
  set δ₂ : ℝ := min 1 (ε / (24 * (1 + Real.log C₂)))
  have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (by positivity)
  set M_log : ℝ := max 1 (max (4 * Real.log (2 * Real.exp 1) / ε)
    (max (8 * |Real.log C_S| / ε) (8 * |Real.log c₁ + Real.log (ε / 8)| / ε)))
  have hM_ge1 : 1 ≤ M_log := le_max_left _ _
  have hD₀_gt1 : 1 < Real.exp M_log := Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le hM_ge1)
  refine ⟨δ₂, hδ₂_pos, Real.exp M_log, hD₀_gt1, ?_⟩
  intro K _ _ _ hD_ge hd_le
  set D : ℝ := ((discr K).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ K
  have hD_pos : 0 < D := (Real.exp_pos M_log).trans_le hD_ge
  have hlogD_geM : M_log ≤ Real.log D := by
    rw [← Real.log_exp M_log]
    exact Real.log_le_log (Real.exp_pos M_log) hD_ge
  have hlogD_ge1 : 1 ≤ Real.log D := hM_ge1.trans hlogD_geM
  have hlogD_pos : 0 < Real.log D := zero_lt_one.trans_le hlogD_ge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Module.finrank_pos
  have hn_le_logD : (n : ℝ) ≤ Real.log D := by
    have h1 : (n : ℝ) / Real.log D ≤ 1 := hd_le.trans (min_le_left _ _)
    exact (div_le_one hlogD_pos).mp h1
  -- Common reduction from a real point `β ∈ [3/4, 1)` with `Re ζ_K(β) ≤ 0`.
  have hfrom_beta : ∀ {β : ℝ}, 3 / 4 ≤ β → β < 1 → 1 - β ≤ ε / 48 →
      (dedekindZetaCont K (β : ℂ)).re ≤ 0 →
      -(ε / 4) ≤ Real.log (1 - β) / Real.log D →
      -ε ≤ Real.log (dedekindZeta_residue K) / Real.log D := by
    intro β hβ_34 hβ_hi hβ_gap hre hlog_gap
    have hlow := hlang K hβ_34 hβ_hi hre
    have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ_hi
    have hbase_pos : 0 < C₂ ^ n * D ^ 2 := by positivity
    have hlog_low : Real.log (1 - β) - Real.log (2 * Real.exp 1) -
        6 * (1 - β) * ((n : ℝ) * Real.log C₂ + 2 * Real.log D) ≤
        Real.log (dedekindZeta_residue K) := by
      have h := Real.log_le_log (by positivity) hlow
      change Real.log ((1 - β) / (2 * Real.exp 1) * (C₂ ^ n * D ^ 2) ^ (-6 * (1 - β))) ≤ _ at h
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div h1mβ_pos.ne' (by positivity),
        Real.log_rpow hbase_pos,
        Real.log_mul (pow_ne_zero n (by linarith : C₂ ≠ 0)) (pow_ne_zero 2 hD_pos.ne'),
        Real.log_pow, Real.log_pow] at h
      rw [Nat.cast_ofNat] at h
      linarith
    have hdiv_low : Real.log (1 - β) / Real.log D - Real.log (2 * Real.exp 1) / Real.log D -
        6 * (1 - β) * ((n : ℝ) / Real.log D) * Real.log C₂ - 12 * (1 - β) ≤
        Real.log (dedekindZeta_residue K) / Real.log D := by
      rw [le_div_iff₀ hlogD_pos]
      have hmul : (Real.log (1 - β) / Real.log D - Real.log (2 * Real.exp 1) / Real.log D -
          6 * (1 - β) * ((n : ℝ) / Real.log D) * Real.log C₂ - 12 * (1 - β)) * Real.log D =
          Real.log (1 - β) - Real.log (2 * Real.exp 1) -
          6 * (1 - β) * ((n : ℝ) * Real.log C₂ + 2 * Real.log D) := by
        field_simp [hlogD_pos.ne']
        ring
      linarith
    have hlog2e_le : Real.log (2 * Real.exp 1) / Real.log D ≤ ε / 4 := by
      have hge : 4 * Real.log (2 * Real.exp 1) / ε ≤ Real.log D :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogD_geM
      rw [div_le_iff₀ hlogD_pos]
      have hmul := (div_le_iff₀ hε).mp hge
      linarith
    have hdeg_le : 6 * (1 - β) * ((n : ℝ) / Real.log D) * Real.log C₂ ≤ ε / 4 := by
      have h1mβ_le1 : 1 - β ≤ 1 := by linarith
      have hd_le2 : (n : ℝ) / Real.log D ≤ ε / (24 * (1 + Real.log C₂)) :=
        hd_le.trans (min_le_right _ _)
      have hC_le : Real.log C₂ ≤ 1 + Real.log C₂ := by linarith
      have h1 : 6 * (1 - β) * ((n : ℝ) / Real.log D) * Real.log C₂ ≤
          6 * 1 * (ε / (24 * (1 + Real.log C₂))) * (1 + Real.log C₂) := by
        have hpos1 : 0 ≤ 6 * (1 - β) := by linarith
        have hpos2 : 0 ≤ (n : ℝ) / Real.log D := by positivity
        have hstep1 : 6 * (1 - β) * ((n : ℝ) / Real.log D) ≤
            6 * 1 * (ε / (24 * (1 + Real.log C₂))) := by
          gcongr
        calc 6 * (1 - β) * ((n : ℝ) / Real.log D) * Real.log C₂
            ≤ (6 * 1 * (ε / (24 * (1 + Real.log C₂)))) * Real.log C₂ :=
              mul_le_mul_of_nonneg_right hstep1 hlogC₂_nonneg
          _ ≤ (6 * 1 * (ε / (24 * (1 + Real.log C₂)))) * (1 + Real.log C₂) :=
              mul_le_mul_of_nonneg_left hC_le (by positivity)
      have hsimp : 6 * 1 * (ε / (24 * (1 + Real.log C₂))) * (1 + Real.log C₂) = ε / 4 := by
        have hne : (1 : ℝ) + Real.log C₂ ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    linarith
  -- Construct the local test radius `r_K`.
  set r₁ : ℝ := c₀ / ((n : ℝ) + Real.log D + 1)
  have hr₁_pos : 0 < r₁ := by positivity
  set r_K : ℝ := min (min (ε / 48) (1 / 4)) (min (1 / (2 * (n : ℝ))) r₁)
  have hrK_pos : 0 < r_K :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) hr₁_pos)
  have hrK_le_eps : r_K ≤ ε / 48 := (min_le_left _ _).trans (min_le_left _ _)
  have hrK_le_14 : r_K ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hrK_le_2n : r_K ≤ 1 / (2 * (n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hrK_le_r₁ : r_K ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hc₁_div_le : c₁ / Real.log D ≤ r_K := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact (div_le_self hc₁_pos.le hlogD_ge1).trans (min_le_left _ _)
    · have h1 : c₁ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : c₁ / Real.log D ≤ (1 / 4) / Real.log D :=
        div_le_div_of_nonneg_right h1 hlogD_pos.le
      have h3 : (1 / 4) / Real.log D ≤ 1 / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ hlogD_pos (by positivity)]
        linarith
      exact h2.trans h3
    · have h1 : c₁ ≤ c₀ / 3 := min_le_right _ _
      have h2 : c₁ / Real.log D ≤ (c₀ / 3) / Real.log D :=
        div_le_div_of_nonneg_right h1 hlogD_pos.le
      have h3 : (c₀ / 3) / Real.log D ≤ r₁ := by
        dsimp [r₁]
        rw [div_le_div_iff₀ hlogD_pos (by positivity)]
        nlinarith
      exact h2.trans h3
  by_cases hex : ∃ β : ℝ, 1 - r_K ≤ β ∧ β < 1 ∧ dedekindZetaCont K (β : ℂ) = 0
  · -- Case 2: Exceptional real zero `β ∈ [1 - r_K, 1)`.
    obtain ⟨β, hβ_lo, hβ_hi, hζ⟩ := hex
    have hβ_34 : 3 / 4 ≤ β := by linarith
    have hβ_pos : 0 < β := by linarith
    have hβ_gap : 1 - β ≤ ε / 48 := by linarith
    have hβ_half : 1 - 1 / (n : ℝ) < β := by
      have hlt : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hn_pos]
        linarith
      linarith
    have hord : meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) = 1 :=
      (hstark K).2 β (by linarith) hβ_hi hζ
    obtain ⟨F, hF_fin, hζF, hF_discr⟩ :=
      exists_quadratic_subfield_zero_of_simple_zero K hβ_half hβ_hi hord
    have hCS_F := hsiegel F hF_fin hβ_pos hβ_hi hζF
    have hDF_pos : (0 : ℝ) < ((discr F).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
    have hDF_le : ((discr F).natAbs : ℝ) ≤ D := Nat.cast_le.mpr hF_discr
    have hrpow_le : D ^ (-(ε / 8)) ≤ ((discr F).natAbs : ℝ) ^ (-(ε / 8)) :=
      Real.rpow_le_rpow_of_nonpos hDF_pos hDF_le (by linarith)
    have h1mβ_ge : C_S * D ^ (-(ε / 8)) ≤ 1 - β :=
      (mul_le_mul_of_nonneg_left hrpow_le hCS_pos.le).trans hCS_F
    have hlog_gap : -(ε / 4) ≤ Real.log (1 - β) / Real.log D := by
      have h := Real.log_le_log (by positivity) h1mβ_ge
      rw [Real.log_mul hCS_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne',
        Real.log_rpow hD_pos] at h
      have hdiv : (Real.log C_S + -(ε / 8) * Real.log D) / Real.log D ≤
          Real.log (1 - β) / Real.log D :=
        div_le_div_of_nonneg_right h hlogD_pos.le
      have hsimp : (Real.log C_S + -(ε / 8) * Real.log D) / Real.log D =
          Real.log C_S / Real.log D - ε / 8 := by
        field_simp [hlogD_pos.ne']
        ring
      have hCS_bound : -(ε / 8) ≤ Real.log C_S / Real.log D := by
        have hge : 8 * |Real.log C_S| / ε ≤ Real.log D :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogD_geM
        have hmul := (div_le_iff₀ hε).mp hge
        have habs : -|Real.log C_S| ≤ Real.log C_S := neg_abs_le _
        rw [le_div_iff₀ hlogD_pos]
        nlinarith
      linarith
    exact hfrom_beta hβ_34 hβ_hi hβ_gap (by rw [hζ, Complex.zero_re]) hlog_gap
  · -- Case 1: No real zero of `dedekindZetaCont K` in `[1 - r_K, 1)`.
    push Not at hex
    have hre : (dedekindZetaCont K ((1 - r_K : ℝ) : ℂ)).re ≤ 0 :=
      (dedekindZetaCont_real_neg_of_no_zero hrK_pos (by linarith) hex).le
    have hlog_gap : -(ε / 4) ≤ Real.log (1 - (1 - r_K)) / Real.log D := by
      rw [sub_sub_cancel]
      have h1 : Real.log (c₁ / Real.log D) ≤ Real.log r_K :=
        Real.log_le_log (by positivity) hc₁_div_le
      rw [Real.log_div hc₁_pos.ne' hlogD_pos.ne'] at h1
      have h2 := log_le_mul_sub_log (a := ε / 8) (t := Real.log D) (by positivity) hlogD_pos
      have h3 : (Real.log c₁ + Real.log (ε / 8)) - (ε / 8) * Real.log D ≤ Real.log r_K := by
        linarith
      have hdiv : ((Real.log c₁ + Real.log (ε / 8)) - (ε / 8) * Real.log D) / Real.log D ≤
          Real.log r_K / Real.log D :=
        div_le_div_of_nonneg_right h3 hlogD_pos.le
      have hsimp : ((Real.log c₁ + Real.log (ε / 8)) - (ε / 8) * Real.log D) / Real.log D =
          (Real.log c₁ + Real.log (ε / 8)) / Real.log D - ε / 8 := by
        field_simp [hlogD_pos.ne']
      have hconst_bound : -(ε / 8) ≤ (Real.log c₁ + Real.log (ε / 8)) / Real.log D := by
        have hge : 8 * |Real.log c₁ + Real.log (ε / 8)| / ε ≤ Real.log D :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogD_geM
        have hmul := (div_le_iff₀ hε).mp hge
        have habs : -|Real.log c₁ + Real.log (ε / 8)| ≤ Real.log c₁ + Real.log (ε / 8) :=
          neg_abs_le _
        rw [le_div_iff₀ hlogD_pos]
        nlinarith
      linarith
    exact hfrom_beta (by linarith) (by linarith) (by linarith) hre hlog_gap

/-- **Uniform Dedekind zeta residue asymptotic (arbitrary universe `u`)**: for every `ε > 0`,
there exist `δ > 0` and `D₀ > 1` such that every Galois number field `K / ℚ` in `Type u` with
`D₀ ≤ |d_K|` and `[K : ℚ] / log |d_K| ≤ δ` satisfies
`|Real.log (dedekindZeta_residue K) / Real.log |d_K|| ≤ ε`. -/
public theorem abs_log_dedekindZeta_residue_div_log_discr_le.{u} :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∃ D₀ > (1 : ℝ),
        ∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K],
          D₀ ≤ ((discr K).natAbs : ℝ) →
          (Module.finrank ℚ K : ℝ) / Real.log ((discr K).natAbs : ℝ) ≤ δ →
          |Real.log (dedekindZeta_residue K) / Real.log ((discr K).natAbs : ℝ)| ≤ ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, D₁, hD₁, hup⟩ := exists_log_dedekindZeta_residue_div_log_discr_le.{0} hε
  obtain ⟨δ₂, hδ₂, D₂, hD₂, hlo⟩ :=
    exists_neg_le_log_dedekindZeta_residue_div_log_discr_typeZero hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max D₁ D₂, lt_of_lt_of_le hD₁ (le_max_left _ _), ?_⟩
  intro K _ _ _ hD_ge hd_le
  -- Embed `K : Type u` into `ℂ : Type 0` to obtain an isomorphic Galois number field `K' : Type`.
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K' : IntermediateField ℚ ℂ := φ.fieldRange
  let e : K ≃ₐ[ℚ] K' := φ.equivFieldRange
  have : Module.Finite ℚ K' := Module.Finite.equiv e.toLinearEquiv
  have : NumberField K' := ⟨⟩
  have : IsGalois ℚ K' := IsGalois.of_algEquiv e
  have hfin : Module.finrank ℚ K' = Module.finrank ℚ K := e.toLinearEquiv.finrank_eq.symm
  have hdiscr : discr K' = discr K := (NumberField.discr_eq_discr_of_algEquiv K e).symm
  have hres : dedekindZeta_residue K' = dedekindZeta_residue K :=
    (dedekindZeta_residue_eq_of_algEquiv e).symm
  rw [← hres, ← hdiscr]
  rw [← hdiscr] at hD_ge hd_le
  rw [← hfin] at hd_le
  exact abs_le.mpr ⟨hlo K' ((le_max_right _ _).trans hD_ge) (hd_le.trans (min_le_right _ _)),
    hup K' ((le_max_left _ _).trans hD_ge) (hd_le.trans (min_le_left _ _))⟩

end NumberField.BrauerSiegel
