module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Complex.FiniteOrder
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Dedekind Zeta Expansions at `s = 0` and `s = 1`, Coefficient Bounds, and Vertical-Strip Decay

Building on Hecke's continuation (`PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral`) and
the completed Dedekind $\xi$-function (`PaperLib.NumberTheory.RiemannHypothesis.Dedekind`),
this module resolves the apparent singularity at $s = 0$ of the archimedean inverse factor for an
arbitrary number field $K$ and proves five analytic results under standard Lean axioms:

* `NumberField.analyticOnNhd_dedekindZetaC_compl_singleton`,
  `NumberField.dedekindZetaC_eq_dedekindZetaCont_of_ne`,
  `NumberField.dedekindZetaC_rat_eq_riemannZeta`: holomorphy of `dedekindZetaC K` on `ℂ \ {1}`,
  agreement with `Hecke.dedekindZetaCont K` off `{0, 1}`, and `dedekindZetaC ℚ = riemannZeta`.
* `NumberField.tendsto_sub_one_mul_dedekindZetaC_nhdsNE_one`,
  `NumberField.exists_eq_add_isBigO_sub_one_mul_dedekindZetaC`: complex residue limit and Laurent
  expansion of `(s - 1) * dedekindZetaC K s` at `s = 1`.
* `NumberField.tendsto_dedekindZetaC_div_pow_nhdsNE_zero`,
  `NumberField.isBigO_dedekindZetaC_div_pow_nhdsNE_zero`: class number formula and Taylor
  expansion of `dedekindZetaC K s / s ^ (r₁ + r₂ - 1)` at `s = 0`.
* `NumberField.dedekindZetaCoeff_isBigO_rpow`: `dedekindZetaCoeff K n = O(n ^ ε)` for `ε > 0`.
* `NumberField.exists_norm_dedekindXi_le_exp_neg_mul`: vertical-strip exponential decay of
  `dedekindXi K` at any rate `δ < π * [K : ℚ] / 4`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer (1999), Chapter VII, §5, Corollary 5.11.
* E. Hecke, *Nachr. Königl. Ges. Wiss. Göttingen* (1917), 299–318.
* K. Chandrasekharan and R. Narasimhan, *Math. Ann.* 152 (1963), 30–64, Lemma 9.
-/

public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain NumberField.Hecke NumberField.InfinitePlace
  NumberField.Units Set TauCeti TauCeti.LFunctions
open scoped ComplexConjugate nonZeroDivisors NumberField Topology

namespace NumberField

/-! ### Part 1: Analytic Helpers and Regularized Archimedean Cofactor -/

private def invGammaℝDivId (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2 + 1))⁻¹

private def invGammaℂDivId (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (2 * (Real.pi : ℂ)) ^ s * (Complex.Gamma (s + 1))⁻¹

private lemma differentiable_invGammaℝDivId : Differentiable ℂ invGammaℝDivId := fun s ↦
  (((differentiableAt_id.div_const 2).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).const_mul _).mul
    (Complex.differentiable_one_div_Gamma.differentiableAt.comp s
      ((differentiableAt_id.div_const 2).add (differentiableAt_const 1)))

private lemma differentiable_invGammaℂDivId : Differentiable ℂ invGammaℂDivId := fun s ↦
  ((differentiableAt_id.const_cpow
    (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))).const_mul
    _).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp s
      (differentiableAt_id.add (differentiableAt_const 1)))

private lemma mul_invGammaℝDivId_eq {s : ℂ} (hs : s ≠ 0) :
    s * invGammaℝDivId s = (Gammaℝ s)⁻¹ := by
  have hs2 : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  rw [invGammaℝDivId, Gammaℝ_def, Complex.Gamma_add_one (s / 2) hs2, mul_inv, mul_inv,
    ← Complex.cpow_neg, neg_div, neg_neg]
  linear_combination ((Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹) * mul_inv_cancel₀ hs2

private lemma mul_invGammaℂDivId_eq {s : ℂ} (hs : s ≠ 0) :
    s * invGammaℂDivId s = (Gammaℂ s)⁻¹ := by
  rw [invGammaℂDivId, Gammaℂ_def, Complex.Gamma_add_one s hs, mul_inv, mul_inv, mul_inv,
    ← Complex.cpow_neg, neg_neg]
  linear_combination (2⁻¹ * (2 * (Real.pi : ℂ)) ^ s * (Complex.Gamma s)⁻¹) * mul_inv_cancel₀ hs

private lemma analyticAt_sub_taylor_two_isBigO {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    (fun s : ℂ ↦ f s - (f c + deriv f c * (s - c))) =O[𝓝 c] (fun s : ℂ ↦ (s - c) ^ 2) := by
  let g₁ : ℂ → ℂ := dslope f c; let g₂ : ℂ → ℂ := dslope g₁ c
  have hident : ∀ s : ℂ, f s - (f c + deriv f c * (s - c)) = g₂ s * (s - c) ^ 2 := fun s ↦ by
    have h1 : (s - c) * g₁ s = f s - f c := sub_smul_dslope f c s
    have h2 : (s - c) * g₂ s = g₁ s - deriv f c := by
      simpa only [g₁, g₂, dslope_same, smul_eq_mul] using sub_smul_dslope g₁ c s
    linear_combination -h1 - (s - c) * h2
  have hbound : g₂ =O[𝓝 c] (fun _ : ℂ ↦ (1 : ℂ)) :=
    ((hf.dslope c).dslope c).continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  simpa only [hident, one_mul] using hbound.mul (isBigO_refl (fun s : ℂ ↦ (s - c) ^ 2) (𝓝 c))

private lemma iteratedDeriv_pow_zero :
    ∀ i m : ℕ, iteratedDeriv i (fun s : ℂ ↦ s ^ m) 0 = if i = m then (m.factorial : ℂ) else 0
  | 0, 0 | 0, _ + 1 => by simp
  | _ + 1, 0 => by simp [iteratedDeriv_succ']
  | i + 1, m + 1 => by
      have hd : deriv (fun s : ℂ ↦ s ^ (m + 1)) = fun s : ℂ ↦ ((m + 1 : ℕ) : ℂ) * s ^ m :=
        funext fun s ↦ by simp
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero i m]
      by_cases h : i = m <;> simp [h, Nat.factorial_succ]

private lemma iteratedDeriv_pow_mul_zero {m : ℕ} {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) :
    iteratedDeriv (m + 1) (fun s : ℂ ↦ s ^ m * H s) 0 =
      ((m + 1).factorial : ℂ) * deriv H 0 := by
  have hf : ContDiffAt ℂ (m + 1) (fun s : ℂ ↦ s ^ m) 0 := contDiffAt_id.pow m
  change iteratedDeriv (m + 1) ((fun s : ℂ ↦ s ^ m) * H) 0 = _
  rw [iteratedDeriv_mul hf (hH.contDiffAt.of_le le_top), Finset.sum_eq_single m]
  · rw [iteratedDeriv_pow_zero m m, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Nat.choose_succ_self_right, Nat.add_sub_cancel_left, iteratedDeriv_one]
    push_cast; rw [Nat.factorial_succ]; push_cast; ring
  · intro i _ him
    rw [iteratedDeriv_pow_zero i m, ite_eq_right_iff.mpr fun h ↦ absurd h him, mul_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ m))) hm

private lemma rpow_mul_exp_neg_le_const {P η : ℝ} (hη : 0 < η) :
    ∃ M > 0, ∀ x : ℝ, 1 ≤ x → x ^ P * Real.exp (-η * x) ≤ M := by
  set N : ℕ := ⌈P⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hPN : P ≤ (N : ℝ) := (Nat.le_ceil P).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨((N : ℝ) / η) ^ N, by positivity, fun x hx ↦ ?_⟩
  have hstep : (η / (N : ℝ)) * x ≤ Real.exp ((η / (N : ℝ)) * x) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hpow : (η / (N : ℝ)) ^ N * x ^ N ≤ Real.exp (η * x) :=
    ((mul_pow _ _ _).symm.le.trans (pow_le_pow_left₀ (by positivity) hstep N)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hN_pos.ne'])
  have hxP : x ^ P ≤ x ^ N := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx hPN
  have hηN_pos : 0 < (η / (N : ℝ)) ^ N := by positivity
  calc x ^ P * Real.exp (-η * x) ≤ x ^ N * Real.exp (-η * x) :=
        mul_le_mul_of_nonneg_right hxP (Real.exp_pos _).le
    _ = ((N : ℝ) / η) ^ N * (((η / (N : ℝ)) ^ N * x ^ N) * Real.exp (-η * x)) := by
        rw [← inv_div, inv_pow]; field_simp [hηN_pos.ne']
    _ ≤ ((N : ℝ) / η) ^ N * (Real.exp (η * x) * Real.exp (-η * x)) := by gcongr
    _ = ((N : ℝ) / η) ^ N := by
        rw [← Real.exp_add, show η * x + -η * x = 0 by ring, Real.exp_zero, mul_one]

section GeneralNumberField

variable (K : Type*) [Field K] [NumberField K]

private lemma one_le_nrRealPlaces_add_nrComplexPlaces :
    1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  have := card_add_two_mul_card_eq_rank K; have := Module.finrank_pos (R := ℚ) (M := K); omega

private def archQuotient (s : ℂ) : ℂ :=
  (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
    invGammaℝDivId s ^ nrRealPlaces K * invGammaℂDivId s ^ nrComplexPlaces K

private lemma differentiable_archQuotient : Differentiable ℂ (archQuotient K) := fun s ↦ by
  have hD0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))).ne'
  exact (((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hD0)).mul
    ((differentiable_invGammaℝDivId s).pow _)).mul ((differentiable_invGammaℂDivId s).pow _)

private lemma archQuotient_zero :
    archQuotient K 0 = (1 / 2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) := by
  simp [archQuotient, invGammaℝDivId, invGammaℂDivId, Complex.Gamma_one, pow_add]

private lemma pow_mul_archQuotient_eq {s : ℂ} (hs : s ≠ 0) :
    s ^ (nrRealPlaces K + nrComplexPlaces K) * archQuotient K s =
      (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
        (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
  rw [archQuotient, pow_add, ← mul_invGammaℝDivId_eq hs, ← mul_invGammaℂDivId_eq hs,
    mul_pow, mul_pow]; ring

private def dedekindZetaCofactor (s : ℂ) : ℂ :=
  archQuotient K s * (s * completedDedekindZeta₀ K s - (2 * zetaKernelConst K : ℂ) +
    (2 * zetaKernelConst K : ℂ) * s / (s - 1))

private def dedekindZetaReg (s : ℂ) : ℂ :=
  s ^ (nrRealPlaces K + nrComplexPlaces K - 1) * dedekindZetaCofactor K s

private lemma analyticOnNhd_dedekindZetaCofactor :
    AnalyticOnNhd ℂ (dedekindZetaCofactor K) ({1}ᶜ) := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_compl_singleton
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hs)
  refine DifferentiableAt.differentiableWithinAt ((differentiable_archQuotient K s).mul ?_)
  exact (((differentiableAt_id.mul (differentiable_completedDedekindZeta₀ s)).sub
    (differentiableAt_const _)).add
      (((differentiableAt_const _).mul differentiableAt_id).div
        (differentiableAt_id.sub (differentiableAt_const 1)) hs1))

private lemma analyticOnNhd_dedekindZetaReg :
    AnalyticOnNhd ℂ (dedekindZetaReg K) ({1}ᶜ) := fun s hs ↦
  (analyticAt_id.pow _).mul (analyticOnNhd_dedekindZetaCofactor K s hs)

private lemma meromorphic_dedekindZetaReg : Meromorphic (dedekindZetaReg K) := fun s ↦
  ((analyticAt_id.pow _).meromorphicAt).mul
    ((((differentiable_archQuotient K).analyticAt s).meromorphicAt).mul
      ((((analyticAt_id.mul (differentiable_completedDedekindZeta₀.analyticAt s)).sub
        analyticAt_const).meromorphicAt).add
          (((analyticAt_const.mul analyticAt_id).meromorphicAt).div
            ((analyticAt_id.sub analyticAt_const).meromorphicAt))))

private lemma dedekindZetaReg_eq_dedekindZetaCont {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dedekindZetaReg K s = dedekindZetaCont K s := by
  have hr : nrRealPlaces K + nrComplexPlaces K - 1 + 1 = nrRealPlaces K + nrComplexPlaces K :=
    Nat.sub_add_cancel (one_le_nrRealPlaces_add_nrComplexPlaces K)
  have hpoles : s * completedDedekindZeta₀ K s - (2 * zetaKernelConst K : ℂ) +
      (2 * zetaKernelConst K : ℂ) * s / (s - 1) = s * completedDedekindZeta K s := by
    rw [completedDedekindZeta_eq_add_poles]; field_simp [hs0, sub_ne_zero.mpr hs1]
  calc dedekindZetaReg K s
      = (s ^ (nrRealPlaces K + nrComplexPlaces K - 1 + 1) * archQuotient K s) *
          completedDedekindZeta K s := by
        rw [dedekindZetaReg, dedekindZetaCofactor, hpoles, pow_succ]; ring
    _ = dedekindZetaCont K s := by
        rw [hr, pow_mul_archQuotient_eq K hs0, dedekindZetaCont_def]

private lemma dedekindZetaC_eq_dedekindZetaReg {s : ℂ} (hs1 : s ≠ 1) :
    dedekindZetaC K s = dedekindZetaReg K s := by
  rw [dedekindZetaC_def]
  refine meromorphicContinuation_apply (meromorphic_dedekindZetaReg K)
    ((analyticOnNhd_dedekindZetaReg K).mono fun z hz ↦
      mem_compl_singleton_iff.mpr fun h ↦ by subst h; norm_num at hz)
    (fun z hz ↦ ?_) (analyticOnNhd_dedekindZetaReg K s (mem_compl_singleton_iff.mpr hs1))
  rw [dedekindZetaReg_eq_dedekindZetaCont K (fun h ↦ by subst h; norm_num at hz)
    (fun h ↦ by subst h; norm_num at hz), dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]

/-- The continued Dedekind zeta function `TauCeti.LFunctions.dedekindZetaC K` is complex-analytic
on the punctured plane `ℂ \ {1}`. -/
theorem analyticOnNhd_dedekindZetaC_compl_singleton :
    AnalyticOnNhd ℂ (TauCeti.LFunctions.dedekindZetaC K) ({1}ᶜ) :=
  (analyticOnNhd_dedekindZetaReg K).congr isOpen_compl_singleton fun _ hs ↦
    (dedekindZetaC_eq_dedekindZetaReg K (mem_compl_singleton_iff.mp hs)).symm

/-- Away from `s = 0` and `s = 1`, `TauCeti.LFunctions.dedekindZetaC K` agrees pointwise with
Hecke's archimedean continuation `NumberField.Hecke.dedekindZetaCont K`. -/
theorem dedekindZetaC_eq_dedekindZetaCont_of_ne {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    TauCeti.LFunctions.dedekindZetaC K s = Hecke.dedekindZetaCont K s := by
  rw [dedekindZetaC_eq_dedekindZetaReg K hs1, dedekindZetaReg_eq_dedekindZetaCont K hs0 hs1]

/-! ### Part 2: Complex Laurent Expansion at `s = 1` -/

private lemma mul_dedekindZetaC_eventuallyEq_nhdsNE_one :
    (fun s : ℂ ↦ (s - 1) * dedekindZetaC K s) =ᶠ[𝓝[≠] (1 : ℂ)] dedekindZetaMulSubOne K := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)),
    self_mem_nhdsWithin] with s (hs0 : 0 < s.re) (hs1 : s ≠ 1)
  rw [dedekindZetaC_eq_dedekindZetaCont hs0 hs1,
    ← dedekindZetaMulSubOne_eq_mul (fun h ↦ by subst h; norm_num at hs0) hs1]

/-- Complex residue limit at `s = 1`: `(s - 1) * dedekindZetaC K s → dedekindZeta_residue K`
as `s → 1` within `ℂ \ {1}`. -/
theorem tendsto_sub_one_mul_dedekindZetaC_nhdsNE_one :
    Filter.Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s)
      (nhdsWithin 1 ({1}ᶜ)) (nhds (dedekindZeta_residue K : ℂ)) := by
  have hcont := (analyticOnNhd_dedekindZetaMulSubOne (K := K) 1 (by norm_num)).continuousAt
  refine Tendsto.congr' (mul_dedekindZetaC_eventuallyEq_nhdsNE_one K).symm ?_
  simpa only [dedekindZetaMulSubOne_one] using hcont.continuousWithinAt.tendsto

/-- Two-term complex Laurent expansion at `s = 1`: there exists `γK : ℂ` such that
`(s - 1) * dedekindZetaC K s = dedekindZeta_residue K + γK * (s - 1) + O((s - 1) ^ 2)`
as `s → 1` in `ℂ \ {1}`. -/
theorem exists_eq_add_isBigO_sub_one_mul_dedekindZetaC :
    ∃ γK : ℂ, (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s -
      ((dedekindZeta_residue K : ℂ) + γK * (s - 1))) =O[nhdsWithin 1 ({1}ᶜ)]
      (fun s : ℂ ↦ (s - 1) ^ 2) := by
  have han := analyticOnNhd_dedekindZetaMulSubOne (K := K) 1 (by norm_num)
  have hO := (analyticAt_sub_taylor_two_isBigO han).mono (nhdsWithin_le_nhds (s := {1}ᶜ))
  rw [dedekindZetaMulSubOne_one] at hO
  exact ⟨deriv (dedekindZetaMulSubOne K) 1,
    hO.congr' ((mul_dedekindZetaC_eventuallyEq_nhdsNE_one K).symm.sub .rfl) .rfl⟩

/-! ### Part 3: Analytic Class Number Formula and Taylor Expansion at `s = 0` -/

private lemma dedekindZetaCofactor_zero :
    dedekindZetaCofactor K 0 =
      -((Units.regulator K * (classNumber K : ℝ) / (torsionOrder K : ℝ) : ℝ) : ℂ) := by
  set r := nrRealPlaces K + nrComplexPlaces K
  set cK : ℝ := Units.regulator K * (classNumber K : ℝ) / (torsionOrder K : ℝ)
  have hD : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hF0 : 2 * zetaKernelConst K = (2 : ℝ) ^ r * cK := by
    have hrel := two_mul_zetaKernelConst_mul_pi_pow (K := K)
    have habs : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [dedekindZeta_residue_def, habs, mul_pow] at hrel
    refine mul_right_cancel₀ (pow_ne_zero _ Real.pi_ne_zero) (hrel.trans ?_)
    dsimp [r, cK]; rw [pow_add]; field_simp [(Real.sqrt_pos.mpr hD).ne']
  rw [dedekindZetaCofactor, archQuotient_zero]
  simp only [zero_mul, zero_sub, mul_zero, zero_div, add_zero]
  have hF0_C : (2 * zetaKernelConst K : ℂ) = (2 : ℂ) ^ r * (cK : ℂ) := by exact_mod_cast hF0
  have htwo : (1 / 2 : ℂ) ^ r * (2 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(cK : ℂ) * htwo - (1 / 2 : ℂ) ^ r * hF0_C

private lemma deriv_dedekindZetaCofactor_zero :
    deriv (dedekindZetaCofactor K) 0 =
      iteratedDeriv (nrRealPlaces K + nrComplexPlaces K) (dedekindZetaC K) 0 /
        ((nrRealPlaces K + nrComplexPlaces K).factorial : ℂ) := by
  set m := nrRealPlaces K + nrComplexPlaces K - 1
  have hr : m + 1 = nrRealPlaces K + nrComplexPlaces K :=
    Nat.sub_add_cancel (one_le_nrRealPlaces_add_nrComplexPlaces K)
  have han := analyticOnNhd_dedekindZetaCofactor K 0 (mem_compl_singleton_iff.mpr zero_ne_one)
  have hev : dedekindZetaC K =ᶠ[𝓝 (0 : ℂ)] fun s : ℂ ↦ s ^ m * dedekindZetaCofactor K s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (mem_compl_singleton_iff.mpr (zero_ne_one : (0 : ℂ) ≠ 1))] with s hs
    exact dedekindZetaC_eq_dedekindZetaReg K (mem_compl_singleton_iff.mp hs)
  rw [← hr, (hev.iteratedDeriv (m + 1)).eq_of_nhds, iteratedDeriv_pow_mul_zero han,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

private lemma div_pow_dedekindZetaC_eventuallyEq_nhdsNE_zero :
    (fun s : ℂ ↦ dedekindZetaC K s /
      s ^ (nrRealPlaces K + nrComplexPlaces K - 1)) =ᶠ[𝓝[≠] (0 : ℂ)] dedekindZetaCofactor K := by
  filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds
    (mem_compl_singleton_iff.mpr (zero_ne_one : (0 : ℂ) ≠ 1))), self_mem_nhdsWithin]
    with s hs1 (hs0 : s ≠ 0)
  rw [dedekindZetaC_eq_dedekindZetaReg K (mem_compl_singleton_iff.mp hs1), dedekindZetaReg,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hs0)]

/-- **Analytic class number formula at `s = 0`**: as `s → 0` within `ℂ \ {0}`,
`dedekindZetaC K s / s ^ (r₁ + r₂ - 1) → -(R_K * h_K / w_K)`. -/
theorem tendsto_dedekindZetaC_div_pow_nhdsNE_zero :
    Filter.Tendsto
      (fun s : ℂ ↦ TauCeti.LFunctions.dedekindZetaC K s /
        s ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K - 1))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (-((Units.regulator K * (classNumber K : ℝ) / (torsionOrder K : ℝ) : ℝ) : ℂ))) := by
  have han := analyticOnNhd_dedekindZetaCofactor K 0 (mem_compl_singleton_iff.mpr zero_ne_one)
  refine (Tendsto.congr' (div_pow_dedekindZetaC_eventuallyEq_nhdsNE_zero K).symm ?_)
  simpa only [dedekindZetaCofactor_zero] using han.continuousAt.continuousWithinAt.tendsto

/-- **Two-term Taylor expansion at `s = 0`**: up to `O(s ^ 2)` as `s → 0` in `ℂ \ {0}`,
`dedekindZetaC K s / s ^ (r₁ + r₂ - 1)` equals `-(R_K * h_K / w_K)` plus
`(ζ_K^(r₁ + r₂)(0) / (r₁ + r₂)!) * s`. -/
theorem isBigO_dedekindZetaC_div_pow_nhdsNE_zero :
    (fun s : ℂ ↦ TauCeti.LFunctions.dedekindZetaC K s /
        s ^ (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K - 1) -
      (-((Units.regulator K * (classNumber K : ℝ) / (torsionOrder K : ℝ) : ℝ) : ℂ) +
        (iteratedDeriv (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K)
          (TauCeti.LFunctions.dedekindZetaC K) 0 /
          ((InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K).factorial : ℂ)) *
          s)) =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s ^ 2) := by
  have han := analyticOnNhd_dedekindZetaCofactor K 0 (mem_compl_singleton_iff.mpr zero_ne_one)
  have hO := (analyticAt_sub_taylor_two_isBigO han).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [sub_zero, dedekindZetaCofactor_zero, deriv_dedekindZetaCofactor_zero] at hO
  exact hO.congr' ((div_pow_dedekindZetaC_eventuallyEq_nhdsNE_zero K).symm.sub .rfl) .rfl

/-! ### Part 4: Subpolynomial Bound `dedekindZetaCoeff K n = O(n ^ ε)` -/

private lemma norm_localArithmeticFactor_one_le (P : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    ‖IdealArithmeticFunction.localArithmeticFactor (1 : IdealArithmeticFunction K) P m‖ ≤ 1 := by
  by_cases hm : ∃ n : ℕ, Ideal.absNorm P.asIdeal ^ n = m
  · obtain ⟨n, rfl⟩ := hm; rw [IdealArithmeticFunction.localArithmeticFactor_apply_pow]; simp
  · rw [IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ _ hm]
    simp

private lemma norm_prod_localArithmeticFactor_one_prime_pow_le {p : ℕ} (hp : p.Prime)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (k : ℕ) :
    ∀ j ≤ k, ‖(∏ P ∈ T, IdealArithmeticFunction.localArithmeticFactor
      (1 : IdealArithmeticFunction K) P) (p ^ j)‖ ≤ (k + 1 : ℝ) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro j _; rw [Finset.prod_empty, Finset.card_empty, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> simp
  | @insert P T hPT ih =>
      intro j hjk
      let fP := IdealArithmeticFunction.localArithmeticFactor (1 : IdealArithmeticFunction K) P
      let fT := ∏ Q ∈ T,
        IdealArithmeticFunction.localArithmeticFactor (1 : IdealArithmeticFunction K) Q
      rw [Finset.prod_insert hPT, Finset.card_insert_of_notMem hPT]
      change ‖(fP * fT) (p ^ j)‖ ≤ (k + 1 : ℝ) ^ (T.card + 1)
      rw [ArithmeticFunction.mul_apply]
      have hinj : InjOn Prod.fst (Nat.divisorsAntidiagonal (p ^ j) : Set (ℕ × ℕ)) :=
        fun x hx y hy (hxy : x.1 = y.1) ↦ by
          have hx_eq := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have hy_eq := hxy ▸ (Nat.mem_divisorsAntidiagonal.mp hy).1
          have hx1 : x.1 ≠ 0 := fun h0 ↦
            (Nat.mem_divisorsAntidiagonal.mp hx).2 (by rw [← hx_eq, h0, zero_mul])
          exact Prod.ext hxy (mul_left_cancel₀ hx1 (hx_eq.trans hy_eq.symm))
      have hcard_anti : (Nat.divisorsAntidiagonal (p ^ j)).card ≤ k + 1 := by
        have hle := Finset.card_le_card_of_injOn Prod.fst
          (fun _ hx ↦ Nat.fst_mem_divisors_of_mem_antidiagonal hx) hinj
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at hle; omega
      have hterm : ∀ x ∈ Nat.divisorsAntidiagonal (p ^ j),
          ‖fP x.1 * fT x.2‖ ≤ (k + 1 : ℝ) ^ T.card := fun x hx ↦ by
        obtain ⟨i, hi_le, hx2⟩ := (Nat.dvd_prime_pow hp).mp
          ⟨x.1, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp hx).1]⟩
        rw [norm_mul]
        exact (mul_le_mul (norm_localArithmeticFactor_one_le K P x.1)
          (hx2 ▸ ih i (hi_le.trans hjk)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_anti) (by positivity)

omit [NumberField K] in
private lemma isMultiplicative_one_idealArithmeticFunction :
    (1 : IdealArithmeticFunction K).IsMultiplicative :=
  ⟨rfl, fun _ ↦ by simp⟩

private lemma dedekindZetaCoeff_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (dedekindZetaCoeff K (p ^ k) : ℝ) ≤ (k + 1 : ℝ) ^ Module.finrank ℚ K := by
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let S := primesDividing K (p : ℤ) hp_ne
  have hS_mem : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal → P ∈ S := fun P hP ↦
    (mem_primesDividing hp_ne P).mpr
      ((HeightOneSpectrum.intCast_mem_asIdeal_iff P (p : ℤ)).mp (by simpa using hP))
  have hS_card : S.card ≤ Module.finrank ℚ K := by
    have hsub : S ⊆ S.filter (fun P ↦ rationalPrimeBelow P = p) := fun P hP ↦
      Finset.mem_filter.mpr ⟨hP, ((hp.dvd_iff_eq (prime_rationalPrimeBelow P).ne_one).mp
        (Int.natCast_dvd_natCast.mp ((mem_primesDividing hp_ne P).mp hP))).symm⟩
    exact (Finset.card_le_card hsub).trans (card_filter_rationalPrimeBelow_le_finrank S p)
  have heq := IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
    (isMultiplicative_one_idealArithmeticFunction K) hp S hS_mem k
  rw [normCoeff_one_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (pow_ne_zero k hp.ne_zero)] at heq
  rw [show (dedekindZetaCoeff K (p ^ k) : ℝ) = ‖(dedekindZetaCoeff K (p ^ k) : ℂ)‖ by simp, heq]
  exact (norm_prod_localArithmeticFactor_one_prime_pow_le K hp S k k le_rfl).trans
    (pow_le_pow_right₀ (by linarith) hS_card)

private lemma dedekindZetaCoeff_le_card_divisors_pow {n : ℕ} (hn : n ≠ 0) :
    (dedekindZetaCoeff K n : ℝ) ≤ (n.divisors.card : ℝ) ^ Module.finrank ℚ K := by
  have hfac := (isMultiplicative_one_idealArithmeticFunction K).normCoeff
    |>.multiplicative_factorization _ hn
  rw [normCoeff_one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hfac
  rw [show (dedekindZetaCoeff K n : ℝ) = ‖(dedekindZetaCoeff K n : ℂ)‖ by simp, hfac,
    Finsupp.prod, norm_prod, Nat.card_divisors hn, Nat.cast_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [normCoeff_one_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (pow_ne_zero _ hp_prime.ne_zero), Complex.norm_natCast]
  simpa [Nat.cast_add, Nat.cast_one] using
    dedekindZetaCoeff_prime_pow_le K hp_prime (n.factorization p)

/-- **Subpolynomial bound on Dedekind zeta coefficients**: for every `ε > 0`,
`dedekindZetaCoeff K n = O(n ^ ε)` as `n → ∞`. -/
theorem dedekindZetaCoeff_isBigO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ε) := by
  set d := Module.finrank ℚ K
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C, _, hdiv⟩ := exists_pos_card_divisors_le_rpow (div_pos hε hd_pos)
  rw [isBigO_iff]; refine ⟨C ^ d, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn_nn _)]
  calc (dedekindZetaCoeff K n : ℝ)
      ≤ (n.divisors.card : ℝ) ^ d := dedekindZetaCoeff_le_card_divisors_pow K (by omega)
    _ ≤ (C * (n : ℝ) ^ (ε / (d : ℝ))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n) d
    _ = C ^ d * (n : ℝ) ^ ε := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_nn,
          div_mul_cancel₀ _ hd_pos.ne']

/-! ### Part 5: Exponential Vertical-Strip Decay of `dedekindXi K` -/

private lemma norm_dedekindZeta_le_tsum_two {s : ℂ} (hs : 2 ≤ s.re) :
    ‖dedekindZeta K s‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k ↦ (dedekindZetaCoeff K k : ℂ)) 2 n‖ := by
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
  have hs_sum : LSeriesSummable (fun n ↦ (dedekindZetaCoeff K n : ℂ)) s :=
    (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by linarith)
  have h2_sum : LSeriesSummable (fun n ↦ (dedekindZetaCoeff K n : ℂ)) 2 :=
    (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by norm_num)
  refine (norm_tsum_le_tsum_norm hs_sum.norm).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) hs_sum.norm h2_sum.norm)
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      ← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))
        (by simpa using hs))

private lemma exists_norm_dedekindXi_line_le {B δ₀ : ℝ} (hB : 2 ≤ B)
    (hδ₀ : δ₀ < Real.pi * (Module.finrank ℚ K : ℝ) / 4) :
    ∃ C₀ > 0, ∀ t : ℝ, ‖dedekindXi K ((B : ℂ) + (t : ℂ) * I)‖ ≤ C₀ * Real.exp (-δ₀ * |t|) := by
  set r₁ := nrRealPlaces K; set r₂ := nrComplexPlaces K
  have hrank : (r₁ : ℝ) + 2 * (r₂ : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  obtain ⟨_, cR, _, hcR_pos, hGR_bound⟩ := Complex.exists_vertical_Gamma_bounds (B / 2)
  obtain ⟨_, cC, _, hcC_pos, hGC_bound⟩ := Complex.exists_vertical_Gamma_bounds B
  set P : ℝ := 2 + (r₁ : ℝ) * (B / 2 - 1 / 2) + (r₂ : ℝ) * (B - 1 / 2)
  set η : ℝ := Real.pi * (Module.finrank ℚ K : ℝ) / 4 - δ₀
  obtain ⟨M_tail, hM_tail_pos, htail⟩ := rpow_mul_exp_neg_le_const (P := P) (sub_pos.mpr hδ₀)
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  set Z₂ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k ↦ (dedekindZetaCoeff K k : ℂ)) 2 n‖
  have hZ₂_nn : 0 ≤ Z₂ := tsum_nonneg fun _ ↦ norm_nonneg _
  set C_pre : ℝ := (B + 1) ^ 2 * ((discr K).natAbs : ℝ) ^ (B / 2) *
    (Real.pi ^ (-B / 2) * cR) ^ r₁ * (2 * (2 * Real.pi) ^ (-B) * cC) ^ r₂ * (Z₂ + 1)
  set C_large : ℝ := C_pre * M_tail
  have hcont_cpt : Continuous (fun t : ℝ ↦
      ‖dedekindXi K ((B : ℂ) + (t : ℂ) * I)‖ * Real.exp (δ₀ * |t|)) :=
    ((continuous_dedekindXi.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hcont_cpt.continuousOn
  set C_cpt : ℝ := ‖dedekindXi K ((B : ℂ) + (t₀ : ℂ) * I)‖ * Real.exp (δ₀ * |t₀|) + 1
  refine ⟨max C_cpt C_large, lt_max_of_lt_left (by positivity), fun t ↦ ?_⟩
  by_cases ht2 : |t| ≤ 2
  · have hle := (ht₀_max (abs_le.mp ht2)).trans ((lt_add_one _).le.trans (le_max_left _ C_large))
    refine (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans' (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, show δ₀ * |t| + -δ₀ * |t| = 0 by ring, Real.exp_zero, mul_one]
  · push Not at ht2
    have ht1 : 1 ≤ |t| := by linarith
    have ht_pos : 0 < |t| := by linarith
    set s : ℂ := (B : ℂ) + (t : ℂ) * I
    rw [dedekindXi_eq_mul_dedekindZeta (by simp [s]; linarith : 1 < s.re)]
    simp only [norm_mul, norm_pow]
    have haux : ∀ a : ℝ, 0 ≤ a → a ≤ B → ‖(a : ℂ) + (t : ℂ) * I‖ ≤ (B + 1) * |t| :=
      fun a ha _ ↦ (norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_of_nonneg ha, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_I, mul_one]; nlinarith)
    have hpoly : ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ ≤ (B + 1) ^ 2 * |t| ^ (2 : ℝ) := by
      have hs1_n : ‖s - 1‖ ≤ (B + 1) * |t| := by
        rw [show s - 1 = ((B - 1 : ℝ) : ℂ) + (t : ℂ) * I by simp [s]; ring]
        exact haux (B - 1) (by linarith) (by linarith)
      rw [Real.rpow_two]
      exact (mul_le_mul (mul_le_mul (by norm_num) (haux B (by linarith) le_rfl)
        (norm_nonneg _) zero_le_one) hs1_n (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hD_norm :
        ‖(((discr K).natAbs : ℝ) : ℂ) ^ (s / 2)‖ = ((discr K).natAbs : ℝ) ^ (B / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos]; congr 1; simp [s]
    have hpow_stirling : ∀ {g a c α : ℝ}, 0 ≤ g → g ≤ a * |t| ^ c * Real.exp (-α * |t|) →
        ∀ r : ℕ, g ^ r ≤ a ^ r * |t| ^ ((r : ℝ) * c) * Real.exp (-(r : ℝ) * α * |t|) :=
      fun hg h r ↦ (pow_le_pow_left₀ hg h r).trans_eq (by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast ht_pos.le, ← Real.exp_nat_mul]
        congr 1 <;> [congr 1; congr 1] <;> ring)
    have hGR_norm : ‖Gammaℝ s‖ ≤ (Real.pi ^ (-B / 2) * cR) *
        |t| ^ (B / 2 - 1 / 2) * Real.exp (-(Real.pi / 4) * |t|) := by
      have hs2 : s / 2 = ((B / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by simp [s]; ring
      have habs2 : |t / 2| = |t| / 2 := by rw [abs_div]; norm_num
      rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hs2,
        show (-s / 2).re = -B / 2 by simp [s]]
      have hG := (hGR_bound (t / 2) (by linarith)).2
      rw [habs2, show Real.exp (-Real.pi * (|t| / 2) / 2) = Real.exp (-(Real.pi / 4) * |t|) by
        congr 1; ring] at hG
      have hrpow_le : (|t| / 2) ^ (B / 2 - 1 / 2) ≤ |t| ^ (B / 2 - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hG' : cR * (|t| / 2) ^ (B / 2 - 1 / 2) * Real.exp (-(Real.pi / 4) * |t|) ≤
          cR * |t| ^ (B / 2 - 1 / 2) * Real.exp (-(Real.pi / 4) * |t|) := by gcongr
      exact (mul_le_mul_of_nonneg_left (hG.trans hG') (by positivity)).trans_eq (by ring)
    have hGC_norm : ‖Gammaℂ s‖ ≤ (2 * (2 * Real.pi) ^ (-B) * cC) *
        |t| ^ (B - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) := by
      rw [Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), show (-s).re = -B by simp [s]]
      refine (mul_le_mul_of_nonneg_left (hGC_bound t ht1).2 (by positivity)).trans_eq ?_
      rw [show -Real.pi * |t| / 2 = -(Real.pi / 2) * |t| by ring]; ring
    have hZ_norm : ‖dedekindZeta K s‖ ≤ Z₂ + 1 :=
      (norm_dedekindZeta_le_tsum_two K (by simp [s]; linarith)).trans (by linarith)
    have hGR_pow := hpow_stirling (norm_nonneg _) hGR_norm r₁
    have hGC_pow := hpow_stirling (norm_nonneg _) hGC_norm r₂
    have hcomb_rpow : |t| ^ (2 : ℝ) * |t| ^ ((r₁ : ℝ) * (B / 2 - 1 / 2)) *
        |t| ^ ((r₂ : ℝ) * (B - 1 / 2)) = |t| ^ P := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    have hcomb_exp : Real.exp (-(r₁ : ℝ) * (Real.pi / 4) * |t|) *
        Real.exp (-(r₂ : ℝ) * (Real.pi / 2) * |t|) =
        Real.exp (-η * |t|) * Real.exp (-δ₀ * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [η]
      linear_combination -(Real.pi * |t| / 4) * hrank
    calc ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ * ‖(((discr K).natAbs : ℝ) : ℂ) ^ (s / 2)‖ *
            ‖Gammaℝ s‖ ^ r₁ * ‖Gammaℂ s‖ ^ r₂ * ‖dedekindZeta K s‖
        ≤ ((B + 1) ^ 2 * |t| ^ (2 : ℝ)) * ((discr K).natAbs : ℝ) ^ (B / 2) *
            ((Real.pi ^ (-B / 2) * cR) ^ r₁ * |t| ^ ((r₁ : ℝ) * (B / 2 - 1 / 2)) *
              Real.exp (-(r₁ : ℝ) * (Real.pi / 4) * |t|)) *
            ((2 * (2 * Real.pi) ^ (-B) * cC) ^ r₂ * |t| ^ ((r₂ : ℝ) * (B - 1 / 2)) *
              Real.exp (-(r₂ : ℝ) * (Real.pi / 2) * |t|)) * (Z₂ + 1) := by rw [hD_norm]; gcongr
      _ = C_pre * (|t| ^ (2 : ℝ) * |t| ^ ((r₁ : ℝ) * (B / 2 - 1 / 2)) *
              |t| ^ ((r₂ : ℝ) * (B - 1 / 2))) *
            (Real.exp (-(r₁ : ℝ) * (Real.pi / 4) * |t|) *
              Real.exp (-(r₂ : ℝ) * (Real.pi / 2) * |t|)) := by dsimp [C_pre]; ring
      _ = C_pre * (|t| ^ P * Real.exp (-η * |t|)) * Real.exp (-δ₀ * |t|) := by
          rw [hcomb_rpow, hcomb_exp]; ring
      _ ≤ C_large * Real.exp (-δ₀ * |t|) := by
          dsimp [C_large]; have : 0 ≤ C_pre := by positivity
          gcongr; exact htail |t| ht1
      _ ≤ max C_cpt C_large * Real.exp (-δ₀ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Exponential vertical-strip decay of `dedekindXi K`**: on any vertical strip `a ≤ s.re ≤ b`
and for any decay rate `δ < π * [K : ℚ] / 4`, there exists `C > 0` such that
`‖dedekindXi K s‖ ≤ C * Real.exp (-δ * |s.im|)`. -/
theorem exists_norm_dedekindXi_le_exp_neg_mul {a b δ : ℝ}
    (hδ : δ < Real.pi * (Module.finrank ℚ K : ℝ) / 4) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖dedekindXi K s‖ ≤ C * Real.exp (-δ * |s.im|) := by
  have hd_pos : 0 < Real.pi * (Module.finrank ℚ K : ℝ) / 4 := by
    have : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos; positivity
  set δ₀ : ℝ := max δ 0; set B : ℝ := max (max b (1 - a)) 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hδ₀_lt : δ₀ < Real.pi * (Module.finrank ℚ K : ℝ) / 4 := max_lt hδ hd_pos
  have hbB : b ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have haB : 1 - B ≤ a := by linarith [(le_max_right b (1 - a)).trans (le_max_left _ 2)]
  obtain ⟨C₀, hC₀_pos, hline⟩ := exists_norm_dedekindXi_line_le K hB2 hδ₀_lt
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-I * (δ₀ : ℂ) * z) * dedekindXi K z
  have hg_diff : Differentiable ℂ g := fun z ↦
    (((differentiableAt_const (-I * (δ₀ : ℂ))).mul differentiableAt_id).cexp).mul
      (differentiable_dedekindXi z)
  have hg_ord : IsFiniteOrder g := by
    simpa only [add_zero] using (isFiniteOrder_cexp.comp_mul_add (-I * (δ₀ : ℂ)) 0).mul
      (orderLE_dedekindXi_one K).isFiniteOrder
  have hnorm_g : ∀ w : ℂ, ‖g w‖ = Real.exp (δ₀ * w.im) * ‖dedekindXi K w‖ := fun w ↦ by
    dsimp [g]; rw [norm_mul, Complex.norm_exp]; congr 2; simp [Complex.mul_re, Complex.mul_im]
  have hbd_of_xi : ∀ w : ℂ, ‖dedekindXi K w‖ ≤ C₀ * Real.exp (-δ₀ * |w.im|) → ‖g w‖ ≤ C₀ :=
    fun w hw ↦ by
      have hle_exp : Real.exp (δ₀ * (w.im - |w.im|)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr (le_abs_self w.im)))
      calc ‖g w‖ ≤ Real.exp (δ₀ * w.im) * (C₀ * Real.exp (-δ₀ * |w.im|)) := by
            rw [hnorm_g]; exact mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
        _ = C₀ * Real.exp (δ₀ * (w.im - |w.im|)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ C₀ := (mul_le_mul_of_nonneg_left hle_exp hC₀_pos.le).trans_eq (mul_one _)
  have hbd_right : ∀ w : ℂ, w.re = B → ‖g w‖ ≤ C₀ := fun w hw ↦ hbd_of_xi w (by
    have hw_eq : w = (B : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    simpa only [← hw_eq] using hline w.im)
  have hbd_left : ∀ w : ℂ, w.re = 1 - B → ‖g w‖ ≤ C₀ := fun w hw ↦ hbd_of_xi w (by
    have h1w : 1 - w = (B : ℂ) + ((-w.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hw]
    rw [← dedekindXi_one_sub, h1w]; simpa only [abs_neg] using hline (-w.im))
  have hstrip_upper : ∀ z : ℂ, z.re ∈ Icc (1 - B) B → 0 ≤ z.im →
      ‖dedekindXi K z‖ ≤ C₀ * Real.exp (-δ₀ * |z.im|) := fun z hz hzim ↦ by
    have hg_le : ‖g z‖ ≤ C₀ := PhragmenLindelof.vertical_strip_of_isFiniteOrder
      (by linarith [le_max_right (max b (1 - a)) 2] : 1 - B < B)
      hg_diff.diffContOnCl hg_ord hbd_left hbd_right hz
    rw [hnorm_g z] at hg_le; rw [abs_of_nonneg hzim]
    refine (mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le).trans' (le_of_eq ?_)
    rw [mul_right_comm, ← Real.exp_add, show δ₀ * z.im + -δ₀ * z.im = 0 by ring,
      Real.exp_zero, one_mul]
  refine ⟨C₀, hC₀_pos, fun s hsa hsb ↦ ?_⟩
  have hsB : s.re ∈ Icc (1 - B) B := ⟨haB.trans hsa, hsb.trans hbB⟩
  have hδ₀_bound : ‖dedekindXi K s‖ ≤ C₀ * Real.exp (-δ₀ * |s.im|) := by
    by_cases hsim : 0 ≤ s.im
    · exact hstrip_upper s hsB hsim
    · push Not at hsim
      simpa [dedekindXi_conj, norm_conj] using
        hstrip_upper (conj s) (by simpa using hsB) (by simp; linarith)
  exact hδ₀_bound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [le_max_left δ 0, abs_nonneg s.im])) hC₀_pos.le)

end GeneralNumberField

/-- For the rational field `ℚ`, `TauCeti.LFunctions.dedekindZetaC ℚ` agrees with `riemannZeta` on
all of `ℂ \ {1}`. -/
theorem dedekindZetaC_rat_eq_riemannZeta {s : ℂ} (hs1 : s ≠ 1) :
    TauCeti.LFunctions.dedekindZetaC ℚ s = riemannZeta s := by
  have hs1' := mem_compl_singleton_iff.mpr hs1
  have hmero : Meromorphic (dedekindZetaC ℚ) := fun z ↦
    (meromorphicNFOn_dedekindZetaC ℚ).meromorphicOn z (mem_univ z)
  have han_riem : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ) := DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (differentiableAt_riemannZeta
      (mem_compl_singleton_iff.mp hz)).differentiableWithinAt) isOpen_compl_singleton
  refine eq_of_meromorphic_of_eqOn_halfPlane (σ := 1) hmero meromorphic_riemannZeta
    (fun z hz ↦ ?_) (analyticOnNhd_dedekindZetaC_compl_singleton ℚ s hs1') (han_riem s hs1')
  rw [dedekindZetaC_eq_dedekindZetaCont (zero_lt_one.trans hz)
      (fun h ↦ by subst h; norm_num at hz),
    dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz, dedekindZeta_eq_LSeries_dedekindZetaCoeff,
    ← LSeries_one_eq_riemannZeta hz]
  congr 1; ext n; simp [dedekindZetaCoeff_rat]

end NumberField
