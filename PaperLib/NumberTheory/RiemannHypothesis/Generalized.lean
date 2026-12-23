module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# The Generalized Riemann Hypothesis for Dirichlet L-Functions

This module formalizes the canonical open-conjecture predicates for the Riemann hypothesis for
individual complex Dirichlet characters (`DirichletCharacter.RiemannHypothesis`) and the
Generalized Riemann Hypothesis across all moduli and characters (`GeneralizedRiemannHypothesis`),
together with their unconditional critical-strip zero symmetries, equivalences in Lean with standard
axioms,
conditional nonvanishing and real-axis positivity consequences, and unconditional boundary-sharpness
witnesses.

All open conjectures are stated purely as `Prop` predicates following Mathlib's `RiemannHypothesis`
pattern; every theorem in this file is proved unconditionally under standard Lean axioms.

## Main declarations

- `DirichletCharacter.LFunction_eq_zero_iff_completedLFunction_eq_zero`,
  `DirichletCharacter.LFunction_primitiveCharacter_eq_zero_iff`,
  `DirichletCharacter.LFunction_one_sub_eq_zero_iff`,
  `DirichletCharacter.LFunction_one_sub_conj_eq_zero_iff`,
  `riemannZeta_one_sub_eq_zero_iff`, `riemannZeta_one_sub_conj_eq_zero_iff`:
  unconditional critical-strip zero symmetries for Dirichlet $L$-functions and the Riemann zeta
  function (building on `TauCeti`'s `DirichletCharacter.gammaFactor_ne_zero_of_re_pos`).
- `DirichletCharacter.RiemannHypothesis`, `DirichletCharacter.riemannHypothesis_def`,
  `DirichletCharacter.riemannHypothesis_iff`, `GeneralizedRiemannHypothesis`,
  `generalizedRiemannHypothesis_def`, `generalizedRiemannHypothesis_iff`:
  canonical open-conjecture predicates for an individual Dirichlet character and for all moduli.
- `DirichletCharacter.riemannHypothesis_iff_re_pos`,
  `DirichletCharacter.riemannHypothesis_iff_re_pos_of_ne_one`,
  `DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re`,
  `DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re_of_ne_one`,
  `DirichletCharacter.riemannHypothesis_iff_gammaFactor_ne_zero`,
  `DirichletCharacter.riemannHypothesis_changeLevel_iff`,
  `DirichletCharacter.riemannHypothesis_primitiveCharacter_iff`,
  `DirichletCharacter.riemannHypothesis_inv_iff`,
  `DirichletCharacter.riemannHypothesis_modOne_iff`,
  `DirichletCharacter.riemannHypothesis_one_iff`,
  `riemannHypothesis_iff_strip`, `riemannHypothesis_iff_ne_zero_of_half_lt_re`: proved in Lean with
  standard axioms, reformulations and invariance under level change, reduction to the primitive
  character,
  inversion, and identification with Mathlib's `RiemannHypothesis` on principal characters.
- `generalizedRiemannHypothesis_iff_isPrimitive`,
  `generalizedRiemannHypothesis_iff_ne_zero_of_half_lt_re`,
  `GeneralizedRiemannHypothesis.dirichlet`, `GeneralizedRiemannHypothesis.riemannHypothesis`,
  `DirichletCharacter.RiemannHypothesis.LFunction_ne_zero_of_half_lt_re`,
  `DirichletCharacter.RiemannHypothesis.LFunction_ne_zero_of_half_lt_re_of_ne_one`,
  `DirichletCharacter.RiemannHypothesis.LFunction_ne_zero_of_re_lt_half`,
  `riemannZeta_ne_zero_of_half_lt_re`,
  `GeneralizedRiemannHypothesis.LFunction_ne_zero_of_half_lt_re`,
  `GeneralizedRiemannHypothesis.LFunction_ne_zero_of_half_lt_re_of_ne_one`,
  `DirichletCharacter.RiemannHypothesis.LFunction_pos_of_isQuadratic`,
  `DirichletCharacter.RiemannHypothesis.LFunction_nonneg_half_of_isQuadratic`,
  `GeneralizedRiemannHypothesis.LFunction_pos_of_isQuadratic`:
  global GRH equivalences and conditional nonvanishing and quadratic real-axis positivity results.
- `DirichletCharacter.LFunction_trivChar_two_zero`,
  `DirichletCharacter.LFunction_trivChar_two_imag_zero`,
  `riemannZeta_ne_zero_of_real_mem_Ioo`:
  unconditional imaginary-axis zeros of the imprimitive principal character modulo $2$ and
  nonvanishing of $\zeta(\sigma)$ for real $0 < \sigma < 1$.
-/

public section

open Complex
open scoped ComplexConjugate ComplexOrder

/-! ### 1. Unconditional critical-strip zero symmetries -/

namespace DirichletCharacter

/-- On the open right half-plane $\mathrm{Re}(s) > 0$, the Dirichlet $L$-function and its completed
$L$-function have the same zeros. -/
theorem LFunction_eq_zero_iff_completedLFunction_eq_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = 0 ↔ χ.completedLFunction s = 0 := by
  have hs₀ : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl hs₀), div_eq_zero_iff,
    or_iff_left (χ.gammaFactor_ne_zero_of_re_pos hs)]

/-- On the open right half-plane $\mathrm{Re}(s) > 0$ (away from $s = 1$ when $\chi$ is principal),
a Dirichlet $L$-function has the same zeros as the $L$-function of its associated primitive
character. -/
theorem LFunction_primitiveCharacter_eq_zero_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = 0 ↔
      @LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s = 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 :=
    h.imp_left fun hχ h1 ↦ hχ (by
      rw [← χ.changeLevel_primitiveCharacter]
      exact (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h1)
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact LFunction_changeLevel_eq_zero_iff χ.primitiveCharacter χ.conductor_dvd_level hs h'

private lemma LFunction_one_sub_eq_zero_iff_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    χ.LFunction (1 - s) = 0 ↔ χ⁻¹.LFunction s = 0 := by
  have h1s : 0 < (1 - s).re := by simp [hs₁]
  rw [LFunction_eq_zero_iff_completedLFunction_eq_zero χ h1s,
    LFunction_eq_zero_iff_completedLFunction_eq_zero χ⁻¹ hs₀,
    hχ.completedLFunction_one_sub s]
  have hN : (N : ℂ) ^ (s - 1 / 2) ≠ 0 := by
    rw [ne_eq, cpow_eq_zero_iff]
    rintro ⟨hN0, -⟩
    exact NeZero.ne N (Nat.cast_eq_zero.mp hN0)
  simp only [mul_eq_zero, hN, rootNumber_ne_zero hχ, false_or]

/-- In the open critical strip $0 < \mathrm{Re}(s) < 1$, the functional equation relates zeros of
$L(1 - s, \chi)$ to zeros of $L(s, \chi^{-1})$ for every Dirichlet character $\chi$ (primitive or
imprimitive). -/
theorem LFunction_one_sub_eq_zero_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    χ.LFunction (1 - s) = 0 ↔ χ⁻¹.LFunction s = 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1s_pos : 0 < (1 - s).re := by simp [hs₁]
  have h1s_ne : 1 - s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hs_ne : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hinv : changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ = χ⁻¹ := by
    rw [map_inv, χ.changeLevel_primitiveCharacter]
  rw [LFunction_primitiveCharacter_eq_zero_iff χ h1s_pos (.inr h1s_ne),
    LFunction_one_sub_eq_zero_iff_of_isPrimitive χ.primitiveCharacter_isPrimitive hs₀ hs₁,
    ← LFunction_changeLevel_eq_zero_iff χ.primitiveCharacter⁻¹ χ.conductor_dvd_level hs₀
      (.inr hs_ne),
    hinv]

/-- In the open critical strip $0 < \mathrm{Re}(s) < 1$, zeros of $L(s, \chi)$ are symmetric
across the critical line $\mathrm{Re}(s) = 1 / 2$ via the reflection $s \mapsto 1 - \bar{s}$. -/
theorem LFunction_one_sub_conj_eq_zero_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    χ.LFunction (1 - conj s) = 0 ↔ χ.LFunction s = 0 := by
  rw [LFunction_one_sub_eq_zero_iff χ (by simpa using hs₀) (by simpa using hs₁),
    LFunction_inv_conj_eq_zero_iff]

end DirichletCharacter

/-- In the open critical strip $0 < \mathrm{Re}(s) < 1$, $\zeta(1 - s) = 0$ if and only if
$\zeta(s) = 0$. -/
theorem riemannZeta_one_sub_eq_zero_iff {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  have h := DirichletCharacter.LFunction_one_sub_eq_zero_iff (1 : DirichletCharacter ℂ 1) hs₀ hs₁
  simpa only [inv_one, DirichletCharacter.LFunction_modOne_eq] using h

/-- In the open critical strip $0 < \mathrm{Re}(s) < 1$, $\zeta(1 - \bar{s}) = 0$ if and only if
$\zeta(s) = 0$. -/
theorem riemannZeta_one_sub_conj_eq_zero_iff {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    riemannZeta (1 - conj s) = 0 ↔ riemannZeta s = 0 := by
  have h :=
    DirichletCharacter.LFunction_one_sub_conj_eq_zero_iff (1 : DirichletCharacter ℂ 1) hs₀ hs₁
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h

/-! ### 2. Canonical open-conjecture definitions -/

namespace DirichletCharacter

/-- The **Riemann hypothesis for a Dirichlet character** $\chi$ modulo $N \ge 1$: every zero of
the analytically continued $L$-function $L(s, \chi)$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ lies on the critical line $\mathrm{Re}(s) = 1 / 2$. -/
@[expose]
def RiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Definitional equality for `DirichletCharacter.RiemannHypothesis`. -/
lemma riemannHypothesis_def {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.RiemannHypothesis =
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 :=
  rfl

/-- Unfolding characterization of `DirichletCharacter.RiemannHypothesis`. -/
theorem riemannHypothesis_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 :=
  Iff.rfl

end DirichletCharacter

/-- The **Generalized Riemann Hypothesis (GRH)** for Dirichlet $L$-functions: for every modulus
$N \ge 1$ and every complex Dirichlet character $\chi$ modulo $N$, every zero of $L(s, \chi)$ in
the open critical strip $0 < \mathrm{Re}(s) < 1$ satisfies $\mathrm{Re}(s) = 1 / 2$. -/
@[expose]
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.RiemannHypothesis

/-- Definitional equality for `GeneralizedRiemannHypothesis`. -/
lemma generalizedRiemannHypothesis_def :
    GeneralizedRiemannHypothesis =
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.RiemannHypothesis :=
  rfl

/-- Unfolding characterization of `GeneralizedRiemannHypothesis`. -/
theorem generalizedRiemannHypothesis_iff :
    GeneralizedRiemannHypothesis ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.RiemannHypothesis :=
  Iff.rfl

/-! ### 3. Under standard Lean axioms, equivalences -/

namespace DirichletCharacter

/-- A Dirichlet character $\chi$ satisfies the Riemann hypothesis if and only if every zero of
$L(s, \chi)$ in the open right half-plane $\mathrm{Re}(s) > 0$ away from $s = 1$ has
$\mathrm{Re}(s) = 1 / 2$. -/
theorem riemannHypothesis_iff_re_pos {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs₀ hs₁ hL ↦ ?_, fun h s hs₀ hs₁ hL ↦ ?_⟩
  · have hlt : s.re < 1 := by
      by_contra hge
      exact LFunction_ne_zero_of_one_le_re χ (.inr hs₁) (not_lt.mp hge) hL
    exact h s hs₀ hlt hL
  · have hs_ne : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
    exact h s hs₀ hs_ne hL

/-- For a nonprincipal Dirichlet character $\chi \neq 1$, the Riemann hypothesis holds if and only
if every zero of $L(s, \chi)$ in $\mathrm{Re}(s) > 0$ satisfies $\mathrm{Re}(s) = 1 / 2$. -/
theorem riemannHypothesis_iff_re_pos_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    χ.RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → χ.LFunction s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs₀ hL ↦ ?_, fun h s hs₀ _ hL ↦ h s hs₀ hL⟩
  have hlt : s.re < 1 := by
    by_contra hge
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hL
  exact h s hs₀ hlt hL

/-- A Dirichlet character $\chi$ satisfies the Riemann hypothesis if and only if $L(s, \chi)$ has
no zeros in the open half-plane $\mathrm{Re}(s) > 1 / 2$ away from $s = 1$. -/
theorem riemannHypothesis_iff_ne_zero_of_half_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    χ.RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → χ.LFunction s ≠ 0 := by
  refine ⟨fun h s hs hs₁ hL ↦ ?_, fun h s hs₀ hs₁ hL ↦ ?_⟩
  · have hre := (riemannHypothesis_iff_re_pos χ).mp h s (by linarith) hs₁ hL
    linarith
  · rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · have h1s_half : 1 / 2 < (1 - conj s).re := by simp; linarith
      have h1s_ne : 1 - conj s ≠ 1 := fun he ↦ by
        have hre := congrArg Complex.re he
        simp at hre
        linarith
      exact False.elim (h (1 - conj s) h1s_half h1s_ne
        ((LFunction_one_sub_conj_eq_zero_iff χ hs₀ hs₁).mpr hL))
    · exact heq
    · have hs_ne : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
      exact False.elim (h s hgt hs_ne hL)

/-- For a nonprincipal Dirichlet character $\chi \neq 1$, the Riemann hypothesis holds if and only
if $L(s, \chi)$ is nonvanishing throughout the half-plane $\mathrm{Re}(s) > 1 / 2$. -/
theorem riemannHypothesis_iff_ne_zero_of_half_lt_re_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    χ.RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0 := by
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  refine ⟨fun h s hs ↦ ?_, fun h s hs _ ↦ h s hs⟩
  rcases eq_or_ne s 1 with rfl | hs₁
  · exact LFunction_apply_one_ne_zero hχ
  · exact h s hs hs₁

/-- For a primitive Dirichlet character $\chi$, the Riemann hypothesis holds if and only if every
zero of $L(s, \chi)$ away from the zeros of its archimedean Gamma factor and $s = 1$ lies on the
critical line $\mathrm{Re}(s) = 1 / 2$. -/
theorem riemannHypothesis_iff_gammaFactor_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ.RiemannHypothesis ↔
      ∀ s : ℂ, χ.LFunction s = 0 → χ.gammaFactor s ≠ 0 → s ≠ 1 → s.re = 1 / 2 := by
  refine ⟨fun h s hL hγ hs₁ ↦ ?_, fun h s hs₀ hs₁ hL ↦ ?_⟩
  · have hs₀ : 0 < s.re := by
      by_contra hle
      exact hγ ((LFunction_eq_zero_iff_of_re_nonpos hχ (not_lt.mp hle)).mp hL).1
    exact (riemannHypothesis_iff_re_pos χ).mp h s hs₀ hs₁ hL
  · have hs₁' : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
    exact h s hL (gammaFactor_ne_zero_of_re_pos χ hs₀) hs₁'

/-- Raising the level of a Dirichlet character preserves the Riemann hypothesis. -/
theorem riemannHypothesis_changeLevel_iff {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) :
    (changeLevel hMN χ).RiemannHypothesis ↔ χ.RiemannHypothesis := by
  refine ⟨fun h s hs₀ hs₁ hL ↦ ?_, fun h s hs₀ hs₁ hL ↦ ?_⟩
  · have hs_ne : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
    exact h s hs₀ hs₁ ((LFunction_changeLevel_eq_zero_iff χ hMN hs₀ (.inr hs_ne)).mpr hL)
  · have hs_ne : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
    exact h s hs₀ hs₁ ((LFunction_changeLevel_eq_zero_iff χ hMN hs₀ (.inr hs_ne)).mp hL)

/-- A Dirichlet character satisfies the Riemann hypothesis if and only if its associated primitive
character does. -/
theorem riemannHypothesis_primitiveCharacter_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    @RiemannHypothesis _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ↔
      χ.RiemannHypothesis := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
  exact (riemannHypothesis_changeLevel_iff χ.conductor_dvd_level χ.primitiveCharacter).symm

/-- A Dirichlet character satisfies the Riemann hypothesis if and only if its inverse does. -/
theorem riemannHypothesis_inv_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ⁻¹.RiemannHypothesis ↔ χ.RiemannHypothesis := by
  have aux : ∀ ψ : DirichletCharacter ℂ N, ψ.RiemannHypothesis → ψ⁻¹.RiemannHypothesis := by
    intro ψ hψ s hs₀ hs₁ hL
    have hL' : ψ.LFunction (conj s) = 0 := by
      simpa using (LFunction_inv_conj_eq_zero_iff ψ (conj s)).mp (by simpa using hL)
    simpa using hψ (conj s) (by simpa using hs₀) (by simpa using hs₁) hL'
  exact ⟨fun h ↦ inv_inv χ ▸ aux χ⁻¹ h, aux χ⟩

end DirichletCharacter

/-- Mathlib's `RiemannHypothesis` is equivalent to every zero of $\zeta(s)$ in the open critical
strip $0 < \mathrm{Re}(s) < 1$ lying on $\mathrm{Re}(s) = 1 / 2$. -/
theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hs₀ hs₁ hζ ↦ ?_, fun h s hζ htriv hs₁ ↦ ?_⟩
  · have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im,
        natCast_im, one_im, add_zero, mul_zero, sub_zero] at hs₀
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs₁' : s ≠ 1 := fun hs ↦ by simp [hs] at hs₁
    exact h s hζ htriv hs₁'
  · have hs₀ : 0 < s.re := by
      by_contra hle
      exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
    have hs₁' : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
    exact h s hs₀ hs₁' hζ

namespace DirichletCharacter

/-- For the unique Dirichlet character modulo $1$, `DirichletCharacter.RiemannHypothesis` agrees
with Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_modOne_iff (χ : DirichletCharacter ℂ 1) :
    χ.RiemannHypothesis ↔ _root_.RiemannHypothesis := by
  rw [riemannHypothesis_iff, LFunction_modOne_eq, riemannHypothesis_iff_strip]

/-- For every modulus $N \ge 1$, the Riemann hypothesis for the principal character modulo $N$ is
equivalent to Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_one_iff (N : ℕ) [NeZero N] :
    (1 : DirichletCharacter ℂ N).RiemannHypothesis ↔ _root_.RiemannHypothesis := by
  rw [← changeLevel_one (one_dvd N), riemannHypothesis_changeLevel_iff,
    riemannHypothesis_modOne_iff]

end DirichletCharacter

/-- Mathlib's `RiemannHypothesis` is equivalent to nonvanishing of $\zeta(s)$ on the half-plane
$\mathrm{Re}(s) > 1 / 2$ away from $s = 1$. -/
theorem riemannHypothesis_iff_ne_zero_of_half_lt_re :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  rw [← DirichletCharacter.riemannHypothesis_modOne_iff 1,
    DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re,
    DirichletCharacter.LFunction_modOne_eq]

/-! ### 4. Global GRH equivalences and conditional corollaries -/

/-- The Generalized Riemann Hypothesis holds for all Dirichlet characters if and only if it holds
for all primitive Dirichlet characters. -/
theorem generalizedRiemannHypothesis_iff_isPrimitive :
    GeneralizedRiemannHypothesis ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → χ.RiemannHypothesis := by
  refine ⟨fun h N _ χ _ ↦ h N χ, fun h N _ χ ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact (DirichletCharacter.riemannHypothesis_primitiveCharacter_iff χ).mp
    (h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive)

/-- The Generalized Riemann Hypothesis is equivalent to nonvanishing of all Dirichlet $L$-functions
on the open half-plane $\mathrm{Re}(s) > 1 / 2$ away from $s = 1$. -/
theorem generalizedRiemannHypothesis_iff_ne_zero_of_half_lt_re :
    GeneralizedRiemannHypothesis ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → s ≠ 1 → χ.LFunction s ≠ 0 := by
  simp only [generalizedRiemannHypothesis_iff,
    DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re]

/-- Specialization of `GeneralizedRiemannHypothesis` to an individual Dirichlet character. -/
theorem GeneralizedRiemannHypothesis.dirichlet (h : GeneralizedRiemannHypothesis)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.RiemannHypothesis :=
  h N χ

/-- The Generalized Riemann Hypothesis implies the classical `RiemannHypothesis`. -/
theorem GeneralizedRiemannHypothesis.riemannHypothesis (h : GeneralizedRiemannHypothesis) :
    RiemannHypothesis :=
  (DirichletCharacter.riemannHypothesis_modOne_iff 1).mp (h 1 1)

/-- Under the Riemann hypothesis for $\chi$, $L(s, \chi) \neq 0$ whenever $\mathrm{Re}(s) > 1 / 2$
and $s \neq 1$. -/
theorem DirichletCharacter.RiemannHypothesis.LFunction_ne_zero_of_half_lt_re
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ.RiemannHypothesis)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : χ.LFunction s ≠ 0 :=
  (DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re χ).mp h s hs hs₁

/-- Under the Riemann hypothesis for a nonprincipal character $\chi \neq 1$, $L(s, \chi) \neq 0$
throughout the open half-plane $\mathrm{Re}(s) > 1 / 2$. -/
theorem DirichletCharacter.RiemannHypothesis.LFunction_ne_zero_of_half_lt_re_of_ne_one
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ.RiemannHypothesis)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 :=
  (DirichletCharacter.riemannHypothesis_iff_ne_zero_of_half_lt_re_of_ne_one hχ).mp h s hs

/-- Under the Riemann hypothesis for $\chi$, $L(s, \chi) \neq 0$ on the left half of the critical
strip $0 < \mathrm{Re}(s) < 1 / 2$. -/
theorem DirichletCharacter.RiemannHypothesis.LFunction_ne_zero_of_re_lt_half
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ.RiemannHypothesis)
    {s : ℂ} (hs₀ : 0 < s.re) (hs : s.re < 1 / 2) : χ.LFunction s ≠ 0 :=
  fun hL ↦ hs.ne (h s hs₀ (by linarith) hL)

/-- Under `RiemannHypothesis`, $\zeta(s) \neq 0$ whenever $\mathrm{Re}(s) > 1 / 2$ and
$s \neq 1$. -/
theorem riemannZeta_ne_zero_of_half_lt_re (h : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 :=
  riemannHypothesis_iff_ne_zero_of_half_lt_re.mp h s hs hs₁

/-- Under `GeneralizedRiemannHypothesis`, $L(s, \chi) \neq 0$ whenever $\mathrm{Re}(s) > 1 / 2$
and $s \neq 1$. -/
theorem GeneralizedRiemannHypothesis.LFunction_ne_zero_of_half_lt_re
    (h : GeneralizedRiemannHypothesis) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : χ.LFunction s ≠ 0 :=
  (h.dirichlet χ).LFunction_ne_zero_of_half_lt_re hs hs₁

/-- Under `GeneralizedRiemannHypothesis`, every nonprincipal character $\chi \neq 1$ satisfies
$L(s, \chi) \neq 0$ whenever $\mathrm{Re}(s) > 1 / 2$. -/
theorem GeneralizedRiemannHypothesis.LFunction_ne_zero_of_half_lt_re_of_ne_one
    (h : GeneralizedRiemannHypothesis) {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 :=
  (h.dirichlet χ).LFunction_ne_zero_of_half_lt_re_of_ne_one hχ hs

/-- Under the Riemann hypothesis for a nontrivial quadratic Dirichlet character $\chi$,
$L(\beta, \chi) > 0$ (in `ComplexOrder`) for every real $\beta > 1 / 2$. -/
theorem DirichletCharacter.RiemannHypothesis.LFunction_pos_of_isQuadratic
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ.RiemannHypothesis)
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) {β : ℝ} (hβ : 1 / 2 < β) :
    0 < χ.LFunction β :=
  DirichletCharacter.LFunction_pos_of_forall_ne_zero hχ hχ₁ fun σ hσ ↦
    h.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ₁ (by simpa using hβ.trans_le hσ.1)

/-- Under the Riemann hypothesis for a nontrivial quadratic Dirichlet character $\chi$, the central
value satisfies $L(1 / 2, \chi) \ge 0$ (in `ComplexOrder`). -/
theorem DirichletCharacter.RiemannHypothesis.LFunction_nonneg_half_of_isQuadratic
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ.RiemannHypothesis)
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) :
    0 ≤ χ.LFunction (1 / 2) := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [← hcast]
  exact DirichletCharacter.LFunction_nonneg_of_forall_ne_zero hχ hχ₁ fun σ hσ ↦
    h.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ₁ (by simpa using hσ.1)

/-- Under `GeneralizedRiemannHypothesis`, every nontrivial quadratic Dirichlet character $\chi$
satisfies $L(\beta, \chi) > 0$ (in `ComplexOrder`) for every real $\beta > 1 / 2$. -/
theorem GeneralizedRiemannHypothesis.LFunction_pos_of_isQuadratic
    (h : GeneralizedRiemannHypothesis) {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) {β : ℝ} (hβ : 1 / 2 < β) :
    0 < χ.LFunction β :=
  (h.dirichlet χ).LFunction_pos_of_isQuadratic hχ hχ₁ hβ

/-! ### 5. Unconditional boundary-sharpness and real-axis witnesses -/

namespace DirichletCharacter

/-- The imprimitive principal Dirichlet character modulo $2$ has infinitely many zeros on the
imaginary axis $\mathrm{Re}(s) = 0$, namely at $s = (2 \pi k / \log 2)\, i$ for all
$k \in \mathbb{Z}$. This shows that the strict lower bound $0 < \mathrm{Re}(s)$ in the critical
strip is sharp for imprimitive characters. -/
theorem LFunction_trivChar_two_imag_zero (k : ℤ) :
    (1 : DirichletCharacter ℂ 2).LFunction
      (((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) * Complex.I) = 0 := by
  set s : ℂ := ((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) * Complex.I
  have hs₁ : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [s, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      one_re] at hre
    exact zero_ne_one hre
  change LFunctionTrivChar 2 s = 0
  rw [LFunctionTrivChar_eq_mul_riemannZeta hs₁, Nat.prime_two.primeFactors, Finset.prod_singleton,
    Nat.cast_ofNat]
  suffices hpow : (2 : ℂ) ^ (-s) = 1 by rw [hpow, sub_self, zero_mul]
  rw [cpow_def_of_ne_zero two_ne_zero]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogc : (Real.log 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlog
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [← ofReal_ofNat, ofReal_log zero_le_two]
  have hexp : Complex.log 2 * (-s) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hlog2]
    simp only [s]
    push_cast
    field_simp [hlogc]
  rw [hexp]
  exact exp_int_mul_two_pi_mul_I (-k)

/-- The imprimitive principal Dirichlet character modulo $2$ vanishes at $s = 0$, witnessing that
the $L$-function of an imprimitive character can vanish on $\mathrm{Re}(s) = 0$ even away from the
zeros of its archimedean Gamma factor. -/
theorem LFunction_trivChar_two_zero :
    (1 : DirichletCharacter ℂ 2).LFunction 0 = 0 := by
  simpa using LFunction_trivChar_two_imag_zero 0

end DirichletCharacter

/-- The Riemann zeta function has no real zeros in the open interval $(0, 1)$. -/
theorem riemannZeta_ne_zero_of_real_mem_Ioo {σ : ℝ} (h₀ : 0 < σ) (h₁ : σ < 1) :
    riemannZeta σ ≠ 0 :=
  (TauCeti.riemannZeta_lt_zero h₀ h₁).ne
