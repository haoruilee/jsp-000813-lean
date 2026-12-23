module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeKernel
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Global.RayClass.MainTerm

/-!
# Hecke's Integral Formula and Functional Equation for the Dedekind Zeta Function

Building on `PaperLib.NumberTheory.ClassFieldHecke.HeckeKernel`, this module forms the
class-summed theta–Mellin kernel `zetaKernel K`, proves its modular inversion formula
`zetaKernel_inv`, constructs Mathlib's `WeakFEPair` (`zetaFEPair K`), defines the completed
Dedekind zeta function `completedDedekindZeta K`, its entire part `completedDedekindZeta₀ K`,
the meromorphic continuation `dedekindZetaCont K`, and the holomorphic function
`dedekindZetaMulSubOne K` on `Re(s) > 0`, identifies `dedekindZetaCont K` with
`TauCeti.LFunctions.dedekindZetaC K` on `{s | 0 < s.re ∧ s ≠ 1}`, and establishes reality,
nonnegativity on `ℝ`, and the uniform vertical-strip bound on `-3 ≤ s.re ≤ 4`.

## Main definitions

* `NumberField.Hecke.zetaKernel`, `NumberField.Hecke.zetaKernelConst`: the class-summed Mellin
  kernel $F_K(u)$ and its constant term $F_0 = 2^{r_1 + r_2 - 1} h_K R_K / w_K$.
* `NumberField.Hecke.zetaFEPair`: Mathlib's `WeakFEPair` with weight $k = 1/2$ and root number $1$.
* `NumberField.Hecke.completedDedekindZeta`, `NumberField.Hecke.completedDedekindZeta₀`: the
  completed Dedekind zeta function $\Lambda_K(s)$ and its entire part $\Lambda_{K, 0}(s)$.
* `NumberField.Hecke.dedekindZetaCont`, `NumberField.Hecke.dedekindZetaMulSubOne`: the
  meromorphically continued Dedekind zeta function and its holomorphic continuation of
  $(s - 1)\zeta_K(s)$ to $\mathrm{Re}(s) > 0$.

## Main results

* `NumberField.Hecke.completedDedekindZeta_eq_of_one_lt_re`: on $\mathrm{Re}(s) > 1$,
  $\Lambda_K(s) = |d_K|^{s/2} \Gamma_\mathbb{R}(s)^{r_1} \Gamma_\mathbb{C}(s)^{r_2} \zeta_K(s)$.
* `NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont`: agreement with
  `TauCeti.LFunctions.dedekindZetaC K` on $\{s \mid 0 < s.\mathrm{re} \wedge s \neq 1\}$.
* `NumberField.Hecke.completedDedekindZeta₀_real_nonneg`,
  `NumberField.Hecke.norm_completedDedekindZeta₀_le`: nonnegativity on $\mathbb{R}$ and uniform
  strip bound $\|\Lambda_{K, 0}(s)\| \le 2 \Lambda_{K, 0}(4)$ for $-3 \le \mathrm{Re}(s) \le 4$.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
* S. Lang, *Algebraic Number Theory*, Chapter XIII.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding
open scoped ENNReal nonZeroDivisors NumberField Pointwise Real Topology

namespace NumberField.Hecke

variable {K : Type*} [Field K] [NumberField K]

/-! ### Part 1: Class-Summed Kernel, Functional Equation, and `WeakFEPair` -/

variable (K) in
/-- A chosen nonzero integral ideal representing `c⁻¹` in `RayClassGroup (Modulus.one K)`. -/
def repIdeal (c : RayClassGroup (Modulus.one K)) : (Ideal (𝓞 K))⁰ :=
  integralIdealsPrimeToOneEquiv (Classical.choose (idealClass_surjective (Modulus.one K) c⁻¹))

/-- The chosen representative `repIdeal K c` has ray class `c⁻¹` modulo `Modulus.one K`. -/
theorem idealClass_repIdeal (c : RayClassGroup (Modulus.one K)) :
    idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (repIdeal K c)) = c⁻¹ := by
  simp only [repIdeal, Equiv.symm_apply_apply]
  exact Classical.choose_spec (idealClass_surjective (Modulus.one K) c⁻¹)

variable (K) in
/-- **Hecke's class-summed Mellin kernel** `F_K(u)`, obtained by summing the Mellin kernel of
each ideal class over `RayClassGroup (Modulus.one K)`. -/
def zetaKernel (u : ℝ) : ℂ :=
  ∑' c : RayClassGroup (Modulus.one K),
    mellinKernel (unitFundamentalDomain K)
      (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u

variable (K) in
/-- The constant term of `zetaKernel K`: `F₀ = h_K * 2^(r₁ + r₂ - 1) * R_K / w_K`. -/
def zetaKernelConst : ℝ :=
  (classNumber K : ℝ) * kernelConst K

/-- The constant term `zetaKernelConst K` of the class-summed Mellin kernel is strictly positive. -/
theorem zetaKernelConst_pos : 0 < zetaKernelConst K :=
  mul_pos (Nat.cast_pos.mpr (classNumber_pos K)) kernelConst_pos

/-- Relation between `2 * zetaKernelConst K` and `dedekindZeta_residue K`:
`2 * F₀ * π ^ r₂ = √|d_K| * κ_K`. -/
theorem two_mul_zetaKernelConst_mul_pi_pow :
    2 * zetaKernelConst K * Real.pi ^ nrComplexPlaces K =
      Real.sqrt ((discr K).natAbs : ℝ) * dedekindZeta_residue K := by
  have hr_pos : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    have : Nonempty (InfinitePlace K) := inferInstance
    have hcard : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    classical
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at hcard
    omega
  have h2pow : (2 : ℝ) * 2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) =
      2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K := by
    rw [← pow_succ', Nat.sub_add_cancel hr_pos, pow_add]
  have habs : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hD_pos : (0 : ℝ) < Real.sqrt ((discr K).natAbs : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))
  have hw_pos : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  rw [zetaKernelConst, kernelConst_def, dedekindZeta_residue_def, habs, mul_pow]
  have hcancel : Real.sqrt ((discr K).natAbs : ℝ) *
      (2 ^ nrRealPlaces K * (2 ^ nrComplexPlaces K * Real.pi ^ nrComplexPlaces K) *
        Units.regulator K * (classNumber K : ℝ) /
        ((Units.torsionOrder K : ℝ) * Real.sqrt ((discr K).natAbs : ℝ))) =
      2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K * Real.pi ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) / (Units.torsionOrder K : ℝ) := by
    field_simp [hD_pos.ne', hw_pos.ne']
  rw [hcancel]
  have hlhs : 2 * ((classNumber K : ℝ) *
        (2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * Units.regulator K /
          (Units.torsionOrder K : ℝ))) * Real.pi ^ nrComplexPlaces K =
      (2 * 2 ^ (nrRealPlaces K + nrComplexPlaces K - 1)) * Real.pi ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) / (Units.torsionOrder K : ℝ) := by
    ring
  rw [hlhs, h2pow]

private theorem card_rayClassGroup_one :
    Nat.card (RayClassGroup (Modulus.one K)) = classNumber K := by
  rw [classNumber, Nat.card_congr oneEquivClassGroup.toEquiv, Nat.card_eq_fintype_card]

/-- Subtracting `zetaKernelConst K` from `zetaKernel K u` expresses the difference as the sum of
shifted class Mellin kernels over `RayClassGroup (Modulus.one K)`. -/
theorem zetaKernel_sub_const_eq_tsum (u : ℝ) :
    zetaKernel K u - (zetaKernelConst K : ℂ) =
      ∑' c : RayClassGroup (Modulus.one K),
        (mellinKernel (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u - (kernelConst K : ℂ)) := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [zetaKernel, tsum_fintype, tsum_fintype, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, card_rayClassGroup_one,
    zetaKernelConst, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- For `u > 0`, `zetaKernel K u - zetaKernelConst K` is real-valued. -/
theorem zetaKernel_sub_const_im_eq_zero {u : ℝ} (hu : 0 < u) :
    (zetaKernel K u - (zetaKernelConst K : ℂ)).im = 0 := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [zetaKernel_sub_const_eq_tsum, tsum_fintype, Complex.im_sum]
  exact Finset.sum_eq_zero fun c _ ↦
    mellinKernel_sub_kernelConst_im_eq_zero isUnitFundamentalDomain_unitFundamentalDomain _ hu

/-- For `u > 0`, `zetaKernel K u - zetaKernelConst K` has nonnegative real part. -/
theorem zetaKernel_sub_const_re_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ (zetaKernel K u - (zetaKernelConst K : ℂ)).re := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [zetaKernel_sub_const_eq_tsum, tsum_fintype, Complex.re_sum]
  exact Finset.sum_nonneg fun c _ ↦
    mellinKernel_sub_kernelConst_re_nonneg isUnitFundamentalDomain_unitFundamentalDomain _ hu

/-- Hecke's class-summed Mellin kernel `zetaKernel K` is continuous on `(0, ∞)`. -/
theorem continuousOn_zetaKernel : ContinuousOn (zetaKernel K) (Set.Ioi 0) := by
  classical
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have heq : zetaKernel K = fun u ↦ ∑ c : RayClassGroup (Modulus.one K),
      mellinKernel (unitFundamentalDomain K)
        (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u := by
    funext u
    exact tsum_fintype _
  rw [heq]
  have hsum : ∀ s : Finset (RayClassGroup (Modulus.one K)),
      ContinuousOn (fun u ↦ ∑ c ∈ s,
        mellinKernel (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u) (Set.Ioi 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
        have hstep : (fun u ↦ ∑ c ∈ insert a s,
              mellinKernel (unitFundamentalDomain K)
                (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u) =
            fun u ↦ mellinKernel (unitFundamentalDomain K)
              (idealLattice K (FractionalIdeal.mk0 K (repIdeal K a))) u +
              ∑ c ∈ s, mellinKernel (unitFundamentalDomain K)
                (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u := by
          funext u
          exact Finset.sum_insert ha
        rw [hstep]
        exact (continuousOn_mellinKernel isUnitFundamentalDomain_unitFundamentalDomain.measurableSet
          isUnitFundamentalDomain_unitFundamentalDomain.isBounded _).add ih
  exact hsum Finset.univ

/-- Rapid decay of `zetaKernel K u - zetaKernelConst K` at `∞`: it is `O(u ^ r)` as `u → ∞` for
every `r : ℝ`. -/
theorem isBigO_zetaKernel_sub_const (r : ℝ) :
    (fun u ↦ zetaKernel K u - (zetaKernelConst K : ℂ)) =O[atTop] (fun u ↦ u ^ r) := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have heq : (fun u ↦ zetaKernel K u - (zetaKernelConst K : ℂ)) =
      ∑ c : RayClassGroup (Modulus.one K),
        fun u ↦ mellinKernel (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u - (kernelConst K : ℂ) := by
    funext u
    rw [zetaKernel_sub_const_eq_tsum, tsum_fintype, Finset.sum_apply]
  rw [heq]
  exact Asymptotics.IsBigO.sum fun c _ ↦
    isBigO_mellinKernel_sub_kernelConst isUnitFundamentalDomain_unitFundamentalDomain _ r

private theorem dual_one_ne_zero :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  intro h0
  have h1 : (1 : K) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    intro a ha
    rw [FractionalIdeal.mem_one_iff] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [Algebra.traceForm_apply, one_mul]
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace b.2)
  rw [h0] at h1
  simp at h1

private theorem oneEquivClassGroup_idealClass (J : (Ideal (𝓞 K))⁰) :
    oneEquivClassGroup (idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm J)) =
      ClassGroup.mk K (FractionalIdeal.mk0 K J) := by
  rw [idealClass_apply, oneEquivClassGroup_rayClassMk]
  congr 1
  exact Units.ext (by
    rw [NumberFieldArithmetic.coe_integralIdealsAwayHom,
      integralIdealsPrimeToOneEquiv_symm_apply_coe, FractionalIdeal.coe_mk0])

/-- **Functional equation of the class-summed Mellin kernel**:
`F_K(1 / u) = u^(1 / 2) * F_K(u)` for all `u > 0`. -/
theorem zetaKernel_inv {u : ℝ} (hu : 0 < u) :
    zetaKernel K (1 / u) = ((1 : ℂ) * ↑(u ^ (1 / 2 : ℝ))) • zetaKernel K u := by
  classical
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  let d₁ : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (dual_one_ne_zero (K := K))
  let c₀ : RayClassGroup (Modulus.one K) := oneEquivClassGroup.symm (ClassGroup.mk K d₁)
  -- The involution `c ↦ c₀⁻¹ * c⁻¹` on `RayClassGroup (Modulus.one K)` matches trace-dual classes.
  let σ : RayClassGroup (Modulus.one K) ≃ RayClassGroup (Modulus.one K) :=
    { toFun := fun c ↦ c₀⁻¹ * c⁻¹
      invFun := fun c ↦ c₀⁻¹ * c⁻¹
      left_inv := fun c ↦ by simp [mul_comm, mul_assoc]
      right_inv := fun c ↦ by simp [mul_comm, mul_assoc] }
  have hsqrt : ((1 : ℂ) * ↑(u ^ (1 / 2 : ℝ))) = (Real.sqrt u : ℂ) := by
    rw [one_mul, Real.sqrt_eq_rpow]
  rw [smul_eq_mul, hsqrt, one_div, zetaKernel, zetaKernel, tsum_fintype, tsum_fintype,
    Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  set I := FractionalIdeal.mk0 K (repIdeal K c)
  have hdualI_ne : FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)]
    exact mul_ne_zero dual_one_ne_zero (inv_ne_zero I.ne_zero)
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ hdualI_ne
  have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := rfl
  have hJ_unit : J = d₁ * I⁻¹ := Units.ext <| by
    simp only [J, d₁, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)
  have hclass_eq :
      ClassGroup.mk K J = ClassGroup.mk K (FractionalIdeal.mk0 K (repIdeal K (σ c))) := by
    have hIc : ClassGroup.mk K I = oneEquivClassGroup c⁻¹ := by
      rw [← idealClass_repIdeal c, oneEquivClassGroup_idealClass]
    have hIσc : ClassGroup.mk K (FractionalIdeal.mk0 K (repIdeal K (σ c))) =
        oneEquivClassGroup (σ c)⁻¹ := by
      rw [← idealClass_repIdeal (σ c), oneEquivClassGroup_idealClass]
    have hσ : (σ c)⁻¹ = c₀ * c := by simp [σ, mul_comm]
    rw [hJ_unit, map_mul, map_inv, hIc, hIσc, hσ, map_mul, MulEquiv.apply_symm_apply,
      ← map_inv, inv_inv]
  rw [mellinKernel_inv D (idealLattice K I) hu,
    mellinKernel_mixedDual_idealLattice hJ D⁻¹ u,
    mellinKernel_eq_of_isUnitFundamentalDomain (hD.inv.mul traceShift_mem_normOneSurface) hD J hu,
    mellinKernel_eq_of_classGroup_eq hD hclass_eq hu]

variable (K) in
/-- **Hecke's `WeakFEPair` for the Dedekind zeta function of `K`**, with `f = g = zetaKernel K`,
weight `k = 1 / 2`, root number `ε = 1`, and constant term `zetaKernelConst K`. -/
def zetaFEPair : WeakFEPair ℂ where
  f := zetaKernel K
  g := zetaKernel K
  k := 1 / 2
  ε := 1
  f₀ := (zetaKernelConst K : ℂ)
  g₀ := (zetaKernelConst K : ℂ)
  hf_int := continuousOn_zetaKernel.locallyIntegrableOn measurableSet_Ioi
  hg_int := continuousOn_zetaKernel.locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq _ hx := zetaKernel_inv hx
  hf_top := isBigO_zetaKernel_sub_const
  hg_top := isBigO_zetaKernel_sub_const

private theorem zetaFEPair_symm : (zetaFEPair K).symm = zetaFEPair K := by
  dsimp only [zetaFEPair, WeakFEPair.symm]
  congr 1; simp

/-! ### Part 2: Completed and Continued Dedekind Zeta Functions, Agreement with `dedekindZetaC` -/

variable (K) in
/-- The entire part $\Lambda_{K, 0}(s) = P.\Lambda_0(s / 2)$ of the completed Dedekind zeta
function. -/
def completedDedekindZeta₀ (s : ℂ) : ℂ :=
  (zetaFEPair K).Λ₀ (s / 2)

variable (K) in
/-- **The completed Dedekind zeta function** $\Lambda_K(s) = P.\Lambda(s / 2)$, meromorphic on
$\mathbb{C}$ with simple poles only at $s = 0, 1$ and functional equation
$\Lambda_K(1 - s) = \Lambda_K(s)$. -/
def completedDedekindZeta (s : ℂ) : ℂ :=
  (zetaFEPair K).Λ (s / 2)

variable (K) in
/-- **The meromorphically continued Dedekind zeta function**, obtained by dividing
`completedDedekindZeta K s` by `|d_K|^(s/2) * Gammaℝ(s)^r₁ * Gammaℂ(s)^r₂`. -/
def dedekindZetaCont (s : ℂ) : ℂ :=
  (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
    completedDedekindZeta K s

/-- Definitional expansion of `dedekindZetaCont K s`. -/
theorem dedekindZetaCont_def (s : ℂ) :
    dedekindZetaCont K s =
      (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
        (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
        completedDedekindZeta K s := by rfl

variable (K) in
/-- The function $(s - 1)\zeta_K^{\mathrm{cont}}(s)$ extended holomorphically across $s = 1$ on
the right half-plane $\mathrm{Re}(s) > 0$. -/
def dedekindZetaMulSubOne (s : ℂ) : ℂ :=
  (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
    ((s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s)

/-- Definitional expansion of `dedekindZetaMulSubOne K s`. -/
theorem dedekindZetaMulSubOne_def (s : ℂ) :
    dedekindZetaMulSubOne K s =
      (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
        (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
        ((s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s) := by rfl

/-- The entire part `completedDedekindZeta₀ K` is complex differentiable on all of `ℂ`. -/
theorem differentiable_completedDedekindZeta₀ :
    Differentiable ℂ (completedDedekindZeta₀ K) :=
  (zetaFEPair K).differentiable_Λ₀.comp (differentiable_id.div_const 2)

/-- Pole decomposition of `completedDedekindZeta K s` into its entire part
`completedDedekindZeta₀ K s` plus simple polar terms at `s = 0` and `s = 1`. -/
theorem completedDedekindZeta_eq_add_poles (s : ℂ) :
    completedDedekindZeta K s =
      completedDedekindZeta₀ K s -
        (2 * zetaKernelConst K : ℂ) / s +
        (2 * zetaKernelConst K : ℂ) / (s - 1) := by
  simp only [completedDedekindZeta, completedDedekindZeta₀, WeakFEPair.Λ, zetaFEPair,
    smul_eq_mul]
  have h1 : (1 : ℂ) / (s / 2) = 2 / s := by ring
  have h2 : (1 : ℂ) / (((1 / 2 : ℝ) : ℂ) - s / 2) = -(2 / (s - 1)) := by
    push_cast
    by_cases hs : s - 1 = 0
    · have hs1 : s = 1 := sub_eq_zero.mp hs
      subst hs1
      norm_num
    · have h1s : (1 / 2 : ℂ) - s / 2 = -(s - 1) / 2 := by ring
      rw [h1s]
      field_simp [hs]
  rw [h1, h2]
  ring

/-- Functional equation `completedDedekindZeta₀ K (1 - s) = completedDedekindZeta₀ K s`. -/
theorem completedDedekindZeta₀_one_sub (s : ℂ) :
    completedDedekindZeta₀ K (1 - s) = completedDedekindZeta₀ K s := by
  have h := (zetaFEPair K).functional_equation₀ (s / 2)
  have harg : (((zetaFEPair K).k : ℝ) : ℂ) - s / 2 = (1 - s) / 2 := by
    simp only [zetaFEPair]
    push_cast
    ring
  rw [harg, zetaFEPair_symm] at h
  simpa only [completedDedekindZeta₀, zetaFEPair, one_smul] using h

/-- Functional equation `completedDedekindZeta K (1 - s) = completedDedekindZeta K s`. -/
theorem completedDedekindZeta_one_sub (s : ℂ) :
    completedDedekindZeta K (1 - s) = completedDedekindZeta K s := by
  have h := (zetaFEPair K).functional_equation (s / 2)
  have harg : (((zetaFEPair K).k : ℝ) : ℂ) - s / 2 = (1 - s) / 2 := by
    simp only [zetaFEPair]
    push_cast
    ring
  rw [harg, zetaFEPair_symm] at h
  simpa only [completedDedekindZeta, zetaFEPair, one_smul] using h

/-- **Hecke's identity on `Re s > 1`**:
`completedDedekindZeta K s = |d_K|^(s/2) Γ_ℝ(s)^r₁ Γ_ℂ(s)^r₂ ζ_K(s)`. -/
theorem completedDedekindZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedDedekindZeta K s =
      (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        dedekindZeta K s := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have hs2 : (zetaFEPair K).k < (s / 2).re := by
    simp only [zetaFEPair, Complex.div_ofNat_re]
    linarith
  have hm := ((zetaFEPair K).hasMellin hs2).2
  rw [completedDedekindZeta, ← hm]
  have hfun : (fun u ↦ (zetaFEPair K).f u - (zetaFEPair K).f₀) =
      fun u ↦ ∑ c : RayClassGroup (Modulus.one K),
        (mellinKernel (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u - (kernelConst K : ℂ)) := by
    funext u
    simp only [zetaFEPair, zetaKernel_sub_const_eq_tsum, tsum_fintype]
  rw [hfun]
  have hconv : ∀ c : RayClassGroup (Modulus.one K),
      MellinConvergent (fun u ↦ mellinKernel (unitFundamentalDomain K)
        (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u - (kernelConst K : ℂ))
        (s / 2) := fun c ↦ by
    have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
    set I := FractionalIdeal.mk0 K (repIdeal K c)
    have hint : LocallyIntegrableOn (fun u ↦ mellinKernel (unitFundamentalDomain K)
        (idealLattice K I) u - (kernelConst K : ℂ)) (Set.Ioi 0) :=
      ((continuousOn_mellinKernel hD.measurableSet hD.isBounded _).sub continuousOn_const
        ).locallyIntegrableOn measurableSet_Ioi
    -- Decay near `0` follows from the inversion formula and rapid decay at `∞`.
    have hzero : (fun u ↦ mellinKernel (unitFundamentalDomain K)
        (idealLattice K I) u - (kernelConst K : ℂ)) =O[𝓝[>] 0] (· ^ (-(1 / 2 : ℝ))) := by
      have hdualI_ne : FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
        rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)]
        exact mul_ne_zero dual_one_ne_zero (inv_ne_zero I.ne_zero)
      let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ hdualI_ne
      have htopJ : (fun t ↦ mellinKernel (unitFundamentalDomain K) (idealLattice K J) t) =O[atTop]
          (fun _ : ℝ ↦ (1 : ℝ)) := by
        have h1 : (fun t ↦ mellinKernel (unitFundamentalDomain K) (idealLattice K J) t -
            (kernelConst K : ℂ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
          (isBigO_mellinKernel_sub_kernelConst hD J 0).congr' EventuallyEq.rfl
            (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _; exact Real.rpow_zero t)
        have h2 : (fun _ : ℝ ↦ (kernelConst K : ℂ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
          Asymptotics.isBigO_const_const _ one_ne_zero _
        simpa only [sub_add_cancel] using h1.add h2
      have hcomp := htopJ.comp_tendsto tendsto_inv_nhdsGT_zero
      rw [Asymptotics.isBigO_iff] at hcomp ⊢
      obtain ⟨C, hC⟩ := hcomp
      refine ⟨C + |kernelConst K|, ?_⟩
      rw [eventually_nhdsWithin_iff] at hC ⊢
      filter_upwards [hC, eventually_le_nhds zero_lt_one] with u hu hu1 (hu0 : 0 < u)
      have hinv := mellinKernel_inv (unitFundamentalDomain K) (idealLattice K I) (inv_pos.mpr hu0)
      rw [inv_inv,
        mellinKernel_mixedDual_idealLattice (rfl : (J : FractionalIdeal (𝓞 K)⁰ K) = _) _ _,
        mellinKernel_eq_of_isUnitFundamentalDomain (hD.inv.mul traceShift_mem_normOneSurface) hD J
          (inv_pos.mpr hu0)] at hinv
      have hleC : ‖mellinKernel (unitFundamentalDomain K) (idealLattice K J) u⁻¹‖ ≤ C := by
        simpa using hu hu0
      have hrpow : Real.sqrt u⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le]
      have h1le : 1 ≤ u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu0.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hu0 _)).mpr
          (Real.rpow_le_one hu0.le hu1 (by norm_num))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      calc ‖mellinKernel (unitFundamentalDomain K) (idealLattice K I) u - (kernelConst K : ℂ)‖
          ≤ ‖mellinKernel (unitFundamentalDomain K) (idealLattice K I) u‖ + ‖(kernelConst K : ℂ)‖ :=
            norm_sub_le _ _
        _ = u ^ (-(1 / 2 : ℝ)) * ‖mellinKernel (unitFundamentalDomain K) (idealLattice K J) u⁻¹‖ +
              |kernelConst K| := by
            rw [hinv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hrpow,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ u ^ (-(1 / 2 : ℝ)) * C + |kernelConst K| * u ^ (-(1 / 2 : ℝ)) := by
            gcongr
            exact le_mul_of_one_le_right (abs_nonneg _) h1le
        _ = (C + |kernelConst K|) * u ^ (-(1 / 2 : ℝ)) := by ring
    have htop : (fun u ↦ mellinKernel (unitFundamentalDomain K)
        (idealLattice K I) u - (kernelConst K : ℂ)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((s / 2).re + 1))) :=
      isBigO_mellinKernel_sub_kernelConst hD I (-((s / 2).re + 1))
    refine mellinConvergent_of_isBigO_rpow (a := (s / 2).re + 1) (b := (1 / 2 : ℝ))
      hint htop (by linarith) hzero ?_
    rw [Complex.div_ofNat_re]
    linarith
  have hsum_mellin : mellin (fun u ↦ ∑ c : RayClassGroup (Modulus.one K),
        (mellinKernel (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u -
            (kernelConst K : ℂ))) (s / 2) =
      ∑ c : RayClassGroup (Modulus.one K),
        mellin (fun u ↦ mellinKernel (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (repIdeal K c))) u -
            (kernelConst K : ℂ)) (s / 2) := by
    simp only [mellin, Finset.smul_sum]
    exact integral_finsetSum Finset.univ fun c _ ↦ hconv c
  rw [hsum_mellin]
  simp_rw [fun c ↦ mellin_mellinKernel_sub_kernelConst (repIdeal K c) (idealClass_repIdeal c) hs]
  rw [← Finset.mul_sum, sum_LSeries_rayClassCoeff_one hs]

/-- On `Re(s) > 1`, `dedekindZetaCont K s` agrees with `NumberField.dedekindZeta K s`. -/
theorem dedekindZetaCont_eq_dedekindZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaCont K s = dedekindZeta K s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hGℝ : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hGℂ : Gammaℂ s ≠ 0 := by
    rw [Gammaℂ_def]
    have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  rw [dedekindZetaCont, completedDedekindZeta_eq_of_one_lt_re hs]
  have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) *
      (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hD0]
    have : -s / 2 + s / 2 = 0 := by ring
    rw [this, Complex.cpow_zero]
  have hRpow : (Gammaℝ s)⁻¹ ^ nrRealPlaces K * Gammaℝ s ^ nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hCpow : (Gammaℂ s)⁻¹ ^ nrComplexPlaces K * Gammaℂ s ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  calc (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
          (Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
          ((((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
            Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s)
      = ((((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2)) *
        ((Gammaℝ s)⁻¹ ^ nrRealPlaces K * Gammaℝ s ^ nrRealPlaces K) *
        ((Gammaℂ s)⁻¹ ^ nrComplexPlaces K * Gammaℂ s ^ nrComplexPlaces K) *
        dedekindZeta K s := by ring
    _ = dedekindZeta K s := by rw [hDpow, hRpow, hCpow, one_mul, one_mul, one_mul]

/-- `(Gammaℝ s)⁻¹` is analytic on `{s | 0 < s.re}`. -/
private theorem differentiableOn_inv_Gammaℝ_re_pos :
    DifferentiableOn ℂ (fun s : ℂ ↦ (Gammaℝ s)⁻¹) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_pos : 0 < s.re := hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hs' : 0 < (s / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hG : DifferentiableAt ℂ Gammaℝ s := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfun : Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
      funext z; exact Gammaℝ_def z
    rw [hfun]
    refine DifferentiableAt.mul ?_ ?_
    · exact ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi))
    · exact (Complex.differentiableAt_Gamma _ (fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)).comp s (differentiableAt_id.div_const 2)
  exact hG.inv (Complex.Gammaℝ_ne_zero_of_re_pos hs_pos)

/-- `(Gammaℂ s)⁻¹` is analytic on `{s | 0 < s.re}`. -/
private theorem differentiableOn_inv_Gammaℂ_re_pos :
    DifferentiableOn ℂ (fun s : ℂ ↦ (Gammaℂ s)⁻¹) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_pos : 0 < s.re := hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG : DifferentiableAt ℂ Gammaℂ s := by
    have hfun : Gammaℂ = fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
      funext z; exact Gammaℂ_def z
    rw [hfun]
    refine (DifferentiableAt.const_mul ?_ 2).mul ?_
    · exact differentiableAt_id.neg.const_cpow (Or.inl h2pi)
    · exact Complex.differentiableAt_Gamma _ (fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)
  have hne : Gammaℂ s ≠ 0 := by
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)))
      (Complex.Gamma_ne_zero_of_re_pos hs_pos)
  exact hG.inv hne

/-- `dedekindZetaMulSubOne K` is holomorphic on `{s | 0 < s.re}`. -/
theorem differentiableOn_dedekindZetaMulSubOne :
    DifferentiableOn ℂ (dedekindZetaMulSubOne K) {s : ℂ | 0 < s.re} := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  intro s hs
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableAt ℂ (fun z : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hD0)
  have hR : DifferentiableAt ℂ (fun z : ℂ ↦ (Gammaℝ z)⁻¹ ^ nrRealPlaces K) s :=
    ((differentiableOn_inv_Gammaℝ_re_pos s hs).differentiableAt (hopen.mem_nhds hs)).pow _
  have hC : DifferentiableAt ℂ (fun z : ℂ ↦ (Gammaℂ z)⁻¹ ^ nrComplexPlaces K) s :=
    ((differentiableOn_inv_Gammaℂ_re_pos s hs).differentiableAt (hopen.mem_nhds hs)).pow _
  have hL : DifferentiableAt ℂ (fun z : ℂ ↦
      (z - 1) * completedDedekindZeta₀ K z + (2 * zetaKernelConst K : ℂ) / z) s :=
    ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiable_completedDedekindZeta₀ s)).add
      ((differentiableAt_const _).div differentiableAt_id hs0)
  exact ((hD.mul hR).mul hC).mul hL

/-- For `s ≠ 1` and `s ≠ 0`, `dedekindZetaMulSubOne K s = (s - 1) * dedekindZetaCont K s`. -/
theorem dedekindZetaMulSubOne_eq_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dedekindZetaMulSubOne K s = (s - 1) * dedekindZetaCont K s := by
  rw [dedekindZetaMulSubOne, dedekindZetaCont, completedDedekindZeta_eq_add_poles]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have halg : (s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s =
      (s - 1) * (completedDedekindZeta₀ K s - (2 * zetaKernelConst K : ℂ) / s +
        (2 * zetaKernelConst K : ℂ) / (s - 1)) := by
    field_simp [hs0, hs1']
    ring
  rw [halg]
  ring

/-- At `s = 1`, `dedekindZetaMulSubOne K 1 = dedekindZeta_residue K`. -/
@[simp]
theorem dedekindZetaMulSubOne_one :
    dedekindZetaMulSubOne K 1 = (dedekindZeta_residue K : ℂ) := by
  rw [dedekindZetaMulSubOne, sub_self, zero_mul, zero_add, div_one]
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hGℝ1 : Gammaℝ 1 = 1 := Complex.Gammaℝ_one
  have hGℂ1 : Gammaℂ 1 = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℂ_def, Complex.Gamma_one, mul_one, Complex.cpow_neg_one, mul_inv]
    field_simp
  have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) =
      ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_cpow hD_pos.le,
      ← Complex.cpow_neg]
    congr 1
    push_cast
    ring
  rw [hGℝ1, inv_one, one_pow, mul_one, hGℂ1, inv_inv, hDpow]
  have hcast : (((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
      (Real.pi : ℂ) ^ nrComplexPlaces K * (2 * (zetaKernelConst K : ℂ)) =
      (((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ *
        (2 * zetaKernelConst K * Real.pi ^ nrComplexPlaces K) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, two_mul_zetaKernelConst_mul_pi_pow,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hD_pos).ne']

/-- The function `dedekindZetaMulSubOne K` is complex-analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_dedekindZetaMulSubOne :
    AnalyticOnNhd ℂ (dedekindZetaMulSubOne K) {s : ℂ | 0 < s.re} :=
  differentiableOn_dedekindZetaMulSubOne.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- The continued Dedekind zeta function `dedekindZetaCont K` is complex-analytic on
`{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
theorem analyticOnNhd_dedekindZetaCont_re_pos_ne_one :
    AnalyticOnNhd ℂ (dedekindZetaCont K) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hdiff : DifferentiableAt ℂ (fun z ↦ dedekindZetaMulSubOne K z / (z - 1)) s :=
    ((differentiableOn_dedekindZetaMulSubOne s hs.1).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1)).div
      (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hs.2)
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hs] with z hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [dedekindZetaMulSubOne_eq_mul hz0 hz.2, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz.2)]

/-- `dedekindZetaCont K` is meromorphic on all of `ℂ`. -/
theorem meromorphic_dedekindZetaCont : Meromorphic (dedekindZetaCont K) := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hD_diff : Differentiable ℂ (fun s : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)) :=
    fun s ↦ (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hD0)
  have hD : Meromorphic (fun s : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)) :=
    fun s ↦ (hD_diff.analyticAt s).meromorphicAt
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have hR_inv : Meromorphic (fun s : ℂ ↦ (Gammaℝ s)⁻¹) := fun s ↦ by
    have hfun : (fun z : ℂ ↦ (Gammaℝ z)⁻¹) =
        fun z : ℂ ↦ (Real.pi : ℂ) ^ (z / 2) * (Complex.Gamma (z / 2))⁻¹ := by
      funext z
      rw [Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]
    rw [hfun]
    have h1 : Differentiable ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (z / 2)) := fun z ↦
      (differentiableAt_id.div_const 2).const_cpow (Or.inl hpi)
    have h2 : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma (z / 2))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)
    exact ((h1.mul h2).analyticAt s).meromorphicAt
  have hC_inv : Meromorphic (fun s : ℂ ↦ (Gammaℂ s)⁻¹) := fun s ↦ by
    have hfun : (fun z : ℂ ↦ (Gammaℂ z)⁻¹) =
        fun z : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ z * (Complex.Gamma z)⁻¹ := by
      funext z
      rw [Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]
    rw [hfun]
    have h1 : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ z) := fun z ↦
      DifferentiableAt.const_mul (differentiableAt_id.const_cpow (Or.inl h2pi)) _
    have h2 : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) :=
      Complex.differentiable_one_div_Gamma
    exact ((h1.mul h2).analyticAt s).meromorphicAt
  have hΛ : Meromorphic (completedDedekindZeta K) := by
    have hfun : completedDedekindZeta K = fun s ↦
        completedDedekindZeta₀ K s - (2 * zetaKernelConst K : ℂ) / s +
          (2 * zetaKernelConst K : ℂ) / (s - 1) := funext completedDedekindZeta_eq_add_poles
    rw [hfun]
    intro s
    refine ((differentiable_completedDedekindZeta₀.analyticAt s).meromorphicAt.sub ?_).add ?_
    · exact (analyticAt_const.meromorphicAt).div (analyticAt_id.meromorphicAt)
    · exact (analyticAt_const.meromorphicAt).div
        ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  intro s
  exact (((hD s).mul ((hR_inv s).pow _)).mul ((hC_inv s).pow _)).mul (hΛ s)

/-- **Agreement with `TauCeti.LFunctions.dedekindZetaC K`**: on `{s | 0 < s.re ∧ s ≠ 1}`,
`dedekindZetaC K s = dedekindZetaCont K s`. -/
theorem dedekindZetaC_eq_dedekindZetaCont {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC K s = dedekindZetaCont K s := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_apply meromorphic_dedekindZetaCont
    (analyticOnNhd_dedekindZetaCont_re_pos_ne_one.mono fun z hz ↦
      ⟨zero_lt_one.trans hz, fun h ↦ by simp [h] at hz⟩)
    (fun z hz ↦ dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz)
    (analyticOnNhd_dedekindZetaCont_re_pos_ne_one s ⟨hs, hs1⟩)

/-! ### Part 3: Reality, Positivity, and Strip Bound for `completedDedekindZeta₀` -/

/-- `f_modif` of `zetaFEPair K` is real and nonnegative on `(0, ∞)`. -/
private theorem zetaFEPair_f_modif_real_nonneg {x : ℝ} (hx : 0 < x) :
    ((zetaFEPair K).f_modif x).im = 0 ∧ 0 ≤ ((zetaFEPair K).f_modif x).re := by
  simp only [WeakFEPair.f_modif, Pi.add_apply, zetaFEPair]
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx1.le), zero_add,
      Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx, hx1⟩)]
    have hinv_pos : 0 < 1 / x := one_div_pos.mpr hx
    have hfe := zetaKernel_inv (K := K) hinv_pos
    rw [one_div_one_div, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at hfe
    rw [hfe, smul_eq_mul, smul_eq_mul, ← mul_sub, one_mul]
    have him := zetaKernel_sub_const_im_eq_zero (K := K) hinv_pos
    have hre := zetaKernel_sub_const_re_nonneg (K := K) hinv_pos
    rw [one_div] at him hre
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him]
    simp only [zero_mul, add_zero, mul_zero, sub_zero, true_and]
    exact mul_nonneg (Real.rpow_nonneg hx.le _) hre
  · simp
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx1),
      Set.indicator_of_notMem (Set.notMem_Ioo_of_ge hx1.le), add_zero]
    exact ⟨zetaKernel_sub_const_im_eq_zero hx, zetaKernel_sub_const_re_nonneg hx⟩

private theorem integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

/-- For every real `σ`, `completedDedekindZeta₀ K σ` is real and nonnegative. -/
theorem completedDedekindZeta₀_real_nonneg (σ : ℝ) :
    (completedDedekindZeta₀ K (σ : ℂ)).im = 0 ∧ 0 ≤ (completedDedekindZeta₀ K (σ : ℂ)).re := by
  rw [completedDedekindZeta₀, WeakFEPair.Λ₀, mellin]
  have hreal : ∀ x ∈ Set.Ioi (0 : ℝ),
      ((x : ℂ) ^ ((σ : ℂ) / 2 - 1) • (zetaFEPair K).f_modif x) =
        ((x ^ (σ / 2 - 1) * ((zetaFEPair K).f_modif x).re : ℝ) : ℂ) := fun x hx ↦ by
    have ⟨him, _⟩ := zetaFEPair_f_modif_real_nonneg (K := K) hx
    have hmod : (zetaFEPair K).f_modif x = (((zetaFEPair K).f_modif x).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hpow : (x : ℂ) ^ ((σ : ℂ) / 2 - 1) = ((x ^ (σ / 2 - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (le_of_lt hx)]
      push_cast; rfl
    rw [smul_eq_mul, hpow]
    nth_rw 1 [hmod]
    rw [← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hreal, integral_complex_ofReal]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.rpow_nonneg hx.le _) (zetaFEPair_f_modif_real_nonneg hx).2

/-- **Uniform strip bound for `completedDedekindZeta₀`**: for every `s : ℂ` with
`-3 ≤ s.re ≤ 4`, `‖completedDedekindZeta₀ K s‖ ≤ 2 * (completedDedekindZeta₀ K 4).re`. -/
theorem norm_completedDedekindZeta₀_le {s : ℂ} (hlo : -3 ≤ s.re) (hhi : s.re ≤ 4) :
    ‖completedDedekindZeta₀ K s‖ ≤ 2 * (completedDedekindZeta₀ K 4).re := by
  have hint_s : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s / 2 - 1) • (zetaFEPair K).f_modif x)
      (Set.Ioi 0) :=
    (zetaFEPair K).isStrongFEPair_toStrongFEPair.hasMellin (s / 2) |>.1
  have hint_4 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((4 : ℂ) / 2 - 1) • (zetaFEPair K).f_modif x)
      (Set.Ioi 0) :=
    (zetaFEPair K).isStrongFEPair_toStrongFEPair.hasMellin ((4 : ℂ) / 2) |>.1
  have hint_neg3 : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((-3 : ℂ) / 2 - 1) • (zetaFEPair K).f_modif x) (Set.Ioi 0) :=
    (zetaFEPair K).isStrongFEPair_toStrongFEPair.hasMellin ((-3 : ℂ) / 2) |>.1
  have hreal_int (σ : ℝ) :
      (completedDedekindZeta₀ K (σ : ℂ)).re =
        ∫ x in Set.Ioi (0 : ℝ), x ^ (σ / 2 - 1) * ((zetaFEPair K).f_modif x).re := by
    rw [completedDedekindZeta₀, WeakFEPair.Λ₀, mellin]
    have hre : ∀ x ∈ Set.Ioi (0 : ℝ),
        ((x : ℂ) ^ ((σ : ℂ) / 2 - 1) • (zetaFEPair K).f_modif x) =
          ((x ^ (σ / 2 - 1) * ((zetaFEPair K).f_modif x).re : ℝ) : ℂ) := fun x hx ↦ by
      have ⟨him, _⟩ := zetaFEPair_f_modif_real_nonneg (K := K) hx
      have hmod : (zetaFEPair K).f_modif x = (((zetaFEPair K).f_modif x).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      have hpow : (x : ℂ) ^ ((σ : ℂ) / 2 - 1) = ((x ^ (σ / 2 - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (le_of_lt hx)]
        push_cast; rfl
      rw [smul_eq_mul, hpow]
      nth_rw 1 [hmod]
      rw [← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hre, integral_complex_ofReal, Complex.ofReal_re]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s / 2 - 1) • (zetaFEPair K).f_modif x‖ ≤
        x ^ ((-3 : ℝ) / 2 - 1) * ((zetaFEPair K).f_modif x).re +
        x ^ ((4 : ℝ) / 2 - 1) * ((zetaFEPair K).f_modif x).re := fun x hx ↦ by
    have ⟨him, hre⟩ := zetaFEPair_f_modif_real_nonneg (K := K) hx
    have hnorm_mod : ‖(zetaFEPair K).f_modif x‖ = ((zetaFEPair K).f_modif x).re := by
      have hmod : (zetaFEPair K).f_modif x = (((zetaFEPair K).f_modif x).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      nth_rw 1 [hmod]
      rw [Complex.norm_real, Real.norm_of_nonneg hre]
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hnorm_mod]
    have hre_exp : (s / 2 - 1).re = s.re / 2 - 1 := by simp
    rw [hre_exp]
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : x ^ (s.re / 2 - 1) ≤ x ^ ((-3 : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
      have h2 : 0 ≤ x ^ ((4 : ℝ) / 2 - 1) * ((zetaFEPair K).f_modif x).re :=
        mul_nonneg (Real.rpow_nonneg hx.le _) hre
      nlinarith
    · have h1 : x ^ (s.re / 2 - 1) ≤ x ^ ((4 : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have h2 : 0 ≤ x ^ ((-3 : ℝ) / 2 - 1) * ((zetaFEPair K).f_modif x).re :=
        mul_nonneg (Real.rpow_nonneg hx.le _) hre
      nlinarith
  have hint_real (σ : ℝ)
      (hI : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((σ : ℂ) / 2 - 1) • (zetaFEPair K).f_modif x)
        (Set.Ioi 0)) :
      IntegrableOn (fun x : ℝ ↦ x ^ (σ / 2 - 1) * ((zetaFEPair K).f_modif x).re) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hI)
      (fun x hx ↦ ?_) measurableSet_Ioi
    have ⟨him, _⟩ := zetaFEPair_f_modif_real_nonneg (K := K) hx
    have hmod : (zetaFEPair K).f_modif x = (((zetaFEPair K).f_modif x).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hpow : (x : ℂ) ^ ((σ : ℂ) / 2 - 1) = ((x ^ (σ / 2 - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (le_of_lt hx)]
      push_cast; rfl
    change ((x : ℂ) ^ ((σ : ℂ) / 2 - 1) • (zetaFEPair K).f_modif x).re = _
    rw [smul_eq_mul, hpow]
    nth_rw 1 [hmod]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hsymm : completedDedekindZeta₀ K (-3 : ℂ) = completedDedekindZeta₀ K 4 := by
    have := completedDedekindZeta₀_one_sub (K := K) 4
    norm_num at this
    exact this
  calc ‖completedDedekindZeta₀ K s‖
      = ‖∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s / 2 - 1) • (zetaFEPair K).f_modif x‖ := rfl
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s / 2 - 1) • (zetaFEPair K).f_modif x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (0 : ℝ),
          (x ^ ((-3 : ℝ) / 2 - 1) * ((zetaFEPair K).f_modif x).re +
           x ^ ((4 : ℝ) / 2 - 1) * ((zetaFEPair K).f_modif x).re) :=
        setIntegral_mono_on hint_s.norm
          ((hint_real (-3) (by simpa using hint_neg3)).add (hint_real 4 (by simpa using hint_4)))
          measurableSet_Ioi hpt
    _ = (completedDedekindZeta₀ K (-3 : ℂ)).re + (completedDedekindZeta₀ K 4).re := by
        rw [integral_add (hint_real (-3) (by simpa using hint_neg3))
          (hint_real 4 (by simpa using hint_4)), ← hreal_int (-3), ← hreal_int 4]
        norm_num
    _ = 2 * (completedDedekindZeta₀ K 4).re := by rw [hsymm]; ring

/-- For real `x`, `dedekindZetaCont K x` is real-valued. -/
theorem dedekindZetaCont_real_im_eq_zero (x : ℝ) :
    (dedekindZetaCont K (x : ℂ)).im = 0 := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have h1 : (((discr K).natAbs : ℝ) : ℂ) ^ (-(x : ℂ) / 2) =
      ((((discr K).natAbs : ℝ) ^ (-x / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hD_pos.le]; push_cast; rfl
  have h2 : Gammaℝ (x : ℂ) = ((Real.pi ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
      ← Complex.Gamma_ofReal]
    congr 2 <;> push_cast <;> ring
  have h3 : Gammaℂ (x : ℂ) = ((2 * (2 * Real.pi) ^ (-x) * Real.Gamma x : ℝ) : ℂ) := by
    rw [Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
    push_cast; rfl
  have h4 : (completedDedekindZeta K (x : ℂ)).im = 0 := by
    rw [completedDedekindZeta_eq_add_poles]
    have him0 := (completedDedekindZeta₀_real_nonneg (K := K) x).1
    have hdiv1 : (2 * (zetaKernelConst K : ℂ) / (x : ℂ)) =
        (((2 * zetaKernelConst K / x : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hdiv2 : (2 * (zetaKernelConst K : ℂ) / ((x : ℂ) - 1)) =
        (((2 * zetaKernelConst K / (x - 1) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.add_im, Complex.sub_im, him0, hdiv1, hdiv2, Complex.ofReal_im, Complex.ofReal_im]
    ring
  have hΛ : completedDedekindZeta K (x : ℂ) = ((completedDedekindZeta K (x : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [h4])
  rw [dedekindZetaCont, h1, h2, h3, hΛ]
  norm_cast

/-- For positive real `x`, `dedekindZetaMulSubOne K x` is real-valued. -/
theorem dedekindZetaMulSubOne_real_im_eq_zero {x : ℝ} (hx : 0 < x) :
    (dedekindZetaMulSubOne K (x : ℂ)).im = 0 := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp [dedekindZetaMulSubOne_one]
  · rw [dedekindZetaMulSubOne_eq_mul (Complex.ofReal_ne_zero.mpr hx.ne')
      (by exact_mod_cast hx1), Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
      Complex.one_im, sub_self, zero_mul, dedekindZetaCont_real_im_eq_zero, mul_zero, add_zero]

end NumberField.Hecke
