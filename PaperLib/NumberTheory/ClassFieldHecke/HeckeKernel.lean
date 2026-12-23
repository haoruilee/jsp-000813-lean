module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Volume

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Ideal-Lattice Mellin Kernels and Partial Zeta Mellin Transforms

This module establishes the foundational invariance and Mellin-transform properties of Hecke's
ideal-lattice theta kernel `TauCeti.LFunctions.mellinKernel` for an arbitrary number field `K`:

1. **Domain independence** (`mellinKernel_eq_of_isUnitFundamentalDomain`): for any invertible
   fractional ideal `I`, the Mellin kernel does not depend on the choice of unit fundamental
   domain `D`.
2. **Class-group invariance** (`mellinKernel_eq_of_classGroup_eq`): fractional ideals in the same
   ideal class have identical Mellin kernels.
3. **Constant term, reality, positivity, and rapid decay** (`kernelConst`,
   `mellinKernel_sub_kernelConst`, `mellinKernel_sub_kernelConst_im_eq_zero`,
   `mellinKernel_sub_kernelConst_re_nonneg`, `isBigO_mellinKernel_sub_kernelConst`).
4. **Partial-zeta Mellin transform** (`mellin_mellinKernel_sub_kernelConst`): for `Re(s) > 1`
   and a nonzero integral ideal `J` in class `c⁻¹`, the Mellin transform at `s / 2` of
   `mellinKernel (unitFundamentalDomain K) (idealLattice K J) u - kernelConst K` equals
   `|d_K|^(s/2) Γ_ℝ(s)^r₁ Γ_ℂ(s)^r₂ ζ(c, s)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
* S. Lang, *Algebraic Number Theory*, Chapter XIII.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units Set TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding
open scoped ENNReal nonZeroDivisors NumberField Pointwise Real Topology

namespace NumberField.Hecke

variable {K : Type*} [Field K] [NumberField K]

/-! ### Part 1: Unit-Quotient Partition and Domain Independence of the Mellin Kernel -/

/-- The point `(w (u : K) ^ 2)_w` on the norm-one hypersurface corresponding to a unit `u`. -/
private def unitSurfacePoint (u : (𝓞 K)ˣ) : normOneSurface K :=
  ⟨fun w ↦ w (u : K) ^ 2, by
    refine mem_normOneSurface.mpr ⟨fun w ↦ pow_pos (pos_iff.mpr (by simp)) 2, ?_⟩
    have hfun : (fun w : InfinitePlace K ↦ w (u : K) ^ 2) = unitScale u (1 : realSpace K) := by
      ext w
      simp [unitScale_apply]
    rw [hfun, archNorm_unitScale]
    simp [archNorm_apply]⟩

private theorem unitSurfacePoint_mul (u : (𝓞 K)ˣ) (x : normOneSurface K) :
    (surfaceMul (unitSurfacePoint u) x : realSpace K) = unitScale u (x : realSpace K) := by
  rw [surfaceMul_apply]
  ext w
  simp [unitSurfacePoint, unitScale_apply]

private theorem surfaceScale_unitScale (u : (𝓞 K)ˣ) (x : realSpace K) (t : ℝ) :
    surfaceScale (unitScale u x) t = unitScale u (surfaceScale x t) := by
  ext w
  simp only [surfaceScale_apply, unitScale_apply]
  ring

/-- A number field `K` is countable, being finite-dimensional over `ℚ`. -/
private theorem countable_numberField : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.mpr inferInstance

/-- The quotient of the unit group by torsion is countable, since `𝓞 K` is a finite `ℤ`-module. -/
private theorem countable_unitQuot : Countable ((𝓞 K)ˣ ⧸ Units.torsion K) := by
  have hOK : Countable (𝓞 K) :=
    (RingOfIntegers.basis K).equivFun.toEquiv.countable_iff.mpr inferInstance
  have hU : Countable (𝓞 K)ˣ :=
    Function.Injective.countable (f := Units.val) fun _ _ h ↦ Units.ext h
  exact Quotient.countable

/-- A fixed section of `(𝓞 K)ˣ → (𝓞 K)ˣ ⧸ Units.torsion K`. -/
private def unitSec (q : (𝓞 K)ˣ ⧸ Units.torsion K) : (𝓞 K)ˣ :=
  Quotient.out q

omit [NumberField K] in
private theorem unitSec_inv_mul_mem_torsion_iff {q₁ q₂ : (𝓞 K)ˣ ⧸ Units.torsion K} :
    (unitSec q₂)⁻¹ * unitSec q₁ ∈ Units.torsion K ↔ q₁ = q₂ := by
  rw [← QuotientGroup.eq]
  have h1 : (unitSec q₁ : (𝓞 K)ˣ ⧸ Units.torsion K) = q₁ := Quotient.out_eq q₁
  have h2 : (unitSec q₂ : (𝓞 K)ˣ ⧸ Units.torsion K) = q₂ := Quotient.out_eq q₂
  rw [h1, h2, eq_comm]

private theorem surfaceMul_unitSec_image_pairwiseDisjoint {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    Pairwise fun q₁ q₂ : (𝓞 K)ˣ ⧸ Units.torsion K ↦
      Disjoint
        ((surfaceMul (unitSurfacePoint (unitSec q₁))) '' (Subtype.val ⁻¹' D))
        ((surfaceMul (unitSurfacePoint (unitSec q₂))) '' (Subtype.val ⁻¹' D)) := by
  intro q₁ q₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
  have hval : unitScale (unitSec q₂) (y₂ : realSpace K) =
      unitScale (unitSec q₁) (y₁ : realSpace K) := by
    simpa only [unitSurfacePoint_mul] using congrArg Subtype.val heq
  have hmem : unitScale ((unitSec q₂)⁻¹ * unitSec q₁) (y₁ : realSpace K) ∈ D := by
    rw [← unitScale_unitScale, ← hval, unitScale_unitScale, inv_mul_cancel, unitScale_one]
    exact hy₂
  have htor := (hD.unitScale_mem_iff _ hy₁ _).mp hmem
  exact hne (unitSec_inv_mul_mem_torsion_iff.mp htor)

private theorem iUnion_surfaceMul_unitSec_image {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    (⋃ q : (𝓞 K)ˣ ⧸ Units.torsion K,
      (surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨v, hv⟩ := hD.exists_unitScale_mem (y : realSpace K) y.property
  let q : (𝓞 K)ˣ ⧸ Units.torsion K := QuotientGroup.mk v⁻¹
  have hq : (unitSec q : (𝓞 K)ˣ ⧸ Units.torsion K) = QuotientGroup.mk v⁻¹ := Quotient.out_eq q
  have htor : v * unitSec q ∈ Units.torsion K := by
    simpa using QuotientGroup.eq.mp hq.symm
  let x : normOneSurface K := ⟨unitScale v (y : realSpace K), hD.subset hv⟩
  refine Set.mem_iUnion.mpr ⟨q, x, hv, Subtype.ext ?_⟩
  rw [unitSurfacePoint_mul]
  change unitScale (unitSec q) (unitScale v (y : realSpace K)) = (y : realSpace K)
  rw [unitScale_unitScale, mul_comm (unitSec q) v]
  exact (unitScale_eq_self_iff (fun w ↦ ((mem_normOneSurface.mp y.property).1 w).ne') _).mpr htor

private theorem integrableOn_latticeTheta_surfaceScale
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : normOneSurface K ↦ latticeTheta L (surfaceScale (x : realSpace K) t))
      (Subtype.val ⁻¹' D) (surfaceHaar K) := by
  obtain ⟨C, hC1, hC⟩ := exists_forall_mem_Icc_of_isBounded hDb
  set δ := C⁻¹ * t ^ (1 / (Module.finrank ℚ K : ℝ))
  have hδ : 0 < δ := by positivity
  have hsc : Continuous fun x : normOneSurface K ↦ surfaceScale (x : realSpace K) t :=
    continuous_surfaceScale.comp (continuous_subtype_val.prodMk continuous_const)
  have hcont : Continuous (fun x : normOneSurface K ↦
      latticeTheta L (surfaceScale (x : realSpace K) t)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_latticeTheta L
        (surfaceScale_pos (mem_normOneSurface.mp x.property).1 ht)).comp
        (f := fun y : normOneSurface K ↦ surfaceScale (y : realSpace K) t) hsc.continuousAt
  have hfin : surfaceHaar K (Subtype.val ⁻¹' D) < ∞ := surfaceHaar_preimage_lt_top hDb
  have hmeas : AEStronglyMeasurable (fun x : normOneSurface K ↦
      latticeTheta L (surfaceScale (x : realSpace K) t))
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := hcont.aestronglyMeasurable
  refine (integrableOn_const hfin.ne (C := ‖latticeTheta L fun _ ↦ δ‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurable_subtype_coe hDm)] with x hx
  refine norm_latticeTheta_le L (fun _ ↦ hδ) fun w ↦ ?_
  rw [surfaceScale_apply]
  exact mul_le_mul_of_nonneg_right (hC x hx x.property w).1 (by positivity)

/-- **Domain independence of the Mellin kernel for ideal lattices**: for any invertible fractional
ideal `I`, any two unit fundamental domains `D₁, D₂` give the same Mellin kernel on `u > 0`. -/
theorem mellinKernel_eq_of_isUnitFundamentalDomain
    {D₁ D₂ : Set (realSpace K)}
    (hD₁ : IsUnitFundamentalDomain K D₁) (hD₂ : IsUnitFundamentalDomain K D₂)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {u : ℝ} (hu : 0 < u) :
    mellinKernel D₁ (idealLattice K I) u = mellinKernel D₂ (idealLattice K I) u := by
  classical
  have : Countable ((𝓞 K)ˣ ⧸ Units.torsion K) := countable_unitQuot
  set V := ZLattice.covolume (idealLattice K I) volume
  have hV : 0 < V := ZLattice.covolume_pos _ volume
  have ht : 0 < u / V ^ 2 := div_pos hu (sq_pos_of_pos hV)
  set g : normOneSurface K → ℂ := fun x ↦
    latticeTheta (idealLattice K I) (surfaceScale (x : realSpace K) (u / V ^ 2))
  have hg_inv (v : (𝓞 K)ˣ) (x : normOneSurface K) :
      g (surfaceMul (unitSurfacePoint v) x) = g x := by
    simp only [g, unitSurfacePoint_mul, surfaceScale_unitScale, latticeTheta_unitScale]
  have hint₁ : IntegrableOn g (Subtype.val ⁻¹' D₁) (surfaceHaar K) :=
    integrableOn_latticeTheta_surfaceScale _ hD₁.measurableSet hD₁.isBounded ht
  have hint₂ : IntegrableOn g (Subtype.val ⁻¹' D₂) (surfaceHaar K) :=
    integrableOn_latticeTheta_surfaceScale _ hD₂.measurableSet hD₂.isBounded ht
  have hmp (q : (𝓞 K)ˣ ⧸ Units.torsion K) :=
    measurePreserving_surfaceMul (unitSurfacePoint (unitSec q))
  have hme (q : (𝓞 K)ˣ ⧸ Units.torsion K) :=
    (surfaceMul (unitSurfacePoint (unitSec q))).measurableEmbedding
  let A (q : (𝓞 K)ˣ ⧸ Units.torsion K) : Set (normOneSurface K) :=
    (Subtype.val ⁻¹' D₁) ∩
      ((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D₂))
  let B (q : (𝓞 K)ˣ ⧸ Units.torsion K) : Set (normOneSurface K) :=
    ((surfaceMul (unitSurfacePoint (unitSec q))) ⁻¹' (Subtype.val ⁻¹' D₁)) ∩
      (Subtype.val ⁻¹' D₂)
  have hAm (q : (𝓞 K)ˣ ⧸ Units.torsion K) : MeasurableSet (A q) :=
    (measurable_subtype_coe hD₁.measurableSet).inter
      ((hme q).measurableSet_image.mpr (measurable_subtype_coe hD₂.measurableSet))
  have hBm (q : (𝓞 K)ˣ ⧸ Units.torsion K) : MeasurableSet (B q) :=
    ((surfaceMul (unitSurfacePoint (unitSec q))).continuous.measurable
      (measurable_subtype_coe hD₁.measurableSet)).inter
      (measurable_subtype_coe hD₂.measurableSet)
  have hA_disj : Pairwise fun q₁ q₂ ↦ Disjoint (A q₁) (A q₂) := fun q₁ q₂ hne ↦
    (surfaceMul_unitSec_image_pairwiseDisjoint hD₂ hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hA_union : (⋃ q, A q) = Subtype.val ⁻¹' D₁ := by
    rw [← Set.inter_iUnion, iUnion_surfaceMul_unitSec_image hD₂, Set.inter_univ]
  have hB_disj : Pairwise fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂) := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hx₁, hxD₂⟩ ⟨hx₂, _⟩
    have hy₁ : unitScale (unitSec q₁) (x : realSpace K) ∈ D₁ := by
      simpa only [Set.mem_preimage, unitSurfacePoint_mul] using hx₁
    have hy₂ : unitScale (unitSec q₂) (x : realSpace K) ∈ D₁ := by
      simpa only [Set.mem_preimage, unitSurfacePoint_mul] using hx₂
    have hmem : unitScale ((unitSec q₂)⁻¹ * unitSec q₁) (unitScale (unitSec q₂) x) ∈ D₁ := by
      rw [unitScale_unitScale, mul_comm ((unitSec q₂)⁻¹ * unitSec q₁), mul_inv_cancel_left]
      exact hy₁
    have htor := (hD₁.unitScale_mem_iff _ hy₂ _).mp hmem
    exact hne (unitSec_inv_mul_mem_torsion_iff.mp htor)
  have hB_union : (⋃ q, B q) = Subtype.val ⁻¹' D₂ := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_right) fun x hx ↦ ?_
    obtain ⟨v, hv⟩ := hD₁.exists_unitScale_mem (x : realSpace K) x.property
    let q : (𝓞 K)ˣ ⧸ Units.torsion K := QuotientGroup.mk v
    have hq : (unitSec q : (𝓞 K)ˣ ⧸ Units.torsion K) = QuotientGroup.mk v := Quotient.out_eq q
    have htor : v⁻¹ * unitSec q ∈ Units.torsion K := QuotientGroup.eq.mp hq.symm
    refine Set.mem_iUnion.mpr ⟨q, ?_, hx⟩
    simp only [Set.mem_preimage, unitSurfacePoint_mul]
    have hEq : unitScale (unitSec q) (x : realSpace K) =
        unitScale (v⁻¹ * unitSec q) (unitScale v (x : realSpace K)) := by
      rw [unitScale_unitScale, mul_comm (v⁻¹ * unitSec q), mul_inv_cancel_left]
    rw [hEq,
      (unitScale_eq_self_iff (fun w ↦ ((mem_normOneSurface.mp (hD₁.subset hv)).1 w).ne') _).mpr
        htor]
    exact hv
  have hAB (q : (𝓞 K)ˣ ⧸ Units.torsion K) :
      ∫ x in A q, g x ∂surfaceHaar K = ∫ x in B q, g x ∂surfaceHaar K := by
    have hpre : (surfaceMul (unitSurfacePoint (unitSec q))) ⁻¹' A q = B q := by
      ext x
      simp only [A, B, Set.mem_preimage, Set.mem_inter_iff,
        (surfaceMul (unitSurfacePoint (unitSec q))).injective.mem_set_image]
    calc ∫ x in A q, g x ∂surfaceHaar K
        = ∫ x in (surfaceMul (unitSurfacePoint (unitSec q))) ⁻¹' A q,
            g (surfaceMul (unitSurfacePoint (unitSec q)) x) ∂surfaceHaar K :=
          ((hmp q).setIntegral_preimage_emb (hme q) g (A q)).symm
      _ = ∫ x in B q, g x ∂surfaceHaar K := by
          rw [hpre]
          exact setIntegral_congr_fun (hBm q) fun x _ ↦ hg_inv (unitSec q) x
  rw [mellinKernel_def, mellinKernel_def]
  congr 1
  calc ∫ x in Subtype.val ⁻¹' D₁, g x ∂surfaceHaar K
      = ∫ x in ⋃ q, A q, g x ∂surfaceHaar K := by rw [hA_union]
    _ = ∑' q, ∫ x in A q, g x ∂surfaceHaar K :=
        integral_iUnion hAm hA_disj (hA_union ▸ hint₁)
    _ = ∑' q, ∫ x in B q, g x ∂surfaceHaar K := tsum_congr hAB
    _ = ∫ x in ⋃ q, B q, g x ∂surfaceHaar K :=
        (integral_iUnion hBm hB_disj (hB_union ▸ hint₂)).symm
    _ = ∫ x in Subtype.val ⁻¹' D₂, g x ∂surfaceHaar K := by rw [hB_union]

/-! ### Part 2: Principal-Ideal Scaling and Class-Group Invariance -/

private theorem absNorm_spanSingleton_eq_abs_norm (α : Kˣ) :
    (FractionalIdeal.absNorm
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K)) : ℝ) =
      |(Algebra.norm ℚ (α : K) : ℝ)| := by
  rw [FractionalIdeal.absNorm_span_singleton (𝓞 K)]
  simp

private theorem archNorm_place_sq (α : Kˣ) :
    archNorm (fun w : InfinitePlace K ↦ w (α : K) ^ 2) =
      |(Algebra.norm ℚ (α : K) : ℝ)| ^ 2 := by
  rw [archNorm_apply]
  have h1 : ∀ w : InfinitePlace K, (w (α : K) ^ 2) ^ w.mult = (w (α : K) ^ w.mult) ^ 2 := fun w ↦ by
    rw [← pow_mul, mul_comm 2, pow_mul]
  simp_rw [h1, Finset.prod_pow]
  rw [InfinitePlace.prod_eq_abs_norm]
  norm_cast

/-- **Class-group invariance of the ideal-lattice Mellin kernel**: fractional ideals in the same
ideal class have identical Mellin kernels over any unit fundamental domain. -/
theorem mellinKernel_eq_of_classGroup_eq {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hIJ : ClassGroup.mk K I = ClassGroup.mk K J) {u : ℝ} (hu : 0 < u) :
    mellinKernel D (idealLattice K I) u = mellinKernel D (idealLattice K J) u := by
  classical
  have hrel : I⁻¹ * J ∈ (toPrincipalIdeal (𝓞 K) K).range := by
    have h1 := congrArg (ClassGroup.equiv K) hIJ
    simp only [ClassGroup.equiv_mk, QuotientGroup.mk'_apply] at h1
    have hmap (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        Units.mapEquiv (↑(FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K K)) L = L :=
      Units.ext (by simp)
    rw [hmap, hmap] at h1
    exact QuotientGroup.eq.mp h1
  obtain ⟨α, hα⟩ := hrel
  have hJval : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * (I : FractionalIdeal (𝓞 K)⁰ K) := by
    have hmul : J = I * toPrincipalIdeal (𝓞 K) K α := by
      rw [hα, mul_inv_cancel_left]
    rw [hmul, Units.val_mul, coe_toPrincipalIdeal, mul_comm]
  let c : realSpace K := fun w ↦ w (α : K) ^ 2
  have hc_pos : ∀ w, 0 < c w := fun w ↦ pow_pos (pos_iff.mpr α.ne_zero) 2
  have hNc_pos : 0 < archNorm c := archNorm_pos hc_pos
  let s : normOneSurface K := ⟨surfacePart c, surfacePart_mem_normOneSurface hc_pos⟩
  have hV_I : 0 < ZLattice.covolume (idealLattice K I) volume := ZLattice.covolume_pos _ volume
  have hV_J : ZLattice.covolume (idealLattice K J) volume =
      |(Algebra.norm ℚ (α : K) : ℝ)| * ZLattice.covolume (idealLattice K I) volume := by
    rw [covolume_idealLattice, covolume_idealLattice, hJval, map_mul]
    push_cast
    rw [absNorm_spanSingleton_eq_abs_norm]
    ring
  have hN_ne : |(Algebra.norm ℚ (α : K) : ℝ)| ≠ 0 := by
    have := (Algebra.norm_eq_zero_iff (S := K) (R := ℚ)).not.mpr α.ne_zero
    exact abs_ne_zero.mpr (by exact_mod_cast this)
  let e : idealLattice K I ≃ idealLattice K J :=
    { toFun := fun x ↦ ⟨mixedEmbedding K (α : K) * x, by
        obtain ⟨a, ha, hx⟩ := (mem_idealLattice K I).mp x.2
        rw [mem_idealLattice]
        refine ⟨(α : K) * a, ?_, by rw [map_mul, hx]⟩
        rw [hJval]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) ha⟩
      invFun := fun y ↦ ⟨mixedEmbedding K (α⁻¹ : K) * y, by
        obtain ⟨b, hb, hy⟩ := (mem_idealLattice K J).mp y.2
        rw [hJval] at hb
        have ha : (α : K)⁻¹ * b ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
          have hmem := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (α : K)⁻¹) hb
          rw [← mul_assoc] at hmem
          have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K)⁻¹ *
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ α.ne_zero, map_one]
          rw [h1, one_mul] at hmem
          exact hmem
        rw [mem_idealLattice]
        exact ⟨(α : K)⁻¹ * b, ha, by rw [map_mul, hy]⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        simp [← mul_assoc, ← map_mul]
      right_inv := fun y ↦ Subtype.ext <| by
        simp [← mul_assoc, ← map_mul] }
  have htheta (y : realSpace K) :
      latticeTheta (idealLattice K J) y = latticeTheta (idealLattice K I) (c * y) := by
    rw [latticeTheta_def, latticeTheta_def, ← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    simp only [e, Equiv.coe_fn_mk, archGaussian_apply, map_mul, normAtPlace_apply, Pi.mul_apply, c]
    congr 4 with w
    ring
  have hpt (x : normOneSurface K) :
      latticeTheta (idealLattice K J)
          (surfaceScale (x : realSpace K) (u / ZLattice.covolume (idealLattice K J) volume ^ 2)) =
        latticeTheta (idealLattice K I)
          (surfaceScale (surfaceMul s x : realSpace K)
            (u / ZLattice.covolume (idealLattice K I) volume ^ 2)) := by
    rw [htheta]
    congr 1
    ext w
    have hrad : u / ZLattice.covolume (idealLattice K J) volume ^ 2 =
        u / (archNorm c * ZLattice.covolume (idealLattice K I) volume ^ 2) := by
      rw [hV_J, archNorm_place_sq]
      field_simp [hN_ne, hV_I.ne']
    have hrpow :
        (u / (archNorm c * ZLattice.covolume (idealLattice K I) volume ^ 2)) ^
            (1 / (Module.finrank ℚ K : ℝ)) *
          archNorm c ^ (1 / (Module.finrank ℚ K : ℝ)) =
        (u / ZLattice.covolume (idealLattice K I) volume ^ 2) ^
            (1 / (Module.finrank ℚ K : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) hNc_pos.le]
      congr 1
      field_simp [hNc_pos.ne', hV_I.ne']
    simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, s,
      surfacePart_apply c hNc_pos.le, hrad]
    have hdiv : c w / archNorm c ^ (1 / (Module.finrank ℚ K : ℝ)) * (x : realSpace K) w *
          (u / ZLattice.covolume (idealLattice K I) volume ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ)) =
        c w * (x : realSpace K) w *
          ((u / ZLattice.covolume (idealLattice K I) volume ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ)) /
            archNorm c ^ (1 / (Module.finrank ℚ K : ℝ))) := by ring
    rw [hdiv, ← hrpow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hNc_pos _).ne']
    ring
  have hpre : surfaceMul s ⁻¹' (Subtype.val ⁻¹' ((surfacePart c * ·) '' D)) =
      Subtype.val ⁻¹' D := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply, s]
    exact Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦
      mul_left_cancel₀ ((mem_normOneSurface.mp (surfacePart_mem_normOneSurface hc_pos)).1 w).ne'
        (congrFun hab w)
  have heq_img : mellinKernel D (idealLattice K J) u =
      mellinKernel ((surfacePart c * ·) '' D) (idealLattice K I) u := by
    rw [mellinKernel_def, mellinKernel_def]
    congr 1
    simp_rw [hpt]
    rw [← hpre]
    exact (measurePreserving_surfaceMul s).setIntegral_preimage_emb
      (surfaceMul s).measurableEmbedding
      (fun y : normOneSurface K ↦ latticeTheta (idealLattice K I)
        (surfaceScale (y : realSpace K) (u / ZLattice.covolume (idealLattice K I) volume ^ 2)))
      (Subtype.val ⁻¹' ((surfacePart c * ·) '' D))
  rw [heq_img]
  exact mellinKernel_eq_of_isUnitFundamentalDomain hD
    (hD.mul (surfacePart_mem_normOneSurface hc_pos)) I hu

/-! ### Part 3: Constant Term, Positivity, and Rapid Decay -/

variable (K) in
/-- The constant term of a single ideal-class Mellin kernel: `2^(r₁ + r₂ - 1) * R_K / w_K`. -/
def kernelConst : ℝ :=
  2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * Units.regulator K / (Units.torsionOrder K : ℝ)

/-- Definitional expansion of `kernelConst K`. -/
theorem kernelConst_def :
    kernelConst K =
      2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * Units.regulator K /
        (Units.torsionOrder K : ℝ) := by rfl

/-- The Mellin kernel constant term `kernelConst K` is strictly positive. -/
theorem kernelConst_pos : 0 < kernelConst K := by
  rw [kernelConst_def]
  exact div_pos (mul_pos (by positivity) (Units.regulator_pos K))
    (Nat.cast_pos.mpr (Units.torsionOrder_pos K))

/-- Explicit covolume of `idealLattice K I`, avoiding classical `NormedAddCommGroup` binders. -/
private def idealCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
    (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt ((discr K).natAbs : ℝ)

private theorem idealCovolume_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : 0 < idealCovolume I := by
  classical
  have hpos : 0 < ZLattice.covolume (idealLattice K I) volume := ZLattice.covolume_pos _ volume
  have habs_discr : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [covolume_idealLattice, habs_discr] at hpos
  exact hpos

/-- Separating the zero lattice point from `mellinKernel` leaves the integral of `θ_L - 1`. -/
private theorem mellinKernel_sub_kernelConst {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {u : ℝ} (hu : 0 < u) :
    mellinKernel D (idealLattice K I) u - (kernelConst K : ℂ) =
      (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        ∫ x in Subtype.val ⁻¹' D,
          (latticeTheta (idealLattice K I)
            (surfaceScale (x : realSpace K) (u / idealCovolume I ^ 2)) - 1)
          ∂surfaceHaar K := by
  classical
  have habs_discr : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hV_eq : ZLattice.covolume (idealLattice K I) volume = idealCovolume I := by
    rw [covolume_idealLattice, habs_discr]; rfl
  have hV : 0 < idealCovolume I := idealCovolume_pos I
  have ht : 0 < u / idealCovolume I ^ 2 := div_pos hu (sq_pos_of_pos hV)
  have hint := integrableOn_latticeTheta_surfaceScale (idealLattice K I)
    hD.measurableSet hD.isBounded ht
  have hfin : surfaceHaar K (Subtype.val ⁻¹' D) < ∞ := surfaceHaar_preimage_lt_top hD.isBounded
  have hR_nonneg : 0 ≤ Units.regulator K := (Units.regulator_pos K).le
  have hvol : (surfaceHaar K).real (Subtype.val ⁻¹' D) =
      2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * Units.regulator K /
        2 ^ nrComplexPlaces K := by
    rw [Measure.real, surfaceHaar_of_isUnitFundamentalDomain hD,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_sub hint (integrableOn_const hfin.ne), setIntegral_const,
    Complex.real_smul, mul_one, hvol, mellinKernel_def, hV_eq, mul_sub]
  congr 1
  rw [kernelConst_def]
  push_cast
  have h2 : (2 : ℂ) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [h2]

private theorem integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

/-- For `u > 0`, the shifted ideal-lattice Mellin kernel `mellinKernel D (idealLattice K I) u -
kernelConst K` is real-valued. -/
theorem mellinKernel_sub_kernelConst_im_eq_zero {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {u : ℝ} (hu : 0 < u) :
    (mellinKernel D (idealLattice K I) u - (kernelConst K : ℂ)).im = 0 := by
  rw [mellinKernel_sub_kernelConst hD I hu]
  have ht : 0 < u / idealCovolume I ^ 2 := div_pos hu (sq_pos_of_pos (idealCovolume_pos I))
  have hreal : ∀ x : normOneSurface K,
      (latticeTheta (idealLattice K I)
          (surfaceScale (x : realSpace K) (u / idealCovolume I ^ 2)) - 1) =
        ((∑' a : {a : idealLattice K I // a ≠ 0},
          Real.exp (-Real.pi * ∑ w,
            surfaceScale (x : realSpace K) (u / idealCovolume I ^ 2) w *
              normAtPlace w (a : mixedSpace K) ^ 2) : ℝ) : ℂ) := fun x ↦ by
    rw [latticeTheta_eq_one_add _ _ (surfaceScale_pos (mem_normOneSurface.mp x.2).1 ht),
      add_sub_cancel_left, Complex.ofReal_tsum]
    exact tsum_congr fun a ↦ archGaussian_apply _ _
  simp_rw [hreal]
  rw [integral_complex_ofReal]
  have hc : ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- For `u > 0`, the shifted ideal-lattice Mellin kernel `mellinKernel D (idealLattice K I) u -
kernelConst K` has nonnegative real part. -/
theorem mellinKernel_sub_kernelConst_re_nonneg {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {u : ℝ} (hu : 0 < u) :
    0 ≤ (mellinKernel D (idealLattice K I) u - (kernelConst K : ℂ)).re := by
  rw [mellinKernel_sub_kernelConst hD I hu]
  have ht : 0 < u / idealCovolume I ^ 2 := div_pos hu (sq_pos_of_pos (idealCovolume_pos I))
  have hreal : ∀ x : normOneSurface K,
      (latticeTheta (idealLattice K I)
          (surfaceScale (x : realSpace K) (u / idealCovolume I ^ 2)) - 1) =
        ((∑' a : {a : idealLattice K I // a ≠ 0},
          Real.exp (-Real.pi * ∑ w,
            surfaceScale (x : realSpace K) (u / idealCovolume I ^ 2) w *
              normAtPlace w (a : mixedSpace K) ^ 2) : ℝ) : ℂ) := fun x ↦ by
    rw [latticeTheta_eq_one_add _ _ (surfaceScale_pos (mem_normOneSurface.mp x.2).1 ht),
      add_sub_cancel_left, Complex.ofReal_tsum]
    exact tsum_congr fun a ↦ archGaussian_apply _ _
  simp_rw [hreal]
  rw [integral_complex_ofReal]
  have hc : ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_nonneg (by positivity) (setIntegral_nonneg (measurable_subtype_coe hD.measurableSet)
    fun x _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Rapid decay of `mellinKernel D (idealLattice K I) u - kernelConst K` at `∞`: it is `O(u ^ r)`
as `u → ∞` for every `r : ℝ`. -/
theorem isBigO_mellinKernel_sub_kernelConst {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    (fun u ↦ mellinKernel D (idealLattice K I) u - (kernelConst K : ℂ)) =O[atTop]
      (fun u ↦ u ^ r) := by
  set V := idealCovolume I
  have hV : 0 < V := idealCovolume_pos I
  have hV2 : 0 < V ^ 2 := sq_pos_of_pos hV
  obtain ⟨c, hc, C, hC, hdec⟩ :=
    exists_norm_latticeTheta_surfaceScale_sub_one_le (idealLattice K I) hD.isBounded hD.subset
  have htend : Tendsto (fun u : ℝ ↦ u / V ^ 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const hV2 tendsto_id
  have hdec' := htend.eventually hdec
  set c' := c * (V ^ 2) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)
  have hc' : 0 < c' := by positivity
  have hn : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  apply TauCeti.isBigO_rpow_of_isBigO_exp_neg hc' hn
  set M := (2 : ℝ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℝ) *
    ((surfaceHaar K).real (Subtype.val ⁻¹' D) * C)
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [hdec', eventually_gt_atTop (0 : ℝ)] with u hu_dec hu
  rw [mellinKernel_sub_kernelConst hD I hu, norm_mul, norm_div, norm_pow, Complex.norm_ofNat,
    Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbound : ‖∫ x in Subtype.val ⁻¹' D,
      (latticeTheta (idealLattice K I) (surfaceScale (x : realSpace K) (u / V ^ 2)) - 1)
      ∂surfaceHaar K‖ ≤
      (surfaceHaar K).real (Subtype.val ⁻¹' D) *
        (C * Real.exp (-c' * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
    have hfin : surfaceHaar K (Subtype.val ⁻¹' D) < ∞ := surfaceHaar_preimage_lt_top hD.isBounded
    calc ‖∫ x in Subtype.val ⁻¹' D,
          (latticeTheta (idealLattice K I) (surfaceScale (x : realSpace K) (u / V ^ 2)) - 1)
          ∂surfaceHaar K‖
        ≤ ∫ x in Subtype.val ⁻¹' D,
            ‖latticeTheta (idealLattice K I) (surfaceScale (x : realSpace K) (u / V ^ 2)) - 1‖
            ∂surfaceHaar K := norm_integral_le_integral_norm _
      _ ≤ ∫ _x in Subtype.val ⁻¹' D,
            (C * Real.exp (-c' * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) ∂surfaceHaar K := by
          refine setIntegral_mono_on ?_ (integrableOn_const hfin.ne)
            (measurable_subtype_coe hD.measurableSet) fun x hx ↦ ?_
          · exact ((integrableOn_latticeTheta_surfaceScale _ hD.measurableSet hD.isBounded
              (div_pos hu hV2)).sub (integrableOn_const hfin.ne)).norm
          · have h1 := hu_dec x hx
            have hpow : (u / V ^ 2) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
                (V ^ 2) ^ (-(Module.finrank ℚ K : ℝ)⁻¹) * u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
              rw [div_eq_mul_inv, Real.mul_rpow hu.le (inv_nonneg.mpr hV2.le),
                Real.inv_rpow hV2.le, ← Real.rpow_neg hV2.le, mul_comm]
            rw [hpow] at h1
            simpa only [c', neg_mul, mul_assoc] using h1
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  calc (2 : ℝ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℝ) *
        ‖∫ x in Subtype.val ⁻¹' D,
          (latticeTheta (idealLattice K I) (surfaceScale (x : realSpace K) (u / V ^ 2)) - 1)
          ∂surfaceHaar K‖
      ≤ (2 : ℝ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℝ) *
        ((surfaceHaar K).real (Subtype.val ⁻¹' D) *
          (C * Real.exp (-c' * u ^ (Module.finrank ℚ K : ℝ)⁻¹))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = M * Real.exp (-c' * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring

/-! ### Part 4: Mellin Transform of a Partial Zeta Kernel -/

private theorem ae_multHaar_pos : ∀ᵐ t : ℝ ∂multHaar, 0 < t := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬0 < a} = Set.Iic 0 := by ext a; simp
  rw [hset]
  exact multHaar_Iic_zero

/-- The bijection `((𝓞 K)ˣ ⧸ torsion K) × idealSet K J ≃ {a : idealLattice K J // a ≠ 0}`. -/
private def unitQuotProdIdealSetEquiv (J : (Ideal (𝓞 K))⁰) :
    ((𝓞 K)ˣ ⧸ Units.torsion K) × idealSet K J ≃
      {a : idealLattice K (FractionalIdeal.mk0 K J) // a ≠ 0} := by
  classical
  have hmem_lat : ∀ b : idealSet K J,
      (b : mixedSpace K) ∈ idealLattice K (FractionalIdeal.mk0 K J) := fun b ↦ b.2.2
  have hne_zero : ∀ b : idealSet K J, (b : mixedSpace K) ≠ 0 := fun b h0 ↦ by
    have := fundamentalCone.norm_pos_of_mem b.2.1
    rw [h0, map_zero] at this
    exact lt_irrefl 0 this
  have hnorm_ne : ∀ a : idealLattice K (FractionalIdeal.mk0 K J), a ≠ 0 →
      mixedEmbedding.norm (a : mixedSpace K) ≠ 0 := fun a ha ↦ by
    obtain ⟨x, _, hx⟩ := (mem_idealLattice K _).mp a.2
    have hx0 : x ≠ 0 := fun h ↦ ha (Subtype.ext (by rw [← hx, h, map_zero]; rfl))
    rw [← hx, mixedEmbedding.norm_eq_norm]
    exact Rat.cast_ne_zero.mpr
      (abs_ne_zero.mpr ((Algebra.norm_eq_zero_iff (S := K) (R := ℚ)).not.mpr hx0))
  refine Equiv.ofBijective
    (fun p ↦ ⟨⟨unitSec p.1 • (p.2 : mixedSpace K),
        (unitSec p.1).unitSMul_mem_idealLattice_iff _ _ |>.mpr (hmem_lat p.2)⟩,
      fun h ↦ by
        have h' : unitSec p.1 • (p.2 : mixedSpace K) = 0 := congrArg Subtype.val h
        have h'' : (p.2 : mixedSpace K) = 0 := by
          rw [← inv_smul_smul (unitSec p.1) (p.2 : mixedSpace K), h', smul_zero]
        exact hne_zero p.2 h''⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h
    have hval : unitSec q₁ • (b₁ : mixedSpace K) = unitSec q₂ • (b₂ : mixedSpace K) :=
      congrArg (fun x ↦ (x.1 : mixedSpace K)) h
    have hmem : ((unitSec q₂)⁻¹ * unitSec q₁) • (b₁ : mixedSpace K) ∈ fundamentalCone K := by
      rw [mul_smul, hval, inv_smul_smul]
      exact b₂.2.1
    have htor := (fundamentalCone.unit_smul_mem_iff_mem_torsion b₁.2.1 _).mp hmem
    have hq : q₁ = q₂ := unitSec_inv_mul_mem_torsion_iff.mp htor
    subst hq
    have hb : (b₁ : mixedSpace K) = (b₂ : mixedSpace K) := by
      rw [← inv_smul_smul (unitSec q₁) (b₁ : mixedSpace K), hval, inv_smul_smul]
    exact Prod.ext rfl (Subtype.ext hb)
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv⟩ := fundamentalCone.exists_unit_smul_mem (hnorm_ne a ha)
    let q : (𝓞 K)ˣ ⧸ Units.torsion K := QuotientGroup.mk v⁻¹
    have hq : (unitSec q : (𝓞 K)ˣ ⧸ Units.torsion K) = QuotientGroup.mk v⁻¹ := Quotient.out_eq q
    have htor : v * unitSec q ∈ Units.torsion K := by
      simpa using QuotientGroup.eq.mp hq.symm
    let ζ : (𝓞 K)ˣ := (v * unitSec q)⁻¹
    have hζ : ζ ∈ Units.torsion K := inv_mem htor
    have hmem_cone : (ζ * v) • (a : mixedSpace K) ∈ fundamentalCone K := by
      rw [mul_smul]
      exact (fundamentalCone.unit_smul_mem_iff_mem_torsion hv ζ).mpr hζ
    have hlat : (ζ * v) • (a : mixedSpace K) ∈ idealLattice K (FractionalIdeal.mk0 K J) :=
      ((ζ * v).unitSMul_mem_idealLattice_iff _ _).mpr a.2
    have hmem_J : (ζ * v) • (a : mixedSpace K) ∈ idealSet K J := ⟨hmem_cone, hlat⟩
    refine ⟨(q, ⟨_, hmem_J⟩), Subtype.ext (Subtype.ext ?_)⟩
    change unitSec q • ((ζ * v) • (a : mixedSpace K)) = (a : mixedSpace K)
    rw [← mul_smul]
    have h1 : unitSec q * (ζ * v) = 1 := by
      simp [ζ, mul_assoc]
    rw [h1, one_smul]

/-- For a complex place, `Γ_ℝ(2 s) = 2^(s - 1) * Γ_ℂ(s)`. -/
private theorem Gammaℝ_two_mul (s : ℂ) :
    Gammaℝ (2 * s) = (2 : ℂ) ^ (s - 1) * Gammaℂ s := by
  rw [Gammaℝ_def, Gammaℂ_def]
  have h2s : -(2 * s) / 2 = -s := by ring
  have h2s' : 2 * s / 2 = s := by ring
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    have h := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s)
    simpa only [Complex.ofReal_ofNat] using h
  have h2pow : (2 : ℂ) ^ (s - 1) * 2 * (2 : ℂ) ^ (-s) = 1 := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    calc (2 : ℂ) ^ (s - 1) * 2 * (2 : ℂ) ^ (-s)
        = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
      _ = (2 : ℂ) ^ ((s - 1) + 1 + -s) := by
          rw [← Complex.cpow_add _ _ h2ne, ← Complex.cpow_add _ _ h2ne]
      _ = 1 := by
          have hexp : (s - 1) + 1 + -s = 0 := by ring
          rw [hexp, Complex.cpow_zero]
  rw [h2s, h2s', h2pi]
  calc (Real.pi : ℂ) ^ (-s) * Complex.Gamma s
      = ((2 : ℂ) ^ (s - 1) * 2 * (2 : ℂ) ^ (-s)) * ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s) := by
        rw [h2pow, one_mul]
    _ = (2 : ℂ) ^ (s - 1) * (2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s) := by
        ring

/-- **Mellin transform of a single ideal-class kernel**: for `Re s > 1` and a nonzero integral
ideal `J` representing class `c⁻¹`, the Mellin transform at `s / 2` of
`mellinKernel (unitFundamentalDomain K) (idealLattice K J) u - kernelConst K` equals
`|d_K|^(s/2) Γ_ℝ(s)^r₁ Γ_ℂ(s)^r₂ ζ(c, s)`. -/
theorem mellin_mellinKernel_sub_kernelConst
    {c : RayClassGroup (Modulus.one K)} (J : (Ideal (𝓞 K))⁰)
    (hJ : idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm J) = c⁻¹)
    {s : ℂ} (hs : 1 < s.re) :
    mellin (fun u ↦ mellinKernel (unitFundamentalDomain K)
        (idealLattice K (FractionalIdeal.mk0 K J)) u - (kernelConst K : ℂ)) (s / 2) =
      (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K *
        LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s := by
  classical
  have : Countable ((𝓞 K)ˣ ⧸ Units.torsion K) := countable_unitQuot
  have hKcount : Countable K := countable_numberField
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  set L := idealLattice K (FractionalIdeal.mk0 K J)
  have hLcount : Countable L := by
    refine Function.Injective.countable (f := fun a : L ↦
      Classical.choose ((mem_idealLattice K _).mp a.2)) ?_
    intro a₁ a₂ h
    have h1 := (Classical.choose_spec ((mem_idealLattice K _).mp a₁.2)).2
    have h2 := (Classical.choose_spec ((mem_idealLattice K _).mp a₂.2)).2
    exact Subtype.ext (by rw [← h1, ← h2]; exact congrArg (mixedEmbedding K) h)
  have : Countable {a : L // a ≠ 0} := inferInstance
  set V := idealCovolume (FractionalIdeal.mk0 K J)
  have hV : 0 < V := idealCovolume_pos (FractionalIdeal.mk0 K J)
  have hV2 : 0 < V ^ 2 := sq_pos_of_pos hV
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  -- Rewrite Mellin transform as an integral against `multHaar`, and scale `u = V^2 * t`.
  have hmellin : mellin (fun u ↦ mellinKernel D L u - (kernelConst K : ℂ)) (s / 2) =
      ∫ u, (u : ℂ) ^ (s / 2) * (mellinKernel D L u - (kernelConst K : ℂ)) ∂multHaar := by
    simpa only [smul_eq_mul] using
      (integral_multHaar_cpow_smul (fun u ↦ mellinKernel D L u - (kernelConst K : ℂ)) (s / 2)).symm
  rw [hmellin]
  have hscale : ∫ u, (u : ℂ) ^ (s / 2) * (mellinKernel D L u - (kernelConst K : ℂ)) ∂multHaar =
      (V : ℂ) ^ s * ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)) *
        ∫ t, (t : ℂ) ^ (s / 2) *
          (∫ x in Subtype.val ⁻¹' D,
            (∑' a : {a : L // a ≠ 0}, archGaussian (surfaceScale (x : realSpace K) t) a)
            ∂surfaceHaar K) ∂multHaar := by
    have hmp : MeasurePreserving (V ^ 2 * ·) multHaar multHaar :=
      ⟨measurable_const_mul _, map_multHaar_mul_left hV2⟩
    rw [← hmp.integral_comp (Homeomorph.mulLeft₀ (V ^ 2) hV2.ne').measurableEmbedding]
    have hae : ∀ᵐ t ∂multHaar,
        ((V ^ 2 * t : ℝ) : ℂ) ^ (s / 2) *
            (mellinKernel D L (V ^ 2 * t) - (kernelConst K : ℂ)) =
          (V : ℂ) ^ s * ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)) *
            ((t : ℂ) ^ (s / 2) *
              ∫ x in Subtype.val ⁻¹' D,
                (∑' a : {a : L // a ≠ 0}, archGaussian (surfaceScale (x : realSpace K) t) a)
                ∂surfaceHaar K) := by
      filter_upwards [ae_multHaar_pos] with t ht
      have hVt : 0 < V ^ 2 * t := mul_pos hV2 ht
      rw [mellinKernel_sub_kernelConst hD _ hVt, mul_div_cancel_left₀ t hV2.ne',
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hV2.le ht.le]
      have hVsq : ((V ^ 2 : ℝ) : ℂ) ^ (s / 2) = (V : ℂ) ^ s := by
        rw [← Real.rpow_two V, ← Complex.cpow_mul_ofReal_nonneg hV.le]
        congr 1
        push_cast
        ring
      rw [hVsq]
      have hcongr : ∫ x in Subtype.val ⁻¹' D,
          (latticeTheta L (surfaceScale (x : realSpace K) t) - 1) ∂surfaceHaar K =
          ∫ x in Subtype.val ⁻¹' D,
            (∑' a : {a : L // a ≠ 0}, archGaussian (surfaceScale (x : realSpace K) t) a)
            ∂surfaceHaar K := by
        refine setIntegral_congr_fun (measurable_subtype_coe hD.measurableSet) fun x _ ↦ ?_
        rw [latticeTheta_eq_one_add _ _ (surfaceScale_pos (mem_normOneSurface.mp x.2).1 ht),
          add_sub_cancel_left]
      rw [hcongr]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  rw [hscale]
  -- Evaluate the double integral by Tonelli/Fubini on `((surfaceHaar K).restrict D') × multHaar`.
  set μD : Measure (normOneSurface K) := (surfaceHaar K).restrict (Subtype.val ⁻¹' D)
  have : IsFiniteMeasure μD :=
    isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne
  set μP : Measure (normOneSurface K × ℝ) := μD.prod multHaar
  set F : {a : L // a ≠ 0} → normOneSurface K × ℝ → ℂ := fun a p ↦
    archGaussian (surfaceScale (p.1 : realSpace K) p.2) (a : mixedSpace K) * (p.2 : ℂ) ^ (s / 2)
  have hΦm : Measurable (fun p : normOneSurface K × ℝ ↦ surfaceScale (p.1 : realSpace K) p.2) :=
    continuous_surfaceScale.measurable.comp (measurable_subtype_coe.prodMap measurable_id)
  have hFm (a : {a : L // a ≠ 0}) : Measurable (F a) :=
    ((continuous_archGaussian _).measurable.comp hΦm).mul
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow_const _)
  have hnorm_b (b : idealSet K J) : mixedEmbedding.norm (b : mixedSpace K) ≠ 0 :=
    (fundamentalCone.norm_pos_of_mem b.2.1).ne'
  have hae_prod_pos : ∀ᵐ p : normOneSurface K × ℝ ∂((surfaceHaar K).prod multHaar), 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
      (Eventually.of_forall fun _ ↦ ae_multHaar_pos)
  -- Step A: `ENNReal` Tonelli integral for a single `b : idealSet K J` summed over `q`.
  have hq_disj : Pairwise fun q₁ q₂ : (𝓞 K)ˣ ⧸ Units.torsion K ↦
      Disjoint
        (((surfaceMul (unitSurfacePoint (unitSec q₁))) '' (Subtype.val ⁻¹' D)) ×ˢ
          (Set.univ : Set ℝ))
        (((surfaceMul (unitSurfacePoint (unitSec q₂))) '' (Subtype.val ⁻¹' D)) ×ˢ
          (Set.univ : Set ℝ)) :=
    fun _ _ hne ↦ Set.disjoint_prod.mpr (Or.inl (surfaceMul_unitSec_image_pairwiseDisjoint hD hne))
  have hq_meas (q : (𝓞 K)ˣ ⧸ Units.torsion K) :
      MeasurableSet (((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) ×ˢ
        (Set.univ : Set ℝ)) :=
    ((surfaceMul (unitSurfacePoint (unitSec q))).measurableEmbedding.measurableSet_image.mpr
      (measurable_subtype_coe hD.measurableSet)).prod MeasurableSet.univ
  have hq_union : (⋃ q : (𝓞 K)ˣ ⧸ Units.torsion K,
      ((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) ×ˢ
        (Set.univ : Set ℝ)) = Set.univ := by
    rw [← Set.iUnion_prod_const, iUnion_surfaceMul_unitSec_image hD, Set.univ_prod_univ]
  have hlintegral_b (b : idealSet K J) :
      (∑' q : (𝓞 K)ˣ ⧸ Units.torsion K,
        ∫⁻ p, ‖F (unitQuotProdIdealSetEquiv J (q, b)) p‖ₑ ∂μP) =
      ENNReal.ofReal ((Gammaℝ (s.re : ℂ) ^ nrRealPlaces K *
        Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
        (mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-(s.re : ℂ))).re) := by
    let g_b : normOneSurface K × ℝ → ℝ≥0∞ := fun p ↦
      ‖archGaussian (surfaceScale (p.1 : realSpace K) p.2) (b : mixedSpace K) *
        (p.2 : ℂ) ^ (s / 2)‖ₑ
    have hq_eq (q : (𝓞 K)ˣ ⧸ Units.torsion K) :
        ∫⁻ p, ‖F (unitQuotProdIdealSetEquiv J (q, b)) p‖ₑ ∂μP =
        ∫⁻ p in ((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) ×ˢ Set.univ,
          g_b p ∂((surfaceHaar K).prod multHaar) := by
      let φ := (surfaceMul (unitSurfacePoint (unitSec q))).prodCongr (Homeomorph.refl ℝ)
      have hφ_mp : MeasurePreserving φ ((surfaceHaar K).prod multHaar)
          ((surfaceHaar K).prod multHaar) :=
        (measurePreserving_surfaceMul (unitSurfacePoint (unitSec q))).prod (MeasurePreserving.id _)
      have hpre : φ ⁻¹' (((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) ×ˢ
          Set.univ) = (Subtype.val ⁻¹' D) ×ˢ Set.univ := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
        change (surfaceMul (unitSurfacePoint (unitSec q)) x) ∈
            (surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D) ↔
          x ∈ Subtype.val ⁻¹' D
        exact (surfaceMul (unitSurfacePoint (unitSec q))).injective.mem_set_image
      rw [← hφ_mp.setLIntegral_comp_preimage_emb φ.measurableEmbedding g_b _, hpre,
        ← Measure.restrict_prod_eq_prod_univ]
      refine lintegral_congr fun ⟨x, t⟩ ↦ ?_
      change ‖archGaussian (surfaceScale (x : realSpace K) t)
            (unitSec q • (b : mixedSpace K)) * (t : ℂ) ^ (s / 2)‖ₑ =
          ‖archGaussian (surfaceScale (surfaceMul (unitSurfacePoint (unitSec q)) x : realSpace K) t)
            (b : mixedSpace K) * (t : ℂ) ^ (s / 2)‖ₑ
      rw [unitSurfacePoint_mul, archGaussian_unit_smul, surfaceScale_unitScale]
    simp_rw [hq_eq]
    rw [← lintegral_iUnion hq_meas hq_disj, hq_union, Measure.restrict_univ]
    have hmap : ∫⁻ p, g_b p ∂((surfaceHaar K).prod multHaar) =
        ∫⁻ y, ‖archGaussian y (b : mixedSpace K) * (archNorm y : ℂ) ^ (s / 2)‖ₑ ∂archHaar K := by
      rw [archHaar_eq_map, lintegral_map (by
        exact (((continuous_archGaussian _).measurable).mul
          ((Complex.continuous_ofReal.measurable.comp continuous_archNorm.measurable).pow_const
            _)).eNorm) hΦm]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_prod_pos] with ⟨x, t⟩ ht
      simp only [g_b, archNorm_surfaceScale_of_mem_normOneSurface x.2 ht.le]
    rw [hmap]
    have hre_pos : 0 < (s.re : ℂ).re := by simpa using hs0
    have hint_re := integrable_archGaussian_mul_archNorm_cpow (hnorm_b b) hre_pos
    have hval_re := integral_archGaussian_mul_archNorm_cpow (hnorm_b b) hre_pos
    have hre2 : (s.re : ℂ) / 2 = ((s.re / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hnorm_eq : (fun y ↦
          ‖archGaussian y (b : mixedSpace K) * (archNorm y : ℂ) ^ (s / 2)‖ₑ) =ᵐ[archHaar K]
        fun y ↦ ENNReal.ofReal ((archGaussian y (b : mixedSpace K) *
          (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)).re) := by
      filter_upwards [ae_archHaar_pos] with y hy
      have hNy : 0 < archNorm y := archNorm_pos hy
      rw [← ofReal_norm, norm_mul, archGaussian_apply, Complex.norm_real,
        Real.norm_eq_abs, Real.abs_exp, Complex.norm_cpow_eq_rpow_re_of_pos hNy,
        Complex.div_ofNat_re, hre2, ← Complex.ofReal_cpow hNy.le, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hint_re_re : Integrable (fun y ↦ (archGaussian y (b : mixedSpace K) *
        (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)).re) (archHaar K) :=
      Complex.reCLM.integrable_comp hint_re
    rw [lintegral_congr_ae hnorm_eq, ← ofReal_integral_eq_lintegral_ofReal hint_re_re (by
      filter_upwards [ae_archHaar_pos] with y hy
      have hNy : 0 < archNorm y := archNorm_pos hy
      change 0 ≤ (archGaussian y (b : mixedSpace K) * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)).re
      rw [archGaussian_apply, hre2, ← Complex.ofReal_cpow hNy.le,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity)]
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_re
    dsimp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, hval_re]
  -- Step B: Total `ENNReal` sum over `a : {a : L // a ≠ 0}` is finite.
  have hsum_finite : (∑' a : {a : L // a ≠ 0}, ∫⁻ p, ‖F a p‖ₑ ∂μP) ≠ ∞ := by
    rw [← (unitQuotProdIdealSetEquiv J).tsum_eq,
      ← (Equiv.prodComm (idealSet K J) ((𝓞 K)ˣ ⧸ Units.torsion K)).tsum_eq, tsum_prod']
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [tsum_congr fun b ↦ hlintegral_b b]
    have hre_pos : 1 < (s.re : ℂ).re := by simpa using hs
    have hsum_b := hasSum_norm_cpow_idealSet J hre_pos
    have hΓ_nonneg : 0 ≤ (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K *
        Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re := by
      have h1 : 0 < Real.Gamma (s.re / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
      have h2 : 0 < Real.Gamma s.re := Real.Gamma_pos_of_pos hs0
      have hG1 : Gammaℝ (s.re : ℂ) =
          ((Real.pi ^ (-s.re / 2) * Real.Gamma (s.re / 2) : ℝ) : ℂ) := by
        rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
          ← Complex.Gamma_ofReal]
        congr 2 <;> push_cast <;> ring
      have hG2 : Gammaℝ (2 * (s.re : ℂ)) = ((Real.pi ^ (-s.re) * Real.Gamma s.re : ℝ) : ℂ) := by
        rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
          ← Complex.Gamma_ofReal]
        congr 2 <;> push_cast <;> ring
      rw [hG1, hG2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      positivity
    have hterm_le : ∀ b : idealSet K J,
        (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
          (mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-(s.re : ℂ))).re =
        (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re *
          ((mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-(s.re : ℂ))).re := fun b ↦ by
      have hNb : 0 < mixedEmbedding.norm (b : mixedSpace K) :=
        fundamentalCone.norm_pos_of_mem b.2.1
      have hpow : (mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-(s.re : ℂ)) =
          ((mixedEmbedding.norm (b : mixedSpace K) ^ (-s.re) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hNb.le, Complex.ofReal_neg]
      rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hsummable_real : Summable fun b : idealSet K J ↦
        (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
          (mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-(s.re : ℂ))).re := by
      simp_rw [hterm_le]
      exact (Complex.reCLM.summable hsum_b.summable).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun b ↦ by
      rw [hterm_le]
      have hNb : 0 < mixedEmbedding.norm (b : mixedSpace K) :=
        fundamentalCone.norm_pos_of_mem b.2.1
      have hpow : ((mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-(s.re : ℂ))).re =
          mixedEmbedding.norm (b : mixedSpace K) ^ (-s.re) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hNb.le, Complex.ofReal_re]
      rw [hpow]
      exact mul_nonneg hΓ_nonneg (Real.rpow_nonneg hNb.le _)) hsummable_real]
    exact ENNReal.ofReal_ne_top
  -- Step C: Interchange integral and `tsum`, then Fubini, then evaluate per `b : idealSet K J`.
  have hprod_int : Integrable (fun p : normOneSurface K × ℝ ↦ ∑' a : {a : L // a ≠ 0}, F a p)
      μP := by
    refine ⟨(Measurable.tsum hFm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ p, ‖∑' a : {a : L // a ≠ 0}, F a p‖ₑ ∂μP
        ≤ ∫⁻ p, ∑' a : {a : L // a ≠ 0}, ‖F a p‖ₑ ∂μP :=
          lintegral_mono fun p ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' a : {a : L // a ≠ 0}, ∫⁻ p, ‖F a p‖ₑ ∂μP :=
          lintegral_tsum fun a ↦ (hFm a).eNorm.aemeasurable
      _ < ∞ := hsum_finite.lt_top
  have hdouble :
      ∫ t, (t : ℂ) ^ (s / 2) *
          (∫ x in Subtype.val ⁻¹' D,
            (∑' a : {a : L // a ≠ 0}, archGaussian (surfaceScale (x : realSpace K) t) a)
            ∂surfaceHaar K) ∂multHaar =
        ∑' a : {a : L // a ≠ 0}, ∫ p, F a p ∂μP := by
    have h1 : ∀ t : ℝ,
        (t : ℂ) ^ (s / 2) *
          (∫ x in Subtype.val ⁻¹' D,
            (∑' a : {a : L // a ≠ 0}, archGaussian (surfaceScale (x : realSpace K) t) a)
            ∂surfaceHaar K) =
        ∫ x, (∑' a : {a : L // a ≠ 0}, F a (x, t)) ∂μD := fun t ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← tsum_mul_left]
      exact tsum_congr fun a ↦ mul_comm _ _
    simp_rw [h1]
    rw [← integral_prod_symm _ hprod_int]
    exact integral_tsum (fun a ↦ (hFm a).aestronglyMeasurable) hsum_finite
  -- Step D: For each `b : idealSet K J`, summing over `q` gives the gamma integral.
  have hint_b (b : idealSet K J) :
      (∑' q : (𝓞 K)ˣ ⧸ Units.torsion K,
        ∫ p, F (unitQuotProdIdealSetEquiv J (q, b)) p ∂μP) =
      Gammaℝ s ^ nrRealPlaces K * Gammaℝ (2 * s) ^ nrComplexPlaces K *
        (mixedEmbedding.norm (b : mixedSpace K) : ℂ) ^ (-s) := by
    let g_b : normOneSurface K × ℝ → ℂ := fun p ↦
      archGaussian (surfaceScale (p.1 : realSpace K) p.2) (b : mixedSpace K) * (p.2 : ℂ) ^ (s / 2)
    have hg_b_int : Integrable g_b ((surfaceHaar K).prod multHaar) := by
      have hint_arch := integrable_archGaussian_mul_archNorm_cpow (hnorm_b b) hs0
      have hmeas : AEStronglyMeasurable g_b ((surfaceHaar K).prod multHaar) :=
        (((continuous_archGaussian _).measurable.comp hΦm).mul
          ((Complex.continuous_ofReal.measurable.comp
            measurable_snd).pow_const _)).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hmap : ∫⁻ p, ‖g_b p‖ₑ ∂((surfaceHaar K).prod multHaar) =
          ∫⁻ y, ‖archGaussian y (b : mixedSpace K) * (archNorm y : ℂ) ^ (s / 2)‖ₑ ∂archHaar K := by
        rw [archHaar_eq_map, lintegral_map (by
          exact (((continuous_archGaussian _).measurable).mul
            ((Complex.continuous_ofReal.measurable.comp continuous_archNorm.measurable).pow_const
              _)).eNorm) hΦm]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_prod_pos] with ⟨x, t⟩ ht
        simp only [g_b, archNorm_surfaceScale_of_mem_normOneSurface x.2 ht.le]
      rw [hmap]
      exact hint_arch.2
    have hq_eq (q : (𝓞 K)ˣ ⧸ Units.torsion K) :
        ∫ p, F (unitQuotProdIdealSetEquiv J (q, b)) p ∂μP =
        ∫ p in ((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) ×ˢ Set.univ,
          g_b p ∂((surfaceHaar K).prod multHaar) := by
      let φ := (surfaceMul (unitSurfacePoint (unitSec q))).prodCongr (Homeomorph.refl ℝ)
      have hφ_mp : MeasurePreserving φ ((surfaceHaar K).prod multHaar)
          ((surfaceHaar K).prod multHaar) :=
        (measurePreserving_surfaceMul (unitSurfacePoint (unitSec q))).prod (MeasurePreserving.id _)
      have hpre : φ ⁻¹' (((surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D)) ×ˢ
          Set.univ) = (Subtype.val ⁻¹' D) ×ˢ Set.univ := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
        change (surfaceMul (unitSurfacePoint (unitSec q)) x) ∈
            (surfaceMul (unitSurfacePoint (unitSec q))) '' (Subtype.val ⁻¹' D) ↔
          x ∈ Subtype.val ⁻¹' D
        exact (surfaceMul (unitSurfacePoint (unitSec q))).injective.mem_set_image
      rw [← hφ_mp.setIntegral_preimage_emb φ.measurableEmbedding g_b _, hpre,
        ← Measure.restrict_prod_eq_prod_univ]
      refine integral_congr_ae (Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
      change archGaussian (surfaceScale (x : realSpace K) t)
            (unitSec q • (b : mixedSpace K)) * (t : ℂ) ^ (s / 2) =
          archGaussian (surfaceScale (surfaceMul (unitSurfacePoint (unitSec q)) x : realSpace K) t)
            (b : mixedSpace K) * (t : ℂ) ^ (s / 2)
      rw [unitSurfacePoint_mul, archGaussian_unit_smul, surfaceScale_unitScale]
    simp_rw [hq_eq]
    rw [← integral_iUnion hq_meas hq_disj (by rw [hq_union]; exact hg_b_int.integrableOn),
      hq_union, setIntegral_univ]
    have hint_arch := integrable_archGaussian_mul_archNorm_cpow (hnorm_b b) hs0
    have hmap : ∫ p, g_b p ∂((surfaceHaar K).prod multHaar) =
        ∫ y, archGaussian y (b : mixedSpace K) * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K := by
      rw [archHaar_eq_map] at hint_arch ⊢
      rw [integral_map hΦm.aemeasurable hint_arch.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hae_prod_pos] with ⟨x, t⟩ ht
      simp only [g_b, archNorm_surfaceScale_of_mem_normOneSurface x.2 ht.le]
    rw [hmap, integral_archGaussian_mul_archNorm_cpow (hnorm_b b) hs0]
  -- Step E: Summability over the product `idealSet K J × ((𝓞 K)ˣ ⧸ torsion K)` and final algebra.
  have hsummable_prod_norm : Summable (fun p : idealSet K J × ((𝓞 K)ˣ ⧸ Units.torsion K) ↦
      ‖∫ x, F (unitQuotProdIdealSetEquiv J (Equiv.prodComm _ _ p)) x ∂μP‖) := by
    have hle : ∀ a : {a : L // a ≠ 0},
        ‖∫ x, F a x ∂μP‖ ≤ (∫⁻ x, ‖F a x‖ₑ ∂μP).toReal := fun a ↦ by
      have ha_fin : ∫⁻ x, ‖F a x‖ₑ ∂μP < ∞ :=
        lt_of_le_of_lt (le_tsum (f := fun a : {a : L // a ≠ 0} ↦ ∫⁻ x, ‖F a x‖ₑ ∂μP) a)
          hsum_finite.lt_top
      have ha_int : Integrable (F a) μP := ⟨(hFm a).aestronglyMeasurable, ha_fin⟩
      calc ‖∫ x, F a x ∂μP‖
          ≤ ∫ x, ‖F a x‖ ∂μP := norm_integral_le_integral_norm _
        _ = (∫⁻ x, ‖F a x‖ₑ ∂μP).toReal := by
            rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ha_int.norm.aestronglyMeasurable]
            congr 1
            exact lintegral_congr fun _ ↦ ofReal_norm _
    have hsum_enorm : Summable fun a : {a : L // a ≠ 0} ↦ (∫⁻ x, ‖F a x‖ₑ ∂μP).toReal :=
      ENNReal.summable_toReal hsum_finite
    have hsum_a : Summable fun a : {a : L // a ≠ 0} ↦ ‖∫ x, F a x ∂μP‖ :=
      hsum_enorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    exact ((Equiv.prodComm (idealSet K J) ((𝓞 K)ˣ ⧸ Units.torsion K)).trans
      (unitQuotProdIdealSetEquiv J)).summable_iff.mpr hsum_a
  have hsummable_prod := hsummable_prod_norm.of_norm
  rw [hdouble, ← (unitQuotProdIdealSetEquiv J).tsum_eq,
    ← (Equiv.prodComm (idealSet K J) ((𝓞 K)ˣ ⧸ Units.torsion K)).tsum_eq,
    hsummable_prod.tsum_prod' fun b ↦
      (hsummable_prod_norm.comp_injective (Prod.mk_right_injective b)).of_norm]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [tsum_congr hint_b, tsum_mul_left]
  -- Final constant simplification!
  have hV_eq : V = (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) *
      (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt ((discr K).natAbs : ℝ) := by
    simp only [V, idealCovolume, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hJ_pos : (0 : ℝ) < (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hVs : (V : ℂ) ^ s =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
        (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) := by
    have h2pow : ∀ m : ℕ, ((((2⁻¹ : ℝ) ^ m : ℝ) : ℂ)) ^ s = ((2 : ℂ) ^ (-s)) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ih]
        congr 1
        have harg : (2 : ℂ).arg ≠ Real.pi := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
            Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.pi_ne_zero.symm
        rw [Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.inv_cpow (2 : ℂ) s harg,
          Complex.cpow_neg]
    have hsqrt : ((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ s =
        (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) := by
      rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg hD_pos.le]
      congr 1
      push_cast
      ring
    rw [hV_eq, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (Real.sqrt_nonneg _),
      Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hJ_pos.le (by positivity),
      Complex.ofReal_natCast, h2pow, hsqrt]
  rw [LSeries_rayClassCoeff_one_eq_tsum_idealSet J hJ hs, Gammaℝ_two_mul, mul_pow, hVs]
  have h2_cancel : (2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
      ((2 : ℂ) ^ (s - 1)) ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow, ← mul_pow]
    have h20 : (2 : ℂ) ≠ 0 := by norm_num
    have h1 : (2 : ℂ) * (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (s - 1) = 1 := by
      calc (2 : ℂ) * (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (s - 1)
          = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
        _ = (2 : ℂ) ^ ((1 : ℂ) + -s + (s - 1)) := by
            rw [← Complex.cpow_add _ _ h20, ← Complex.cpow_add _ _ h20]
        _ = 1 := by
            have hexp : (1 : ℂ) + -s + (s - 1) = 0 := by ring
            rw [hexp, Complex.cpow_zero]
    rw [h1, one_pow]
  calc (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
          (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
          ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)) *
          (Gammaℝ s ^ nrRealPlaces K * (((2 : ℂ) ^ (s - 1)) ^ nrComplexPlaces K *
            Gammaℂ s ^ nrComplexPlaces K) *
            ∑' a : idealSet K J, ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s))
      = ((2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
            ((2 : ℂ) ^ (s - 1)) ^ nrComplexPlaces K) *
          ((((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
            Gammaℂ s ^ nrComplexPlaces K *
            ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s / (Units.torsionOrder K : ℂ) *
              ∑' a : idealSet K J, ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s))) := by
        ring
    _ = _ := by rw [h2_cancel, one_mul]

end NumberField.Hecke
