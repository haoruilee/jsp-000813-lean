module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.RingTheory.QuasiFinite.Basic
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Abelian Artin `L`-Function Factorization and Vanishing-Order Relations

For a finite Galois number field `K / ℚ` with Galois group `G = Gal(K/ℚ)`, each pair `(H, χ)` of
`H ≤ G` and `χ : H →* ℂˣ` yields `E = K^H` and an abelian extension `M = K^(ker χ_E)` of `E` with
faithful character `χ̄ : Gal(M/E) →* ℂˣ`. We build `abelianLFunction K H χ` on
`U_K = {s : ℂ | 1 - 1 / [K : ℚ] < s.re}`, delete Euler factors above `ramifiedPrimes ℚ K`, and
prove:
1. Invariance of Dedekind zeta data under `ℚ`-algebra isomorphisms.
2. The prime-power Euler logarithm identity for `deletedAbelianL K H χ` on `{1 < s.re}`.
3. Vanishing-order properties of `abelianOrder K β H χ` at real `β ∈ (1 - 1 / [K : ℚ], 1)`:
   conjugation symmetry, boundary values at `⊤` and `⊥`, and linear-relation preservation.
-/

noncomputable section

open Complex Filter Ideal IsDedekindDomain MulAction Topology
open NumberField NumberField.Hecke TauCeti TauCeti.ClassFieldTheory
open scoped ComplexConjugate NumberField Pointwise

namespace NumberField.BrauerSiegel

/-! ### Part 1: Invariance of Dedekind Zeta Data Under `ℚ`-Algebra Equivalences -/

section AlgEquivInvariance

/-- A `ℚ`-algebra equivalence `K₁ ≃ₐ[ℚ] K₂` restricts to a ring equivalence `𝓞 K₁ ≃+* 𝓞 K₂`. -/
private def ringOfIntegersEquivOfAlgEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) :
    𝓞 K₁ ≃+* 𝓞 K₂ where
  toFun x := ⟨e x.1, x.2.map e⟩
  invFun y := ⟨e.symm y.1, y.2.map e.symm⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private theorem absNorm_map_ringEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (e : 𝓞 K₁ ≃+* 𝓞 K₂) (I : Ideal (𝓞 K₁)) :
    Ideal.absNorm (I.map (e : 𝓞 K₁ →+* 𝓞 K₂)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I (I.map (e : 𝓞 K₁ →+* 𝓞 K₂)) e rfl).toEquiv).symm

/-- The Dedekind zeta function `NumberField.dedekindZeta` is invariant under `ℚ`-algebra
equivalences `K₁ ≃ₐ[ℚ] K₂`. -/
public theorem dedekindZeta_eq_of_algEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) (s : ℂ) :
    NumberField.dedekindZeta K₁ s = NumberField.dedekindZeta K₂ s := by
  let eO := ringOfIntegersEquivOfAlgEquiv e
  refine LSeries_congr (fun _ ↦ ?_) s
  congr 1
  refine Nat.card_congr
    { toFun := fun I ↦ ⟨I.1.map (eO : 𝓞 K₁ →+* 𝓞 K₂), by rw [absNorm_map_ringEquiv, I.2]⟩
      invFun := fun J ↦ ⟨J.1.map (eO.symm : 𝓞 K₂ →+* 𝓞 K₁), by rw [absNorm_map_ringEquiv, J.2]⟩
      left_inv := fun I ↦ Subtype.ext (by dsimp only; rw [Ideal.map_map]; simp)
      right_inv := fun J ↦ Subtype.ext (by dsimp only; rw [Ideal.map_map]; simp) }

/-- The Dedekind zeta residue at `s = 1` is invariant under `ℚ`-algebra equivalences
`K₁ ≃ₐ[ℚ] K₂`. -/
public theorem dedekindZeta_residue_eq_of_algEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) :
    NumberField.dedekindZeta_residue K₁ = NumberField.dedekindZeta_residue K₂ :=
  Complex.ofReal_injective <| tendsto_nhds_unique
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K₁).congr fun s ↦ by
      rw [dedekindZeta_eq_of_algEquiv e])
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K₂)

/-- The holomorphic continuation `dedekindZetaMulSubOne` of `(s - 1) ζ_K(s)` on `{s | 0 < s.re}`
is invariant under `ℚ`-algebra equivalences `K₁ ≃ₐ[ℚ] K₂`. -/
public theorem dedekindZetaMulSubOne_eq_of_algEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂)
    {s : ℂ} (hs : 0 < s.re) :
    dedekindZetaMulSubOne K₁ s = dedekindZetaMulSubOne K₂ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have hev : dedekindZetaMulSubOne K₁ =ᶠ[𝓝 (2 : ℂ)] dedekindZetaMulSubOne K₂ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaMulSubOne_eq_mul hz0 hz1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz, dedekindZeta_eq_of_algEquiv e]
  have h1 : AnalyticOnNhd ℂ (dedekindZetaMulSubOne K₁) {z : ℂ | 0 < z.re} :=
    differentiableOn_dedekindZetaMulSubOne.analyticOnNhd hopen
  have h2 : AnalyticOnNhd ℂ (dedekindZetaMulSubOne K₂) {z : ℂ | 0 < z.re} :=
    differentiableOn_dedekindZetaMulSubOne.analyticOnNhd hopen
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hconn (by norm_num) hev hs

/-- The meromorphic continuation `dedekindZetaCont` on `{s | 0 < s.re} \ {1}` is invariant under
`ℚ`-algebra equivalences `K₁ ≃ₐ[ℚ] K₂`. -/
public theorem dedekindZetaCont_eq_of_algEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaCont K₁ s = dedekindZetaCont K₂ s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hmul := dedekindZetaMulSubOne_eq_of_algEquiv e hs
  rw [dedekindZetaMulSubOne_eq_mul hs0 hs1, dedekindZetaMulSubOne_eq_mul hs0 hs1] at hmul
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) hmul

end AlgEquivInvariance

/-! ### Part 2: Abelian Subextensions, Bad Primes, and Abelian Artin `L`-Functions -/

section AbelianSetup

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Transport a linear character `χ : H →* ℂˣ` along `H ≃* Gal(K / K^H)`. -/
private def galChar (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    (K ≃ₐ[IntermediateField.fixedField H] K) →* ℂˣ :=
  χ.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom

omit [IsGalois ℚ K] in
private theorem galChar_eq_one_iff (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    galChar K H χ = 1 ↔ χ = 1 := by
  constructor
  · intro h; ext x
    simpa [galChar] using DFunLike.congr_fun h (IntermediateField.subgroupEquivAlgEquiv H x)
  · intro h; rw [h]; ext x; simp [galChar]

/-- The abelian subextension `M = K^(ker χ_E)` over `E = K^H`. -/
private abbrev abelianSubfield (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    IntermediateField (IntermediateField.fixedField H) K :=
  IntermediateField.fixedField (galChar K H χ).ker

/-- The faithful descended linear character `Gal(M/E) →* ℂˣ` attached to `(H, χ)`. -/
private def descendedChar (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    (abelianSubfield K H χ ≃ₐ[IntermediateField.fixedField H] abelianSubfield K H χ) →* ℂˣ :=
  (AlgEquiv.restrictNormalHom (abelianSubfield K H χ)).liftOfSurjective
    (AlgEquiv.restrictNormalHom_surjective K) ⟨galChar K H χ, by
      rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]⟩

private theorem descendedChar_restrictNormalHom (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    (σ : K ≃ₐ[IntermediateField.fixedField H] K) :
    descendedChar K H χ (AlgEquiv.restrictNormalHom (abelianSubfield K H χ) σ) =
      galChar K H χ σ :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ σ

private theorem descendedChar_injective (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    Function.Injective (descendedChar K H χ) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro τ hτ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K τ
  rw [MonoidHom.mem_ker, descendedChar_restrictNormalHom] at hτ
  exact MonoidHom.mem_ker.mp <| by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact MonoidHom.mem_ker.mpr hτ

private theorem descendedChar_eq_one_iff (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    descendedChar K H χ = 1 ↔ χ = 1 := by
  rw [← galChar_eq_one_iff K H χ]
  constructor
  · intro h; ext σ
    simpa [descendedChar_restrictNormalHom] using
      DFunLike.congr_fun h (AlgEquiv.restrictNormalHom (abelianSubfield K H χ) σ)
  · intro h; ext τ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K τ
    rw [descendedChar_restrictNormalHom]
    exact congrArg Units.val (DFunLike.congr_fun h σ)

private theorem isAbelianGalois_abelianSubfield (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    IsAbelianGalois (IntermediateField.fixedField H) (abelianSubfield K H χ) :=
  { toIsGalois := inferInstance
    is_comm := ⟨fun x y ↦ descendedChar_injective K H χ (by rw [map_mul, map_mul, mul_comm])⟩ }

omit [IsGalois ℚ K] in
private theorem finite_badPrimesOver (H : Subgroup (K ≃ₐ[ℚ] K)) :
    {𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) |
      𝔭.under (𝓞 ℚ) ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K}.Finite := by
  set E := IntermediateField.fixedField H
  have hsub : {𝔭 : HeightOneSpectrum (𝓞 E) |
      𝔭.under (𝓞 ℚ) ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K} =
      ⋃ p ∈ (NumberField.Chebotarev.ramifiedPrimes ℚ K : Set (HeightOneSpectrum (𝓞 ℚ))),
        {𝔭 : HeightOneSpectrum (𝓞 E) | 𝔭.under (𝓞 ℚ) = p} := by ext 𝔭; simp
  rw [hsub]
  refine (NumberField.Chebotarev.ramifiedPrimes ℚ K).finite_toSet.biUnion fun p _ ↦ ?_
  have hfin : (p.asIdeal.primesOver (𝓞 E)).Finite := Algebra.QuasiFinite.finite_primesOver p.asIdeal
  refine Set.Finite.of_finite_image (f := fun 𝔭 : HeightOneSpectrum (𝓞 E) ↦ 𝔭.asIdeal) ?_
    HeightOneSpectrum.asIdeal_injective.injOn
  refine hfin.subset ?_
  rintro _ ⟨𝔭, h𝔭, rfl⟩; exact ⟨𝔭.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal h𝔭).symm⟩⟩

/-- The finite set of height-one primes of `𝓞 (K^H)` lying over `ramifiedPrimes ℚ K`. -/
private def badPrimesOver (H : Subgroup (K ≃ₐ[ℚ] K)) :
    Finset (HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))) :=
  (finite_badPrimesOver K H).toFinset

omit [IsGalois ℚ K] in
private theorem mem_badPrimesOver_iff (H : Subgroup (K ≃ₐ[ℚ] K))
    (𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))) :
    𝔭 ∈ badPrimesOver K H ↔ 𝔭.under (𝓞 ℚ) ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K :=
  Set.Finite.mem_toFinset _

/-- The multiplicative ideal weight on `K^H` attached to `(H, χ)` (`1` when `χ = 1`, and the
primitive Artin–Hecke weight of `descendedChar K H χ` when `χ ≠ 1`). -/
private def abelianWeight (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    MultiplicativeIdealWeight (IntermediateField.fixedField H) := by
  classical
  exact if _ : χ = 1 then
    (1 : MultiplicativeIdealWeight (IntermediateField.fixedField H))
  else
    have : IsAbelianGalois (IntermediateField.fixedField H) (abelianSubfield K H χ) :=
      isAbelianGalois_abelianSubfield K H χ
    (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
      (abelianSubfield K H χ) (descendedChar K H χ)).character.toMultiplicativeIdealWeight

private theorem abelianWeight_one (H : Subgroup (K ≃ₐ[ℚ] K)) :
    abelianWeight K H 1 = 1 := by
  simp [abelianWeight]

private theorem norm_abelianWeight_le_one (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    (I : Ideal (𝓞 (IntermediateField.fixedField H))) :
    ‖abelianWeight K H χ I‖ ≤ 1 := by
  classical
  dsimp only [abelianWeight]
  split_ifs with hχ
  · by_cases hI : I = ⊥
    · simp [hI]
    · simp [hI]
  · have : IsAbelianGalois (IntermediateField.fixedField H) (abelianSubfield K H χ) :=
      isAbelianGalois_abelianSubfield K H χ
    rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
    exact (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
      (abelianSubfield K H χ) (descendedChar K H χ)).character.toUnitaryIdealWeight.norm_le_one I

private theorem summable_idealTerm_abelianWeight (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm (IntermediateField.fixedField H)
      (abelianWeight K H χ).toIdealArithmeticFunction s) := by
  refine (summable_idealTerm_one_iff.mpr hs).norm.of_norm_bounded fun I ↦ ?_
  rw [norm_idealTerm, norm_idealTerm]
  have h1 : ‖(1 : IdealArithmeticFunction (IntermediateField.fixedField H)) I‖ = 1 := by
    rw [← MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.one_apply, ← Ideal.zero_eq_bot,
      ite_eq_right (nonZeroDivisors.ne_zero I.2), norm_one]
  rw [h1, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  gcongr
  exact norm_abelianWeight_le_one K H χ I.1

/-- The `S₀`-deleted multiplicative ideal weight on `K^H`, vanishing at primes above
`ramifiedPrimes ℚ K`. -/
private def deletedAbelianWeight (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    MultiplicativeIdealWeight (IntermediateField.fixedField H) :=
  (abelianWeight K H χ).restrictAway (badPrimesOver K H : Set _)
    (badPrimesOver K H).finite_toSet

private theorem summable_idealTerm_deletedAbelianWeight (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm (IntermediateField.fixedField H)
      (deletedAbelianWeight K H χ).toIdealArithmeticFunction s) := by
  have h := EulerProductData.summable_idealTerm_restrictAway
    (EulerProductData.ofMultiplicativeIdealWeight (abelianWeight K H χ))
    (badPrimesOver K H : Set _)
    (by simpa using summable_idealTerm_abelianWeight K H χ hs)
  have hdata : EulerProductData.ofMultiplicativeIdealWeight (deletedAbelianWeight K H χ) =
      (EulerProductData.ofMultiplicativeIdealWeight (abelianWeight K H χ)).restrictAway
        (badPrimesOver K H : Set _) :=
    EulerProductData.ext fun I ↦ by simp [deletedAbelianWeight]
  simpa [← hdata] using h

/-- The continued abelian Artin `L`-function attached to `(H, χ)` on `U_K`:
`dedekindZetaCont (K^H)` when `χ = 1`, and the primitive Artin–Hecke `L`-function
`L(s, χ̄)` when `χ ≠ 1`. -/
public def abelianLFunction (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) : ℂ → ℂ := by
  classical
  exact if _ : χ = 1 then
    dedekindZetaCont (IntermediateField.fixedField H)
  else
    have : IsAbelianGalois (IntermediateField.fixedField H) (abelianSubfield K H χ) :=
      isAbelianGalois_abelianSubfield K H χ
    continuedLFunctionOfWeight
      (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
        (abelianSubfield K H χ) (descendedChar K H χ)).character.toUnitaryIdealWeight

/-- For the trivial character `1 : H →* ℂˣ`, `abelianLFunction K H 1` equals the continued
Dedekind zeta function of the fixed field `K^H`. -/
public theorem abelianLFunction_one (H : Subgroup (K ≃ₐ[ℚ] K)) :
    abelianLFunction K H 1 = dedekindZetaCont (IntermediateField.fixedField H) := by
  simp [abelianLFunction]

/-- The `S₀`-deleted Euler-factor multiplier on `K^H`. -/
private def badEulerProduct (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) (s : ℂ) : ℂ :=
  ∏ 𝔭 ∈ badPrimesOver K H,
    (1 - abelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)

/-- The `S₀`-deleted abelian `L`-function on `U_K`. -/
private def deletedAbelianL (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) (s : ℂ) : ℂ :=
  abelianLFunction K H χ s * badEulerProduct K H χ s

/-- Pole-clearing multiplier `(s - 1)` for `χ = 1` and `1` for `χ ≠ 1`. -/
private def poleFactor (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then s - 1 else 1

omit [IsGalois ℚ K] in
private theorem poleFactor_one (H : Subgroup (K ≃ₐ[ℚ] K)) (s : ℂ) :
    poleFactor K H 1 s = s - 1 := by
  simp [poleFactor]

omit [IsGalois ℚ K] in
private theorem poleFactor_of_ne_one (H : Subgroup (K ≃ₐ[ℚ] K)) {χ : H →* ℂˣ} (hχ : χ ≠ 1)
    (s : ℂ) : poleFactor K H χ s = 1 := by
  classical
  simp [poleFactor, hχ]

/-- Pole-cleared version of `deletedAbelianL`, holomorphic on all of `U_K`. -/
private def clearedDeletedAbelianL (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) (s : ℂ) : ℂ := by
  classical
  exact if _ : χ = 1 then
    dedekindZetaMulSubOne (IntermediateField.fixedField H) s * badEulerProduct K H χ s
  else
    deletedAbelianL K H χ s

private theorem badEulerProduct_ne_zero (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    {s : ℂ} (hs : 0 < s.re) : badEulerProduct K H χ s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun 𝔭 _ h ↦ ?_
  have h1 : ‖abelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ = 1 := by
    rw [← sub_eq_zero.mp h, norm_one]
  have hnorm_gt : (1 : ℝ) < ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ :=
    𝔭.one_lt_norm_absNorm_cpow hs
  have hle : ‖abelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (zero_lt_one.trans hnorm_gt)).mpr
      ((norm_abelianWeight_le_one K H χ 𝔭.asIdeal).trans_lt hnorm_gt)
  exact hle.ne h1

private theorem differentiableOn_badEulerProduct (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    DifferentiableOn ℂ (badEulerProduct K H χ) Set.univ := by
  classical
  intro s _
  refine DifferentiableAt.differentiableWithinAt ?_
  have hterm : ∀ 𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)),
      DifferentiableAt ℂ
        (fun z : ℂ ↦ 1 - abelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ z) s := by
    intro 𝔭
    have hpos : (Ideal.absNorm 𝔭.asIdeal : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)).ne'
    have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ z) s :=
      differentiableAt_id.const_cpow (Or.inl hpos)
    have hne : (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hpos]
      exact Complex.exp_ne_zero _
    exact (differentiableAt_const _).sub ((differentiableAt_const _).div hcpow hne)
  have hprod : ∀ S : Finset (HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))),
      DifferentiableAt ℂ (fun z : ℂ ↦ ∏ 𝔭 ∈ S,
        (1 - abelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ z)) s := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiableAt_const 1
    | @insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hterm a).mul ih
  exact hprod (badPrimesOver K H)

private theorem one_sub_inv_finrank_le (H : Subgroup (K ≃ₐ[ℚ] K)) :
    1 - 1 / (Module.finrank ℚ (IntermediateField.fixedField H) : ℝ) ≤
      1 - 1 / (Module.finrank ℚ K : ℝ) := by
  have hEpos : (0 : ℝ) < Module.finrank ℚ (IntermediateField.fixedField H) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hEle : Module.finrank ℚ (IntermediateField.fixedField H) ≤ Module.finrank ℚ K := by
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) K
    have hpos : 0 < Module.finrank (IntermediateField.fixedField H) K := Module.finrank_pos
    nlinarith
  have hEle' : (Module.finrank ℚ (IntermediateField.fixedField H) : ℝ) ≤ Module.finrank ℚ K :=
    Nat.cast_le.mpr hEle
  have hdiv : 1 / (Module.finrank ℚ K : ℝ) ≤
      1 / (Module.finrank ℚ (IntermediateField.fixedField H) : ℝ) :=
    one_div_le_one_div_of_le hEpos hEle'
  linarith

omit [IsGalois ℚ K] in
private theorem zero_le_one_sub_inv_finrank :
    (0 : ℝ) ≤ 1 - 1 / (Module.finrank ℚ K : ℝ) := by
  have h1 : (1 : ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have hdiv : 1 / (Module.finrank ℚ K : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  linarith

omit [IsGalois ℚ K] in
private theorem two_mem_halfPlane :
    (2 : ℂ) ∈ {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} := by
  have hpos : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  change 1 - 1 / (Module.finrank ℚ K : ℝ) < (2 : ℂ).re
  rw [Complex.re_ofNat]
  linarith

private theorem differentiableOn_clearedDeletedAbelianL (H : Subgroup (K ≃ₐ[ℚ] K))
    (χ : H →* ℂˣ) :
    DifferentiableOn ℂ (clearedDeletedAbelianL K H χ)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} := by
  classical
  have hbad : DifferentiableOn ℂ (badEulerProduct K H χ)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    (differentiableOn_badEulerProduct K H χ).mono (Set.subset_univ _)
  by_cases hχ : χ = 1
  · have heq : clearedDeletedAbelianL K H χ =
        fun s ↦ dedekindZetaMulSubOne (IntermediateField.fixedField H) s *
          badEulerProduct K H χ s := by
      ext s; simp [clearedDeletedAbelianL, hχ]
    rw [heq]
    refine (differentiableOn_dedekindZetaMulSubOne.mono fun s hs ↦ ?_).mul hbad
    exact (zero_le_one_sub_inv_finrank K).trans_lt hs
  · have : IsAbelianGalois (IntermediateField.fixedField H) (abelianSubfield K H χ) :=
      isAbelianGalois_abelianSubfield K H χ
    have hχ' : descendedChar K H χ ≠ 1 := mt (descendedChar_eq_one_iff K H χ).mp hχ
    have heq : clearedDeletedAbelianL K H χ =
        fun s ↦ continuedLFunctionOfWeight
          (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
            (abelianSubfield K H χ) (descendedChar K H χ)).character.toUnitaryIdealWeight s *
          badEulerProduct K H χ s := by
      ext s; simp [clearedDeletedAbelianL, deletedAbelianL, abelianLFunction, hχ]
    rw [heq]
    have hd := differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ'
    exact (hd.mono fun s hs ↦ (one_sub_inv_finrank_le K H).trans_lt hs).mul hbad

private theorem clearedDeletedAbelianL_eq_of_ne_one (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    {s : ℂ} (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) (hs1 : s ≠ 1) :
    clearedDeletedAbelianL K H χ s =
      poleFactor K H χ s * deletedAbelianL K H χ s := by
  have hs0 : s ≠ 0 := by
    intro h0
    have hre : 0 < s.re := (zero_le_one_sub_inv_finrank K).trans_lt hs
    simp [h0] at hre
  by_cases hχ : χ = 1
  · subst hχ
    rw [poleFactor_one]
    simp only [clearedDeletedAbelianL, deletedAbelianL, abelianLFunction, ↓reduceDIte,
      dedekindZetaMulSubOne_eq_mul hs0 hs1, mul_assoc]
  · rw [poleFactor_of_ne_one K H hχ, one_mul]
    simp [clearedDeletedAbelianL, hχ]

private theorem deletedAbelianL_eq_LSeries (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) :
    deletedAbelianL K H χ s =
      LSeries (normCoeff (IntermediateField.fixedField H)
        (deletedAbelianWeight K H χ).toIdealArithmeticFunction) s := by
  classical
  have hsum := summable_idealTerm_abelianWeight K H χ hs
  have hrest := MultiplicativeIdealWeight.LSeries_restrictAway (abelianWeight K H χ)
    (badPrimesOver K H) hsum
  rw [deletedAbelianWeight, hrest]
  dsimp only [deletedAbelianL, badEulerProduct]
  congr 1
  by_cases hχ : χ = 1
  · simp only [abelianLFunction, abelianWeight, hχ, ↓reduceDIte,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      dedekindZeta_eq_LSeries_normCoeff_one]
  · have : IsAbelianGalois (IntermediateField.fixedField H) (abelianSubfield K H χ) :=
      isAbelianGalois_abelianSubfield K H χ
    simp only [abelianLFunction, abelianWeight, hχ, ↓reduceDIte]
    rw [continuedLFunctionOfWeight_eq_LSeries _ hs,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]

private theorem clearedDeletedAbelianL_ne_zero_of_one_lt_re (H : Subgroup (K ≃ₐ[ℚ] K))
    (χ : H →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    clearedDeletedAbelianL K H χ s ≠ 0 := by
  have hs_u : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re := by
    have hpos : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
    linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [clearedDeletedAbelianL_eq_of_ne_one K H χ hs_u hs1, deletedAbelianL_eq_LSeries K H χ hs]
  refine mul_ne_zero ?_ ?_
  · by_cases hχ : χ = 1
    · subst hχ
      rw [poleFactor_one]
      exact sub_ne_zero.mpr hs1
    · rw [poleFactor_of_ne_one K H hχ]
      exact one_ne_zero
  · exact MultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm _
      (summable_idealTerm_deletedAbelianWeight K H χ hs)

end AbelianSetup

/-! ### Part 3: Local Decomposition-Orbit Identity and Prime-Power Euler Logarithm -/

section LocalOrbitIdentity

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Chosen prime of `𝓞 K` lying over a rational height-one prime `p`. -/
private def primeAbove (p : HeightOneSpectrum (𝓞 ℚ)) : HeightOneSpectrum (𝓞 K) :=
  let P : p.asIdeal.primesOver (𝓞 K) := Classical.choice inferInstance
  ⟨P.1, P.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P.1⟩

private instance primeAbove_liesOver (p : HeightOneSpectrum (𝓞 ℚ)) :
    (primeAbove K p).asIdeal.LiesOver p.asIdeal :=
  (Classical.choice (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 K)))).2.2

/-- Chosen arithmetic Frobenius element of `Gal(K/ℚ)` at `primeAbove K p`. -/
private def frobOf (p : HeightOneSpectrum (𝓞 ℚ)) : K ≃ₐ[ℚ] K :=
  (NumberField.exists_isArithFrobAt ℚ (primeAbove K p).asIdeal (primeAbove K p).ne_bot).choose

private theorem isArithFrobAt_frobOf (p : HeightOneSpectrum (𝓞 ℚ)) :
    IsArithFrobAt (𝓞 ℚ) (frobOf K p) (primeAbove K p).asIdeal :=
  (NumberField.exists_isArithFrobAt ℚ (primeAbove K p).asIdeal (primeAbove K p).ne_bot).choose_spec

omit [IsGalois ℚ K] in
private theorem isUnramifiedAt_tower_parts {E M : Type} [Field E] [NumberField E]
    [Field M] [NumberField M] [Algebra ℚ E] [Algebra E M] [Algebra M K]
    [Algebra E K] [IsScalarTower E M K] [IsScalarTower ℚ E K]
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 ℚ) Q] :
    (Q.under (𝓞 E)).ramificationIdx (𝓞 ℚ) = 1 ∧
      Algebra.IsUnramifiedAt (𝓞 E) Q ∧
      Algebra.IsUnramifiedAt (𝓞 E) (Q.under (𝓞 M)) := by
  have hE : (Q.under (𝓞 E)).IsPrime := Ideal.IsPrime.under (𝓞 E) Q
  have hM : (Q.under (𝓞 M)).IsPrime := Ideal.IsPrime.under (𝓞 M) Q
  have hQ_e : Q.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := Q)).mpr inferInstance
  have ht1 : Q.ramificationIdx (𝓞 ℚ) =
      (Q.under (𝓞 E)).ramificationIdx (𝓞 ℚ) * Q.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_tower (R := 𝓞 ℚ) (Q.under (𝓞 E)) Q
  rw [hQ_e] at ht1
  have he1 : (Q.under (𝓞 E)).ramificationIdx (𝓞 ℚ) = 1 := (mul_eq_one.mp ht1.symm).1
  have he2 : Q.ramificationIdx (𝓞 E) = 1 := (mul_eq_one.mp ht1.symm).2
  have hu2 : Algebra.IsUnramifiedAt (𝓞 E) Q :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 E) (q := Q)).mp he2
  have ht2 : Q.ramificationIdx (𝓞 E) =
      (Q.under (𝓞 M)).ramificationIdx (𝓞 E) * Q.ramificationIdx (𝓞 M) :=
    Ideal.ramificationIdx_tower (R := 𝓞 E) (Q.under (𝓞 M)) Q
  rw [he2] at ht2
  have he3 : (Q.under (𝓞 M)).ramificationIdx (𝓞 E) = 1 := (mul_eq_one.mp ht2.symm).1
  have hu3 : Algebra.IsUnramifiedAt (𝓞 E) (Q.under (𝓞 M)) :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 E) (q := Q.under (𝓞 M))).mp he3
  exact ⟨he1, hu2, hu3⟩

/-- Values of a character of a finite subgroup have complex norm `1`. -/
private theorem norm_char_eq_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (χ : H →* ℂˣ) (h : H) : ‖(χ h : ℂ)‖ = 1 := by
  have hord : (χ h : ℂ) ^ Nat.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have hnp : ‖(χ h : ℂ)‖ ^ Nat.card H = 1 := by rw [← norm_pow, hord, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt Nat.card_pos.ne').ne hnp
  · exact (one_lt_pow₀ hgt Nat.card_pos.ne').ne' hnp

/-- For a cyclic action `⟨σ⟩` on a finite type `X`, `σ ^ m • x = x` iff `|orbit ⟨σ⟩ x| ∣ m`. -/
private theorem zpow_smul_eq_iff_card_orbit_dvd {G X : Type*} [Group G] [MulAction G X]
    [Finite X] (σ : G) (x : X) (m : ℕ) :
    σ ^ m • x = x ↔ Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) ∣ m := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ σ ^ n • x = x := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ σ ^ k • x)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, MulAction.injective (σ ^ i) ?_⟩
      dsimp only; rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hlt.le, ← heq]
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, MulAction.injective (σ ^ j) ?_⟩
      dsimp only; rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hgt.le, heq]
  set d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_fix : σ ^ d • x = x := (Nat.find_spec hex).2
  have hpow_mul : ∀ q : ℕ, σ ^ (d * q) • x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, mul_smul, hd_fix, ih]
  have hzpow_mul : ∀ q : ℤ, σ ^ ((d : ℤ) * q) • x = x := by
    intro q
    rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
    · exact_mod_cast hpow_mul n
    · rw [mul_neg, zpow_neg, inv_smul_eq_iff]
      exact (by exact_mod_cast hpow_mul n : σ ^ ((d : ℤ) * (n : ℤ)) • x = x).symm
  have hd_iff : ∀ k : ℕ, σ ^ k • x = x ↔ d ∣ k := by
    intro k
    constructor
    · intro hk
      have hmod : σ ^ (k % d) • x = x := by
        have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
        rw [← hdiv, pow_add, mul_smul] at hk
        exact MulAction.injective (σ ^ (d * (k / d))) (by dsimp only; rw [hk, hpow_mul])
      by_contra hndvd
      have hr_pos : 0 < k % d := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      exact Nat.find_min hex (Nat.mod_lt k hd_pos) ⟨hr_pos, hmod⟩
    · rintro ⟨q, rfl⟩
      exact hpow_mul q
  have hbij : Function.Bijective (fun k : Fin d ↦
      (⟨σ ^ k.1 • x, ⟨⟨σ ^ k.1, Subgroup.npow_mem_zpowers σ k.1⟩, rfl⟩⟩ :
        MulAction.orbit (Subgroup.zpowers σ) x)) := by
    constructor
    · intro a b hab
      have hval : σ ^ a.1 • x = σ ^ b.1 • x := congrArg Subtype.val hab
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfix : σ ^ (b.1 - a.1) • x = x := MulAction.injective (σ ^ a.1) <| by
          dsimp only; rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hlt.le, ← hval]
        exact Nat.find_min hex (by omega) ⟨Nat.sub_pos_of_lt hlt, hfix⟩
      · have hfix : σ ^ (a.1 - b.1) • x = x := MulAction.injective (σ ^ b.1) <| by
          dsimp only; rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hgt.le, hval]
        exact Nat.find_min hex (by omega) ⟨Nat.sub_pos_of_lt hgt, hfix⟩
    · rintro ⟨_, ⟨⟨g, hg⟩, rfl⟩⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hd_int : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
      have hr0 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n hd_int.ne'
      have hr_lt : (n % (d : ℤ)).toNat < d := by have := Int.emod_lt_of_pos n hd_int; omega
      refine ⟨⟨(n % (d : ℤ)).toNat, hr_lt⟩, Subtype.ext ?_⟩
      change σ ^ (n % (d : ℤ)).toNat • x = σ ^ n • x
      have hsplit : n = (d : ℤ) * (n / (d : ℤ)) + n % (d : ℤ) :=
        (Int.mul_ediv_add_emod n d).symm
      have hcast : ((n % (d : ℤ)).toNat : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg hr0
      calc σ ^ (n % (d : ℤ)).toNat • x
          = σ ^ (n % (d : ℤ)) • x := by rw [← zpow_natCast, hcast]
        _ = σ ^ (n % (d : ℤ)) • (σ ^ ((d : ℤ) * (n / (d : ℤ))) • x) := by rw [hzpow_mul]
        _ = σ ^ n • x := by rw [← mul_smul, ← zpow_add, add_comm, ← hsplit]
  have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) = d := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]
  rw [hcard]
  exact hd_iff m

omit [IsGalois ℚ K] in
private theorem finite_primesOver_under (H : Subgroup (K ≃ₐ[ℚ] K)) (p : HeightOneSpectrum (𝓞 ℚ)) :
    Set.Finite {𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) |
      𝔭.under (𝓞 ℚ) = p} := by
  have hfin : (p.asIdeal.primesOver (𝓞 (IntermediateField.fixedField H))).Finite :=
    Algebra.QuasiFinite.finite_primesOver p.asIdeal
  refine Set.Finite.of_finite_image (f := fun 𝔭 ↦ 𝔭.asIdeal) (hfin.subset ?_)
    HeightOneSpectrum.asIdeal_injective.injOn
  rintro _ ⟨𝔭, h𝔭, rfl⟩
  exact ⟨𝔭.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal h𝔭).symm⟩⟩

/-- Pointwise evaluation of `deletedAbelianWeight` at an unramified prime `𝔭` over `p ∉ S₀`,
attached to a coset representative `τ : G` with `𝔭 = (τ⁻¹ • Q) ∩ 𝓞 E`. -/
private theorem deletedAbelianWeight_apply_of_coset (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K)
    (τ : K ≃ₐ[ℚ] K) (𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)))
    (h𝔭 : 𝔭.asIdeal = (τ⁻¹ • (primeAbove K p).asIdeal).under
      (𝓞 (IntermediateField.fixedField H))) :
    ∃ hmem : τ⁻¹ * frobOf K p ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) * τ ∈ H,
      deletedAbelianWeight K H χ 𝔭.asIdeal =
        (χ ⟨τ⁻¹ * frobOf K p ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) * τ, hmem⟩ : ℂ) := by
  classical
  let E := IntermediateField.fixedField H
  let Q := (primeAbove K p).asIdeal
  let σ := frobOf K p
  have hσ : IsArithFrobAt (𝓞 ℚ) σ Q := isArithFrobAt_frobOf K p
  have hur_all : ∀ (R : Ideal (𝓞 K)) [R.IsPrime] [R.LiesOver p.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) R := by
    rwa [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hp
  have hQ_ur : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := hur_all Q
  let Q' : Ideal (𝓞 K) := τ⁻¹ • Q
  have hQ'_prime : Q'.IsPrime := inferInstance
  have hQ'_lies_p : Q'.LiesOver p.asIdeal := inferInstance
  have hQ'_ne : Q' ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q'
  have hQ'_ur : Algebra.IsUnramifiedAt (𝓞 ℚ) Q' := hur_all Q'
  have h𝔭_under_p : 𝔭.under (𝓞 ℚ) = p := by
    apply HeightOneSpectrum.ext
    rw [HeightOneSpectrum.under_asIdeal, h𝔭, Ideal.under_under]
    exact hQ'_lies_p.over.symm
  have h𝔭_not_bad : 𝔭 ∉ badPrimesOver K H := by
    rw [mem_badPrimesOver_iff, h𝔭_under_p]
    exact hp
  have hdel : deletedAbelianWeight K H χ 𝔭.asIdeal = abelianWeight K H χ 𝔭.asIdeal := by
    have hpt : Ideal.IsPrimeTo 𝔭.asIdeal (badPrimesOver K H : Set _) :=
      Ideal.isPrimeTo_asIdeal_iff.mpr (Finset.mem_coe.not.mpr h𝔭_not_bad)
    rw [deletedAbelianWeight, MultiplicativeIdealWeight.restrictAway_apply]
    simp only [hpt, ↓reduceIte]
  have hσ' : IsArithFrobAt (𝓞 ℚ) (τ⁻¹ * σ * τ) Q' :=
    (Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj Q hσ τ⁻¹ (τ⁻¹ * σ * τ)).mpr (by group)
  obtain ⟨τE, hτE⟩ := NumberField.exists_isArithFrobAt E Q' hQ'_ne
  have hres : τE.restrictScalars ℚ =
      (τ⁻¹ * σ * τ) ^ (Q'.under (𝓞 E)).inertiaDeg (𝓞 ℚ) :=
    NumberField.restrictScalars_eq_pow_inertiaDeg hσ' hτE
  have hpow_conj : (τ⁻¹ * σ * τ) ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) =
      τ⁻¹ * σ ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) * τ := by
    simpa [inv_inv] using (conj_pow (a := τ⁻¹) (b := σ) (i := 𝔭.asIdeal.inertiaDeg (𝓞 ℚ)))
  rw [← h𝔭, hpow_conj] at hres
  have hmem : τ⁻¹ * σ ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) * τ ∈ H := by
    rw [← hres]
    exact ((IntermediateField.subgroupEquivAlgEquiv H).symm τE).2
  have hEq_sub : (IntermediateField.subgroupEquivAlgEquiv H).symm τE =
      ⟨τ⁻¹ * σ ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) * τ, hmem⟩ := by
    apply Subtype.ext
    ext x
    change τE x = (τ⁻¹ * σ ^ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) * τ) x
    rw [← hres]
    rfl
  refine ⟨hmem, ?_⟩
  rw [hdel]
  by_cases hχ : χ = 1
  · subst hχ
    rw [abelianWeight_one, MultiplicativeIdealWeight.one_apply, ite_eq_right 𝔭.ne_bot]
    simp
  · have : IsAbelianGalois E (abelianSubfield K H χ) :=
      isAbelianGalois_abelianSubfield K H χ
    have hM_eq : abelianWeight K H χ 𝔭.asIdeal =
        (ClassFieldTheory.primitiveArtinCharacter E (abelianSubfield K H χ)
          (descendedChar K H χ)).character.toMultiplicativeIdealWeight 𝔭.asIdeal := by
      simp [abelianWeight, hχ]; rfl
    rw [hM_eq]
    have h𝔭_max : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    have hurM : ∀ (R : Ideal (𝓞 (abelianSubfield K H χ))) [R.IsPrime] [R.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 E) R := by
      intro R _ _
      have hR_ne : R ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot R
      have hR_max : R.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hR_ne inferInstance
      have hker : RingHom.ker (algebraMap (𝓞 (abelianSubfield K H χ)) (𝓞 K)) ≤ R := by
        intro x hx
        rw [RingHom.mem_ker] at hx
        have hx0 : x = 0 := FaithfulSMul.algebraMap_injective _ _ (hx.trans (map_zero _).symm)
        rw [hx0]
        exact R.zero_mem
      obtain ⟨QK, hQK_max, hQK_lies⟩ :=
        Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) R hker
      have hQK_prime : QK.IsPrime := hQK_max.isPrime
      have hQK_lies_R : QK.LiesOver R := ⟨hQK_lies.symm⟩
      have hQK_lies_𝔭 : QK.LiesOver 𝔭.asIdeal := Ideal.LiesOver.trans QK R 𝔭.asIdeal
      have hQK_lies_p : QK.LiesOver p.asIdeal := by
        have h𝔭_p : 𝔭.asIdeal.LiesOver p.asIdeal :=
          ⟨(congrArg HeightOneSpectrum.asIdeal h𝔭_under_p).symm⟩
        exact Ideal.LiesOver.trans QK 𝔭.asIdeal p.asIdeal
      have hQK_ur : Algebra.IsUnramifiedAt (𝓞 ℚ) QK := hur_all QK
      have hpart := isUnramifiedAt_tower_parts K (E := E) (M := abelianSubfield K H χ) QK
      have hRe : R.ramificationIdx (𝓞 E) = 1 := by
        rw [← hQK_lies]
        exact (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 E) (q := QK.under _)).mpr hpart.2.2
      exact (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 E) (q := R)).mp hRe
    rw [primitiveArtinCharacter_weight_apply_of_unramified (descendedChar K H χ) 𝔭.asIdeal hurM]
    have hQ'_lies_𝔭 : Q'.LiesOver 𝔭.asIdeal := ⟨h𝔭⟩
    have hQM_lies_𝔭 : (Q'.under (𝓞 (abelianSubfield K H χ))).LiesOver 𝔭.asIdeal :=
      ⟨by rw [Ideal.under_under]; exact h𝔭⟩
    have hτM : IsArithFrobAt (𝓞 E)
        (AlgEquiv.restrictNormalHom (abelianSubfield K H χ) τE)
        (Q'.under (𝓞 (abelianSubfield K H χ))) :=
      IsArithFrobAt.restrictNormal hτE
    have hart := NumberField.artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hurM
      (Q'.under (𝓞 (abelianSubfield K H χ))) _ hτM
    let a := (artinSymbol (L := abelianSubfield K H χ) 𝔭.asIdeal hurM).out
    have hconj : IsConj a (AlgEquiv.restrictNormalHom (abelianSubfield K H χ) τE) := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj]
      exact (Quotient.out_eq (artinSymbol (L := abelianSubfield K H χ) 𝔭.asIdeal hurM)).trans hart
    obtain ⟨c, hc⟩ := hconj
    have hval : descendedChar K H χ a =
        descendedChar K H χ (AlgEquiv.restrictNormalHom (abelianSubfield K H χ) τE) := by
      have hmap : descendedChar K H χ c * descendedChar K H χ a =
          descendedChar K H χ (AlgEquiv.restrictNormalHom (abelianSubfield K H χ) τE) *
            descendedChar K H χ c := by
        simpa only [map_mul] using congrArg (descendedChar K H χ) hc.eq
      exact mul_right_cancel (by rw [mul_comm, hmap])
    rw [hval, descendedChar_restrictNormalHom, galChar, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hEq_sub]

/-- At an unramified rational prime `p ∉ S₀`, the sum of prime-power log terms over primes `𝔭 | p`
of `𝓞 (K^H)` equals the induced-character prime-power log sum at `p`. -/
private theorem local_orbit_prime_pow_sum (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) // 𝔭.under (𝓞 ℚ) = p},
        ∑' k : ℕ, (deletedAbelianWeight K H χ 𝔭.1.asIdeal /
          (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1)) =
      ∑' m : ℕ, Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (frobOf K p ^ (m + 1)) /
        ((Ideal.absNorm p.asIdeal : ℂ) ^ s) ^ (m + 1) / ((m : ℂ) + 1) := by
  classical
  let E := IntermediateField.fixedField H
  let G := K ≃ₐ[ℚ] K
  let Q := (primeAbove K p).asIdeal
  let σ := frobOf K p
  have hσ : IsArithFrobAt (𝓞 ℚ) σ Q := isArithFrobAt_frobOf K p
  have hur_all : ∀ (R : Ideal (𝓞 K)) [R.IsPrime] [R.LiesOver p.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) R := by
    rwa [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hp
  have hQ_ur : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := hur_all Q
  have hD_eq : Subgroup.zpowers σ = MulAction.stabilizer G Q :=
    Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q hσ
  have hQ_max : Q.IsMaximal := (primeAbove K p).isMaximal
  let _ : Fintype {𝔭 : HeightOneSpectrum (𝓞 E) // 𝔭.under (𝓞 ℚ) = p} :=
    (finite_primesOver_under K H p).fintype
  rw [tsum_fintype]
  have hNp_gt1 : (1 : ℝ) < ‖(Ideal.absNorm p.asIdeal : ℂ) ^ s‖ :=
    p.one_lt_norm_absNorm_cpow (zero_lt_one.trans hs)
  let r : ℂ := ((Ideal.absNorm p.asIdeal : ℂ) ^ s)⁻¹
  have hr_lt : ‖r‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hNp_gt1
  have hsum_r : Summable (fun m : ℕ ↦ ‖r‖ ^ (m + 1)) :=
    (summable_geometric_of_lt_one (norm_nonneg r) hr_lt).comp_injective Nat.succ_injective
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Fintype (orbitRel.Quotient (MulAction.stabilizer G Q) (G ⧸ H)) := Fintype.ofFinite _
  let e_primes : p.asIdeal.primesOver (𝓞 E) ≃
      {𝔭 : HeightOneSpectrum (𝓞 E) // 𝔭.under (𝓞 ℚ) = p} :=
    { toFun := fun q ↦ ⟨⟨q.1, q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.1⟩,
        HeightOneSpectrum.ext q.2.2.over.symm⟩
      invFun := fun 𝔭 ↦ ⟨𝔭.1.asIdeal, 𝔭.1.isPrime,
        ⟨(congrArg HeightOneSpectrum.asIdeal 𝔭.2).symm⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (HeightOneSpectrum.ext rfl) }
  let e_orb : orbitRel.Quotient (MulAction.stabilizer G Q) (G ⧸ H) ≃
      {𝔭 : HeightOneSpectrum (𝓞 E) // 𝔭.under (𝓞 ℚ) = p} :=
    (Ideal.orbitQuotientEquivPrimesOver p.asIdeal Q H (𝓞 E)).trans e_primes
  have horb_sum : ∀ ω : orbitRel.Quotient (MulAction.stabilizer G Q) (G ⧸ H),
      (∑' k : ℕ, (deletedAbelianWeight K H χ (e_orb ω).1.asIdeal /
          (Ideal.absNorm (e_orb ω).1.asIdeal : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1)) =
        ∑' m : ℕ, (∑ x : G ⧸ H with Quotient.mk'' x = ω,
          Function.indTerm (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out x)) *
          r ^ (m + 1) / ((m : ℂ) + 1) := by
    intro ω
    let 𝔭 := (e_orb ω).1
    have h𝔭p : 𝔭.under (𝓞 ℚ) = p := (e_orb ω).2
    let f : ℕ := 𝔭.asIdeal.inertiaDeg (𝓞 ℚ)
    have hf_pos : 0 < f := Ideal.inertiaDeg_pos 𝔭.asIdeal (𝓞 ℚ)
    have h𝔭_lies : 𝔭.asIdeal.LiesOver p.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal h𝔭p).symm⟩
    have hN𝔭 : Ideal.absNorm 𝔭.asIdeal = Ideal.absNorm p.asIdeal ^ f :=
      (Ideal.absNorm_pow_inertiaDeg p.asIdeal 𝔭.asIdeal).symm
    have hx_props : ∀ x : G ⧸ H, Quotient.mk'' x = ω →
        𝔭.asIdeal = ((Quotient.out x)⁻¹ • Q).under (𝓞 E) ∧
        Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) = f := by
      intro x hx
      have hmk : e_orb (Quotient.mk'' x) = ⟨𝔭, h𝔭p⟩ := by rw [hx]
      have hideal : 𝔭.asIdeal = ((Quotient.out x)⁻¹ • Q).under (𝓞 E) := by
        have h1 : (Ideal.primesOverOfCoset p.asIdeal Q H (𝓞 E) x).1 = 𝔭.asIdeal := by
          simpa only [e_orb, e_primes, Equiv.trans_apply, Equiv.coe_fn_mk,
            Ideal.orbitQuotientEquivPrimesOver_mk] using congrArg (fun z ↦ z.1.asIdeal) hmk
        rw [← QuotientGroup.out_eq' x, Ideal.coe_primesOverOfCoset_mk] at h1
        exact h1.symm
      have hQ'x_prime : ((Quotient.out x)⁻¹ • Q).IsPrime := inferInstance
      have hQ'x_lies : ((Quotient.out x)⁻¹ • Q).LiesOver p.asIdeal := inferInstance
      have hQ'x_ur : Algebra.IsUnramifiedAt (𝓞 ℚ) ((Quotient.out x)⁻¹ • Q) := hur_all _
      have he_one : 𝔭.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
        have hpart := isUnramifiedAt_tower_parts K (E := E) (M := E) ((Quotient.out x)⁻¹ • Q)
        simpa [← hideal] using hpart.1
      have hcard_D : Nat.card (MulAction.orbit (MulAction.stabilizer G Q) x) = f := by
        have hc := Ideal.card_orbit_stabilizer_coset p.asIdeal Q H (𝓞 E) x
        have h1 : (Ideal.primesOverOfCoset p.asIdeal Q H (𝓞 E) x).1 = 𝔭.asIdeal := by
          rw [← QuotientGroup.out_eq' x, Ideal.coe_primesOverOfCoset_mk, ← hideal]
        rw [h1, he_one, one_mul] at hc
        exact hc
      have horb_eq : MulAction.orbit (Subgroup.zpowers σ) x =
          MulAction.orbit (MulAction.stabilizer G Q) x := by
        ext y
        simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, Subtype.exists, hD_eq]
        rfl
      exact ⟨hideal, by rw [horb_eq, hcard_D]⟩
    have hfib_card : (Finset.univ.filter fun x : G ⧸ H ↦ Quotient.mk'' x = ω).card = f := by
      obtain ⟨x₀, rfl⟩ := Quotient.exists_rep ω
      have hset : (Finset.univ.filter fun x : G ⧸ H ↦
          (Quotient.mk'' x : orbitRel.Quotient (MulAction.stabilizer G Q) (G ⧸ H)) =
            Quotient.mk'' x₀ : Set (G ⧸ H)) =
          MulAction.orbit (Subgroup.zpowers σ) x₀ := by
        ext y
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          Quotient.eq'', orbitRel_apply, MulAction.mem_orbit_iff, Subgroup.smul_def,
          Subtype.exists, hD_eq]
        rfl
      rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]
      exact (hx_props x₀ rfl).2
    have hfib_eval : ∀ m : ℕ,
        (∑ x : G ⧸ H with Quotient.mk'' x = ω,
          Function.indTerm (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out x)) =
        if f ∣ m + 1 then
          (f : ℂ) * deletedAbelianWeight K H χ 𝔭.asIdeal ^ ((m + 1) / f)
        else 0 := by
      intro m
      have hterm : ∀ x : G ⧸ H, Quotient.mk'' x = ω →
          Function.indTerm (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out x) =
            if f ∣ m + 1 then deletedAbelianWeight K H χ 𝔭.asIdeal ^ ((m + 1) / f) else 0 := by
        intro x hx
        obtain ⟨hideal, hcard⟩ := hx_props x hx
        let τ : G := Quotient.out x
        have hx_eq : (τ : G ⧸ H) = x := QuotientGroup.out_eq' x
        by_cases hdvd : f ∣ m + 1
        · simp only [hdvd, ↓reduceIte]
          obtain ⟨hmem, hw⟩ := deletedAbelianWeight_apply_of_coset K H χ p hp τ 𝔭 hideal
          let k := (m + 1) / f
          have hm_eq : m + 1 = f * k := (Nat.mul_div_cancel' hdvd).symm
          have hconj_pow : τ⁻¹ * σ ^ (m + 1) * τ = (τ⁻¹ * σ ^ f * τ) ^ k := by
            rw [hm_eq, pow_mul]
            simpa [inv_inv] using (conj_pow (a := τ⁻¹) (b := σ ^ f) (i := k)).symm
          have hmem_m : τ⁻¹ * σ ^ (m + 1) * τ ∈ H := by
            rw [hconj_pow]; exact H.pow_mem hmem k
          rw [Function.indTerm_apply, dite_eq_left hmem_m, hw]
          have hsub_eq : (⟨τ⁻¹ * σ ^ (m + 1) * τ, hmem_m⟩ : H) =
              ⟨τ⁻¹ * σ ^ f * τ, hmem⟩ ^ k :=
            Subtype.ext (by simpa [SubmonoidClass.coe_pow] using hconj_pow)
          rw [hsub_eq, map_pow, Units.val_pow_eq_pow_val]
        · simp only [hdvd, ↓reduceIte]
          refine Function.indTerm_eq_zero_of_smul_mk_ne _ fun hfix ↦ hdvd ?_
          rw [hx_eq] at hfix
          rwa [← hcard, ← zpow_smul_eq_iff_card_orbit_dvd]
      rw [Finset.sum_congr rfl fun x hx ↦ hterm x (Finset.mem_filter.mp hx).2,
        Finset.sum_const, hfib_card, nsmul_eq_mul]
      split_ifs <;> simp
    simp_rw [hfib_eval]
    have hterm_rhs : ∀ m : ℕ,
        (if f ∣ m + 1 then (f : ℂ) * deletedAbelianWeight K H χ 𝔭.asIdeal ^ ((m + 1) / f)
          else 0) * r ^ (m + 1) / ((m : ℂ) + 1) =
        if f ∣ m + 1 then
          (deletedAbelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) ^
            ((m + 1) / f) / ((((m + 1) / f : ℕ) : ℂ))
        else 0 := by
      intro m
      split_ifs with hdvd
      · set k := (m + 1) / f
        have hm_eq : m + 1 = f * k := (Nat.mul_div_cancel' hdvd).symm
        have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
        have hm_cast : (m : ℂ) + 1 = (f : ℂ) * (k : ℂ) := by exact_mod_cast hm_eq
        have hNp_pos : (0 : ℝ) < Ideal.absNorm p.asIdeal :=
          Nat.cast_pos.mpr (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm p))
        have hcp : ((Ideal.absNorm p.asIdeal : ℂ) ^ f) ^ s =
            ((Ideal.absNorm p.asIdeal : ℂ) ^ s) ^ f := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hNp_pos f).ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hNp_pos.ne'),
            ← Complex.ofReal_log (pow_pos hNp_pos f).le, ← Complex.ofReal_log hNp_pos.le,
            Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
          congr 1; ring
        have hr_pow : r ^ (m + 1) = (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹) ^ k := by
          rw [hm_eq, pow_mul]; congr 1; rw [hN𝔭, Nat.cast_pow, hcp, inv_pow]
        rw [hr_pow, hm_cast, div_pow, div_eq_mul_inv (deletedAbelianWeight K H χ 𝔭.asIdeal ^ k),
          ← inv_pow]
        field_simp [hf_ne]
      · simp
    simp_rw [hterm_rhs]
    let g : ℕ → ℕ := fun k ↦ f * (k + 1) - 1
    have hg_inj : Function.Injective g := by
      intro a b hab
      dsimp only [g] at hab
      have ha : 1 ≤ f * (a + 1) := Nat.mul_pos hf_pos (Nat.succ_pos a)
      have hb : 1 ≤ f * (b + 1) := Nat.mul_pos hf_pos (Nat.succ_pos b)
      have hab' : f * (a + 1) = f * (b + 1) := by omega
      exact Nat.add_right_cancel (Nat.mul_left_cancel hf_pos hab')
    have hsupp : ∀ m : ℕ, m ∉ Set.range g →
        (if f ∣ m + 1 then
          (deletedAbelianWeight K H χ 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) ^
            ((m + 1) / f) / ((((m + 1) / f : ℕ) : ℂ))
        else 0) = 0 := by
      intro m hm
      have hndvd : ¬f ∣ m + 1 := by
        rintro ⟨k, hk⟩
        have hk_pos : 0 < k := by rcases k with _ | k <;> [simp at hk; exact Nat.succ_pos k]
        refine hm ⟨k - 1, ?_⟩
        change f * (k - 1 + 1) - 1 = m
        rw [Nat.sub_add_cancel hk_pos, ← hk]; omega
      simp only [hndvd, ↓reduceIte]
    symm
    rw [← hg_inj.tsum_eq fun m hm ↦ by by_contra hnot; exact hm (hsupp m hnot)]
    refine tsum_congr fun k ↦ ?_
    have hg_succ : g k + 1 = f * (k + 1) := by
      have hpos : 1 ≤ f * (k + 1) := Nat.mul_pos hf_pos (Nat.succ_pos k)
      change f * (k + 1) - 1 + 1 = f * (k + 1); omega
    rw [hg_succ]
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hf_pos]
    push_cast; rfl
  have hsum_orb : ∀ ω : orbitRel.Quotient (MulAction.stabilizer G Q) (G ⧸ H),
      Summable (fun m : ℕ ↦ (∑ x : G ⧸ H with Quotient.mk'' x = ω,
        Function.indTerm (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out x)) *
        r ^ (m + 1) / ((m : ℂ) + 1)) := by
    intro ω
    refine Summable.of_norm_bounded (hsum_r.mul_left (Fintype.card (G ⧸ H) : ℝ)) fun m ↦ ?_
    rw [norm_div, norm_mul, norm_pow]
    have hden : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      have hcast : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
    have hcoeff : ‖∑ x : G ⧸ H with Quotient.mk'' x = ω,
        Function.indTerm (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out x)‖ ≤
        (Fintype.card (G ⧸ H) : ℝ) := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans ?_)
      · rw [Function.indTerm_apply]
        split_ifs with hmem
        · exact (norm_char_eq_one H χ ⟨_, hmem⟩).le
        · simp
      · exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le_one).trans (by simp)
    exact (div_le_self (by positivity) hden).trans (by gcongr)
  rw [← Fintype.sum_equiv e_orb _ _ (fun _ ↦ rfl)]
  simp_rw [horb_sum]
  rw [← Summable.tsum_finsetSum fun ω _ ↦ hsum_orb ω]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.sum_div, ← Finset.sum_mul]
  have hpart : (∑ ω : orbitRel.Quotient (MulAction.stabilizer G Q) (G ⧸ H),
      ∑ x : G ⧸ H with Quotient.mk'' x = ω,
        Function.indTerm (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out x)) =
      Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (σ ^ (m + 1)) := by
    rw [Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      Subgroup.indClassFun_apply]
    convert Finset.sum_congr rfl fun t _ ↦
      Function.indTerm_apply (fun h : H ↦ (χ h : ℂ)) (σ ^ (m + 1)) (Quotient.out t)
  rw [hpart, inv_pow, ← div_eq_mul_inv]

/-- Single rational prime-power logarithm term at `(p, m)` for a class function `f : G → ℂ`. -/
private def rationalPrimePowTerm (f : (K ≃ₐ[ℚ] K) → ℂ) (s : ℂ)
    (pm : HeightOneSpectrum (𝓞 ℚ) × ℕ) : ℂ := by
  classical
  exact if pm.1 ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K then 0
  else f (frobOf K pm.1 ^ (pm.2 + 1)) /
    ((Ideal.absNorm pm.1.asIdeal : ℂ) ^ s) ^ (pm.2 + 1) / ((pm.2 : ℂ) + 1)

/-- Global prime-power logarithm sum over rational primes `p ∉ S₀` and exponents `m : ℕ`. -/
private def rationalPrimePowSum (f : (K ≃ₐ[ℚ] K) → ℂ) (s : ℂ) : ℂ :=
  ∑' pm : HeightOneSpectrum (𝓞 ℚ) × ℕ, rationalPrimePowTerm K f s pm

private theorem summable_rationalPrimePowTerm (f : (K ≃ₐ[ℚ] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (rationalPrimePowTerm K f s) := by
  classical
  let _ : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun g : K ≃ₐ[ℚ] K ↦ ‖f g‖)
  have hf_le : ∀ g : K ≃ₐ[ℚ] K, ‖f g‖ ≤ M :=
    fun g ↦ Finset.le_sup' (fun g ↦ ‖f g‖) (Finset.mem_univ g)
  have h1sum : Summable
      (idealTerm ℚ (1 : MultiplicativeIdealWeight ℚ).toIdealArithmeticFunction s) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact summable_idealTerm_one_iff.mpr hs
  have hr_sum := (1 : MultiplicativeIdealWeight ℚ).summable_div_of_summable_idealTerm h1sum
  have hr_lt := (1 : MultiplicativeIdealWeight ℚ).norm_div_lt_one_of_summable_idealTerm h1sum
  have hbase : Summable (fun pm : HeightOneSpectrum (𝓞 ℚ) × ℕ ↦
      ‖((1 : MultiplicativeIdealWeight ℚ) pm.1.asIdeal /
          (Ideal.absNorm pm.1.asIdeal : ℂ) ^ s) ^ (pm.2 + 1) / ((pm.2 : ℂ) + 1)‖) :=
    (summable_taylorSeries_neg_log hr_sum hr_lt).norm
  refine Summable.of_norm_bounded (hbase.mul_left M) fun pm ↦ ?_
  dsimp only [rationalPrimePowTerm]
  split_ifs
  · rw [norm_zero]
    exact mul_nonneg ((norm_nonneg (f 1)).trans (hf_le 1)) (norm_nonneg _)
  · have h1p : (1 : MultiplicativeIdealWeight ℚ) pm.1.asIdeal = 1 := by
      rw [MultiplicativeIdealWeight.one_apply, ite_eq_right pm.1.ne_bot]
    rw [h1p, one_div, inv_pow, norm_div, norm_div, norm_div, norm_inv, norm_pow,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    gcongr
    exact hf_le _

omit [IsGalois ℚ K] in
private theorem tsum_fiberwise_under (H : Subgroup (K ≃ₐ[ℚ] K))
    (f : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) → ℂ) (hf : Summable f) :
    (∑' p : HeightOneSpectrum (𝓞 ℚ),
        ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) //
          𝔭.under (𝓞 ℚ) = p}, f 𝔭.1) =
      ∑' 𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)), f 𝔭 := by
  have h := (hf.hasSum.tsum_fiberwise (fun 𝔭 :
    HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) ↦ 𝔭.under (𝓞 ℚ))).tsum_eq
  exact (tsum_congr fun p ↦ Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl) _).trans h

private theorem rationalPrimePowSum_eq_tsum_prime_pow (H : Subgroup (K ≃ₐ[ℚ] K))
    (χ : H →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    rationalPrimePowSum K (Subgroup.indClassFun H (fun h ↦ (χ h : ℂ))) s =
      ∑' pe : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) × ℕ,
        (deletedAbelianWeight K H χ pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1) := by
  have hsum_w := summable_idealTerm_deletedAbelianWeight K H χ hs
  have hE_sum := summable_taylorSeries_neg_log
    ((deletedAbelianWeight K H χ).summable_div_of_summable_idealTerm hsum_w)
    ((deletedAbelianWeight K H χ).norm_div_lt_one_of_summable_idealTerm hsum_w)
  have hQ_sum := summable_rationalPrimePowTerm K
    (Subgroup.indClassFun H (fun h ↦ (χ h : ℂ))) hs
  refine hQ_sum.tsum_prod.trans ((tsum_congr fun p ↦ ?_).trans
    ((tsum_fiberwise_under K H _ hE_sum.prod).trans hE_sum.tsum_prod.symm))
  by_cases hp : p ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K
  · have hL : ∀ m : ℕ, rationalPrimePowTerm K
        (Subgroup.indClassFun H (fun h ↦ (χ h : ℂ))) s (p, m) = 0 :=
      fun m ↦ by dsimp only [rationalPrimePowTerm]; exact ite_eq_left hp
    have hR : ∀ 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)) //
          𝔭.under (𝓞 ℚ) = p},
        (∑' k : ℕ, (deletedAbelianWeight K H χ 𝔭.1.asIdeal /
          (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1)) = 0 := by
      intro 𝔭
      have hbad : 𝔭.1 ∈ badPrimesOver K H := (mem_badPrimesOver_iff K H 𝔭.1).mpr (𝔭.2.symm ▸ hp)
      have hnot : ¬Ideal.IsPrimeTo 𝔭.1.asIdeal (badPrimesOver K H : Set _) :=
        mt Ideal.isPrimeTo_asIdeal_iff.mp (not_not.mpr (Finset.mem_coe.mpr hbad))
      have hw0 : deletedAbelianWeight K H χ 𝔭.1.asIdeal = 0 := by
        rw [deletedAbelianWeight, MultiplicativeIdealWeight.restrictAway_apply, ite_eq_right hnot]
      simp only [hw0, zero_div, zero_pow (Nat.succ_ne_zero _), tsum_zero]
    simp only [hL, hR, tsum_zero]
  · have hL : (fun m : ℕ ↦ rationalPrimePowTerm K
        (Subgroup.indClassFun H (fun h ↦ (χ h : ℂ))) s (p, m)) =
        fun m : ℕ ↦ Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (frobOf K p ^ (m + 1)) /
          ((Ideal.absNorm p.asIdeal : ℂ) ^ s) ^ (m + 1) / ((m : ℂ) + 1) :=
      funext fun m ↦ by dsimp only [rationalPrimePowTerm]; exact ite_eq_right hp
    rw [hL]
    exact (local_orbit_prime_pow_sum K H χ p hp hs).symm

/-- **Exponential identity**: on `{s | 1 < s.re}`, `deletedAbelianL K H χ s` is the exponential of
the rational prime-power sum of `Subgroup.indClassFun H χ`. -/
private theorem exp_rationalPrimePowSum_eq_deletedAbelianL (H : Subgroup (K ≃ₐ[ℚ] K))
    (χ : H →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (rationalPrimePowSum K (Subgroup.indClassFun H (fun h ↦ (χ h : ℂ))) s) =
      deletedAbelianL K H χ s := by
  rw [rationalPrimePowSum_eq_tsum_prime_pow K H χ hs, deletedAbelianL_eq_LSeries K H χ hs]
  exact (deletedAbelianWeight K H χ).exp_tsum_prime_pow_eq_LSeries
    (summable_idealTerm_deletedAbelianWeight K H χ hs)

end LocalOrbitIdentity

/-! ### Part 4: Vanishing Order `abelianOrder`, Conjugation Invariance, and Linear Relations -/

section VanishingOrders

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

private theorem meromorphicOrderAt_clearedDeletedAbelianL_eq (H : Subgroup (K ≃ₐ[ℚ] K))
    (χ : H →* ℂˣ) {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β) (hβ_hi : β < 1) :
    meromorphicOrderAt (clearedDeletedAbelianL K H χ) (β : ℂ) =
      meromorphicOrderAt (abelianLFunction K H χ) (β : ℂ) := by
  have hβ_u : 1 - 1 / (Module.finrank ℚ K : ℝ) < (β : ℂ).re := by simpa using hβ_lo
  have hβ_pos : 0 < (β : ℂ).re := (zero_le_one_sub_inv_finrank K).trans_lt hβ_u
  have hβ_ne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ_hi.ne (Complex.ofReal_injective (by simpa using h))
  have hopen : IsOpen {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : clearedDeletedAbelianL K H χ =ᶠ[𝓝 (β : ℂ)]
      ((fun s : ℂ ↦ poleFactor K H χ s * badEulerProduct K H χ s) *
        abelianLFunction K H χ) := by
    filter_upwards [hopen.mem_nhds ⟨hβ_u, hβ_ne1⟩] with s hs
    rw [clearedDeletedAbelianL_eq_of_ne_one K H χ hs.1 hs.2, deletedAbelianL, Pi.mul_apply]
    ring
  have hana_fac : AnalyticAt ℂ
      (fun s : ℂ ↦ poleFactor K H χ s * badEulerProduct K H χ s) (β : ℂ) := by
    have h1 : AnalyticAt ℂ (poleFactor K H χ) (β : ℂ) := by
      by_cases hχ : χ = 1
      · subst hχ
        have heq : poleFactor K H 1 = fun s : ℂ ↦ s - 1 := funext (poleFactor_one K H)
        rw [heq]
        exact analyticAt_id.sub analyticAt_const
      · have heq : poleFactor K H χ = fun _ : ℂ ↦ (1 : ℂ) :=
          funext (poleFactor_of_ne_one K H hχ)
        rw [heq]
        exact analyticAt_const
    exact h1.mul ((differentiableOn_badEulerProduct K H χ).analyticAt
      (isOpen_univ.mem_nhds trivial))
  have hfac_ne : poleFactor K H χ (β : ℂ) * badEulerProduct K H χ (β : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (badEulerProduct_ne_zero K H χ hβ_pos)
    by_cases hχ : χ = 1
    · subst hχ; rw [poleFactor_one]; exact sub_ne_zero.mpr hβ_ne1
    · rw [poleFactor_of_ne_one K H hχ]; exact one_ne_zero
  rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero hana_fac hfac_ne]

private theorem meromorphicOrderAt_clearedDeletedAbelianL_ne_top (H : Subgroup (K ≃ₐ[ℚ] K))
    (χ : H →* ℂˣ) {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β) :
    meromorphicOrderAt (clearedDeletedAbelianL K H χ) (β : ℂ) ≠ ⊤ := by
  intro htop
  have hopen : IsOpen {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hana : AnalyticOnNhd ℂ (clearedDeletedAbelianL K H χ)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    (differentiableOn_clearedDeletedAbelianL K H χ).analyticOnNhd hopen
  have hev0 : clearedDeletedAbelianL K H χ =ᶠ[𝓝 (β : ℂ)] 0 := by
    have hanaβ := hana (β : ℂ) (by simpa using hβ_lo)
    rw [hanaβ.meromorphicOrderAt_eq, ENat.map_eq_top_iff] at htop
    exact analyticOrderAt_eq_top.mp htop
  have h0_at2 : clearedDeletedAbelianL K H χ 2 = 0 :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn (by simpa using hβ_lo) hev0
      (two_mem_halfPlane K)
  exact clearedDeletedAbelianL_ne_zero_of_one_lt_re K H χ (by norm_num) h0_at2

/-- The nonnegative integer vanishing order of `abelianLFunction K H χ` at `(β : ℂ)` (for
`1 - 1 / [K : ℚ] < β < 1`). -/
public def abelianOrder (β : ℝ) (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) : ℕ :=
  (analyticOrderAt (clearedDeletedAbelianL K H χ) (β : ℂ)).toNat

/-- For `1 - 1 / [K : ℚ] < β < 1`, the meromorphic order of `abelianLFunction K H χ` at `β`
equals `(abelianOrder K β H χ : ℤ)`. -/
public theorem meromorphicOrderAt_abelianLFunction_eq_abelianOrder
    {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β) (hβ_hi : β < 1)
    (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    meromorphicOrderAt (abelianLFunction K H χ) (β : ℂ) = (abelianOrder K β H χ : ℤ) := by
  have hopen : IsOpen {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hanaβ : AnalyticAt ℂ (clearedDeletedAbelianL K H χ) (β : ℂ) :=
    (differentiableOn_clearedDeletedAbelianL K H χ).analyticAt
      (hopen.mem_nhds (by simpa using hβ_lo))
  have hne : meromorphicOrderAt (clearedDeletedAbelianL K H χ) (β : ℂ) ≠ ⊤ :=
    meromorphicOrderAt_clearedDeletedAbelianL_ne_top K H χ hβ_lo
  rw [← meromorphicOrderAt_clearedDeletedAbelianL_eq K H χ hβ_lo hβ_hi]
  rw [hanaβ.meromorphicOrderAt_eq] at hne ⊢
  have hne' : analyticOrderAt (clearedDeletedAbelianL K H χ) (β : ℂ) ≠ ⊤ := by
    simpa [ENat.map_eq_top_iff] using hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne'
  rw [abelianOrder, ← hn]; rfl

private theorem meromorphicOrderAt_clearedDeletedAbelianL_eq_abelianOrder
    {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β) (hβ_hi : β < 1)
    (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    meromorphicOrderAt (clearedDeletedAbelianL K H χ) (β : ℂ) = (abelianOrder K β H χ : ℤ) := by
  rw [meromorphicOrderAt_clearedDeletedAbelianL_eq K H χ hβ_lo hβ_hi,
    meromorphicOrderAt_abelianLFunction_eq_abelianOrder K hβ_lo hβ_hi H χ]

/-- **Conjugation symmetry of `abelianOrder`**: replacing `χ` by `χ⁻¹` preserves the vanishing
order at any real `β ∈ (1 - 1 / [K : ℚ], 1)`. -/
public theorem abelianOrder_inv {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β)
    (hβ_hi : β < 1) (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂˣ) :
    abelianOrder K β H χ⁻¹ = abelianOrder K β H χ := by
  classical
  let U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have h1 : AnalyticOnNhd ℂ (clearedDeletedAbelianL K H χ⁻¹) U :=
    (differentiableOn_clearedDeletedAbelianL K H χ⁻¹).analyticOnNhd hopen
  have h2 : AnalyticOnNhd ℂ (conj ∘ clearedDeletedAbelianL K H χ ∘ conj) U := by
    intro z hz
    have hz' : conj z ∈ U := by simpa [U] using hz
    exact analyticAt_conj_conj_iff.mpr
      ((differentiableOn_clearedDeletedAbelianL K H χ).analyticAt (hopen.mem_nhds hz'))
  have hw_star : ∀ I : Ideal (𝓞 (IntermediateField.fixedField H)),
      deletedAbelianWeight K H χ⁻¹ I = star (deletedAbelianWeight K H χ I) := by
    have hprime : ∀ 𝔭 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H)),
        deletedAbelianWeight K H χ⁻¹ 𝔭.asIdeal =
          star (deletedAbelianWeight K H χ 𝔭.asIdeal) := by
      intro 𝔭
      by_cases hbad : 𝔭 ∈ badPrimesOver K H
      · have hnot : ¬Ideal.IsPrimeTo 𝔭.asIdeal (badPrimesOver K H : Set _) :=
          mt Ideal.isPrimeTo_asIdeal_iff.mp (not_not.mpr (Finset.mem_coe.mpr hbad))
        have h0 : ∀ ψ : H →* ℂˣ, deletedAbelianWeight K H ψ 𝔭.asIdeal = 0 := fun ψ ↦ by
          rw [deletedAbelianWeight, MultiplicativeIdealWeight.restrictAway_apply]
          simp only [hnot, ↓reduceIte]
        rw [h0 χ⁻¹, h0 χ, star_zero]
      · let p : HeightOneSpectrum (𝓞 ℚ) := 𝔭.under (𝓞 ℚ)
        have hp : p ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K :=
          (mem_badPrimesOver_iff K H 𝔭).not.mp hbad
        have h𝔭_lies : 𝔭.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
        obtain ⟨x, hx⟩ := Ideal.primesOverOfCoset_surjective p.asIdeal (primeAbove K p).asIdeal
          H (𝓞 (IntermediateField.fixedField H)) ⟨𝔭.asIdeal, 𝔭.isPrime, h𝔭_lies⟩
        let τ : K ≃ₐ[ℚ] K := Quotient.out x
        have hideal : 𝔭.asIdeal = (τ⁻¹ • (primeAbove K p).asIdeal).under
            (𝓞 (IntermediateField.fixedField H)) := by
          have h1 := congrArg Subtype.val hx
          rw [← QuotientGroup.out_eq' x, Ideal.coe_primesOverOfCoset_mk] at h1
          exact h1.symm
        obtain ⟨hmem1, hw1⟩ := deletedAbelianWeight_apply_of_coset K H χ⁻¹ p hp τ 𝔭 hideal
        obtain ⟨_, hw2⟩ := deletedAbelianWeight_apply_of_coset K H χ p hp τ 𝔭 hideal
        rw [hw1, hw2, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Complex.star_def,
          ← Complex.inv_eq_conj (norm_char_eq_one H χ ⟨_, hmem1⟩)]
    intro I
    have hmul : deletedAbelianWeight K H χ⁻¹ = (deletedAbelianWeight K H χ).conj :=
      MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ by
        rw [MultiplicativeIdealWeight.conj_apply]; exact hprime 𝔭
    simpa [MultiplicativeIdealWeight.conj_apply] using
      congrArg (fun w : MultiplicativeIdealWeight _ ↦ w I) hmul
  have hev : clearedDeletedAbelianL K H χ⁻¹ =ᶠ[𝓝 (2 : ℂ)]
      (conj ∘ clearedDeletedAbelianL K H χ ∘ conj) := by
    have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    have hs_u : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re := by
      have hpos : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) :=
        one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
      linarith
    have hs_u' : 1 - 1 / (Module.finrank ℚ K : ℝ) < (conj s).re := by simpa using hs_u
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hs1' : conj s ≠ 1 := fun h ↦ hs1 (by simpa using congrArg conj h)
    simp only [Function.comp_apply]
    rw [clearedDeletedAbelianL_eq_of_ne_one K H χ⁻¹ hs_u hs1,
      clearedDeletedAbelianL_eq_of_ne_one K H χ hs_u' hs1',
      deletedAbelianL_eq_LSeries K H χ⁻¹ hs,
      deletedAbelianL_eq_LSeries K H χ (by simpa using hs), map_mul]
    congr 1
    · by_cases hχ : χ = 1
      · subst hχ
        rw [show (1 : H →* ℂˣ)⁻¹ = 1 from MonoidHom.ext fun _ ↦ inv_one,
          poleFactor_one, poleFactor_one]; simp
      · have hχ' : χ⁻¹ ≠ 1 :=
          fun h ↦ hχ (MonoidHom.ext fun x ↦ inv_eq_one.mp (DFunLike.congr_fun h x))
        rw [poleFactor_of_ne_one K H hχ', poleFactor_of_ne_one K H hχ, map_one]
    · have hnc (n : ℕ) : normCoeff (IntermediateField.fixedField H)
          (deletedAbelianWeight K H χ⁻¹).toIdealArithmeticFunction n =
          star (normCoeff (IntermediateField.fixedField H)
            (deletedAbelianWeight K H χ).toIdealArithmeticFunction n) := by
        rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber, star_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        simpa [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply] using hw_star I.1
      rw [LSeries_congr (fun {n} _ ↦ hnc n) s, ← Complex.star_def, ← LSeries.LSeries_star,
        Complex.star_def]
      congr 1; exact (Complex.conj_conj s).symm
  have heqU : Set.EqOn (clearedDeletedAbelianL K H χ⁻¹)
      (conj ∘ clearedDeletedAbelianL K H χ ∘ conj) U :=
    h1.eqOn_of_preconnected_of_eventuallyEq h2 hconn (two_mem_halfPlane K) hev
  have hβ_mem : (β : ℂ) ∈ U := by simpa [U] using hβ_lo
  have hord := meromorphicOrderAt_congr
    ((heqU.eventuallyEq_of_mem (hopen.mem_nhds hβ_mem)).filter_mono nhdsWithin_le_nhds)
  rw [TauCeti.meromorphicOrderAt_conj_conj, Complex.conj_ofReal,
    meromorphicOrderAt_clearedDeletedAbelianL_eq_abelianOrder K hβ_lo hβ_hi H χ⁻¹,
    meromorphicOrderAt_clearedDeletedAbelianL_eq_abelianOrder K hβ_lo hβ_hi H χ] at hord
  exact Nat.cast_injective (WithTop.coe_injective hord)

/-- At `H = ⊤` (`K^⊤ = ℚ`) and `χ = 1`, `abelianOrder K β ⊤ 1 = 0` for `β ∈ (1 - 1/[K:ℚ], 1)`. -/
public theorem abelianOrder_top_one {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β)
    (hβ_hi : β < 1) : abelianOrder K β ⊤ 1 = 0 := by
  have hβ_pos : 0 < β := (zero_le_one_sub_inv_finrank K).trans_lt hβ_lo
  have hβ_ne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ_hi.ne (Complex.ofReal_injective (by simpa using h))
  have e : IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) ≃ₐ[ℚ] ℚ :=
    (IntermediateField.equivOfEq (IsGalois.fixedField_top (F := ℚ) (E := K))).trans
      (IntermediateField.botEquiv ℚ K)
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : abelianLFunction K ⊤ 1 =ᶠ[𝓝 (β : ℂ)] dedekindZetaCont ℚ := by
    filter_upwards [hopen.mem_nhds ⟨by simpa using hβ_pos, hβ_ne1⟩] with s hs
    rw [abelianLFunction_one]
    exact dedekindZetaCont_eq_of_algEquiv e hs.1 hs.2
  have hne : dedekindZetaCont ℚ (β : ℂ) ≠ 0 := dedekindZetaCont_rat_ne_zero_of_Ioo hβ_pos hβ_hi
  have hana : AnalyticAt ℂ (dedekindZetaCont ℚ) (β : ℂ) := by
    have hmul : AnalyticAt ℂ (dedekindZetaMulSubOne ℚ) (β : ℂ) :=
      differentiableOn_dedekindZetaMulSubOne.analyticAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hβ_pos))
    refine (hmul.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hβ_ne1)).congr ?_
    filter_upwards [hopen.mem_nhds ⟨by simpa using hβ_pos, hβ_ne1⟩] with s hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    simp only [Pi.div_apply, Pi.sub_apply, id_eq]
    rw [dedekindZetaMulSubOne_eq_mul hs0 hs.2, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs.2)]
  have hord := meromorphicOrderAt_abelianLFunction_eq_abelianOrder K hβ_lo hβ_hi ⊤ 1
  rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
    hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hne, ENat.map_zero] at hord
  exact Nat.cast_injective (WithTop.coe_injective hord.symm)

/-- At `H = ⊥` (`K^⊥ = K`) and `χ = 1`, `abelianOrder K β ⊥ 1 = 1` when `dedekindZetaMulSubOne K`
has a simple zero at `β`. -/
public theorem abelianOrder_bot_one {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β)
    (hβ_hi : β < 1) (hord : meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) = 1) :
    abelianOrder K β ⊥ 1 = 1 := by
  have hβ_pos : 0 < β := (zero_le_one_sub_inv_finrank K).trans_lt hβ_lo
  have hβ_ne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ_hi.ne (Complex.ofReal_injective (by simpa using h))
  have e : IntermediateField.fixedField (⊥ : Subgroup (K ≃ₐ[ℚ] K)) ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq (IntermediateField.fixedField_bot (F := ℚ) (E := K))).trans
      IntermediateField.topEquiv
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : dedekindZetaMulSubOne K =ᶠ[𝓝 (β : ℂ)]
      ((fun s : ℂ ↦ s - 1) * abelianLFunction K ⊥ 1) := by
    filter_upwards [hopen.mem_nhds ⟨by simpa using hβ_pos, hβ_ne1⟩] with s hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    rw [Pi.mul_apply, abelianLFunction_one, dedekindZetaMulSubOne_eq_mul hs0 hs.2,
      dedekindZetaCont_eq_of_algEquiv e hs.1 hs.2]
  have hg : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) (β : ℂ) := analyticAt_id.sub analyticAt_const
  rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero hg (sub_ne_zero.mpr hβ_ne1),
    meromorphicOrderAt_abelianLFunction_eq_abelianOrder K hβ_lo hβ_hi ⊥ 1] at hord
  exact Nat.cast_injective (WithTop.coe_injective hord)

/-- **Linear relations of induced monomial characters yield exact relations of vanishing orders.**
If two lists of pairs `(H_i, χ_i)` and `(H'_j, χ'_j)` have equal sums of induced class functions on
`Gal(K/ℚ)`, then their sums of vanishing orders at any real `β ∈ (1 - 1 / [K : ℚ], 1)` are equal. -/
public theorem sum_abelianOrder_eq_of_sum_indClassFun_eq
    {β : ℝ} (hβ_lo : 1 - 1 / (Module.finrank ℚ K : ℝ) < β) (hβ_hi : β < 1)
    (l₁ l₂ : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ))
    (heq : (l₁.map fun p ↦ Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))).sum =
      (l₂.map fun p ↦ Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))).sum) :
    (l₁.map fun p ↦ abelianOrder K β p.1 p.2).sum =
      (l₂.map fun p ↦ abelianOrder K β p.1 p.2).sum := by
  classical
  let U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have hprod_exp : ∀ (l : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ)) {s : ℂ}, 1 < s.re →
      (l.map fun p ↦ deletedAbelianL K p.1 p.2 s).prod =
        Complex.exp (rationalPrimePowSum K
          ((l.map fun p ↦ Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))).sum) s) := by
    intro l s hs
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h0 : ∀ pm, rationalPrimePowTerm K 0 s pm = 0 := fun pm ↦ by
        dsimp only [rationalPrimePowTerm]; split_ifs <;> simp
      simp [rationalPrimePowSum, h0]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, ← exp_rationalPrimePowSum_eq_deletedAbelianL K p.1 p.2 hs, ← Complex.exp_add]
      congr 1
      have hs1 := summable_rationalPrimePowTerm K
        (Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))) hs
      have hs2 := summable_rationalPrimePowTerm K
        ((ps.map fun q ↦ Subgroup.indClassFun q.1 (fun h ↦ (q.2 h : ℂ))).sum) hs
      dsimp only [rationalPrimePowSum]
      rw [← hs1.tsum_add hs2]
      refine tsum_congr fun pm ↦ ?_
      dsimp only [rationalPrimePowTerm]; split_ifs
      · simp
      · simp only [Pi.add_apply]; ring
  let trivCount (l : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ)) : ℕ :=
    (l.map fun p ↦ if p.2 = 1 then 1 else 0).sum
  have hprod_cleared : ∀ (l : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ)) {s : ℂ},
      s ∈ U → s ≠ 1 →
      (l.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod =
        (s - 1) ^ trivCount l * (l.map fun p ↦ deletedAbelianL K p.1 p.2 s).prod := by
    intro l s hs hs1
    induction l with
    | nil => simp [trivCount]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, trivCount, List.sum_cons]
      rw [clearedDeletedAbelianL_eq_of_ne_one K p.1 p.2 hs hs1, ih, pow_add]
      by_cases hp1 : p.2 = 1
      · simp only [hp1, ↓reduceIte, poleFactor_one]; ring
      · simp only [hp1, ↓reduceIte, poleFactor_of_ne_one K p.1 hp1]; ring
  have hdiff_list : ∀ l : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ),
      DifferentiableOn ℂ (fun s ↦ (l.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod) U := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil]; exact differentiableOn_const 1
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiableOn_clearedDeletedAbelianL K p.1 p.2).mul ih
  let F₁ : ℂ → ℂ := fun s ↦
    (s - 1) ^ trivCount l₂ * (l₁.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod
  let F₂ : ℂ → ℂ := fun s ↦
    (s - 1) ^ trivCount l₁ * (l₂.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod
  have hF₁ : AnalyticOnNhd ℂ F₁ U :=
    ((((differentiableOn_id.sub (differentiableOn_const 1)).pow _).mul
      (hdiff_list l₁))).analyticOnNhd hopen
  have hF₂ : AnalyticOnNhd ℂ F₂ U :=
    ((((differentiableOn_id.sub (differentiableOn_const 1)).pow _).mul
      (hdiff_list l₂))).analyticOnNhd hopen
  have hev : F₁ =ᶠ[𝓝 (2 : ℂ)] F₂ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    have hs_u : s ∈ U := by
      have hpos : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) :=
        one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
      change 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re; linarith
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    simp only [F₁, F₂]
    rw [hprod_cleared l₁ hs_u hs1, hprod_cleared l₂ hs_u hs1,
      hprod_exp l₁ hs, hprod_exp l₂ hs, heq]; ring
  have hEqU : Set.EqOn F₁ F₂ U :=
    hF₁.eqOn_of_preconnected_of_eventuallyEq hF₂ hconn (two_mem_halfPlane K) hev
  have hord_list : ∀ l : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ),
      meromorphicOrderAt (fun s ↦ (l.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod)
        (β : ℂ) = ((l.map fun p ↦ abelianOrder K β p.1 p.2).sum : ℤ) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, Nat.cast_zero]
      exact (analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq.trans
        (by rw [(analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl)
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add]
      have hβ_mem : (β : ℂ) ∈ U := by simpa [U] using hβ_lo
      have hm1 : MeromorphicAt (clearedDeletedAbelianL K p.1 p.2) (β : ℂ) :=
        ((differentiableOn_clearedDeletedAbelianL K p.1 p.2).analyticAt
          (hopen.mem_nhds hβ_mem)).meromorphicAt
      have hm2 : MeromorphicAt
          (fun s ↦ (ps.map fun q ↦ clearedDeletedAbelianL K q.1 q.2 s).prod) (β : ℂ) :=
        ((hdiff_list ps).analyticAt (hopen.mem_nhds hβ_mem)).meromorphicAt
      change meromorphicOrderAt (clearedDeletedAbelianL K p.1 p.2 *
        fun s ↦ (ps.map fun q ↦ clearedDeletedAbelianL K q.1 q.2 s).prod) (β : ℂ) = _
      rw [meromorphicOrderAt_mul hm1 hm2,
        meromorphicOrderAt_clearedDeletedAbelianL_eq_abelianOrder K hβ_lo hβ_hi p.1 p.2, ih]; rfl
  have hβ_mem : (β : ℂ) ∈ U := by simpa [U] using hβ_lo
  have hβ_ne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ_hi.ne (Complex.ofReal_injective (by simpa using h))
  have hord_eq : meromorphicOrderAt F₁ (β : ℂ) = meromorphicOrderAt F₂ (β : ℂ) :=
    meromorphicOrderAt_congr
      ((hEqU.eventuallyEq_of_mem (hopen.mem_nhds hβ_mem)).filter_mono nhdsWithin_le_nhds)
  have hord_F : ∀ (n : ℕ) (l : List (Σ H : Subgroup (K ≃ₐ[ℚ] K), H →* ℂˣ)),
      meromorphicOrderAt
        (fun s ↦ (s - 1) ^ n * (l.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod) (β : ℂ) =
      ((l.map fun p ↦ abelianOrder K β p.1 p.2).sum : ℤ) := fun n l ↦ by
    have hg : AnalyticAt ℂ (fun s : ℂ ↦ (s - 1) ^ n) (β : ℂ) :=
      (analyticAt_id.sub analyticAt_const).pow n
    rw [show (fun s : ℂ ↦ (s - 1) ^ n * (l.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod) =
          (fun s : ℂ ↦ (s - 1) ^ n) *
            (fun s : ℂ ↦ (l.map fun p ↦ clearedDeletedAbelianL K p.1 p.2 s).prod) from rfl,
      meromorphicOrderAt_mul_of_ne_zero hg (pow_ne_zero n (sub_ne_zero.mpr hβ_ne1)), hord_list l]
  rw [hord_F (trivCount l₂) l₁, hord_F (trivCount l₁) l₂] at hord_eq
  exact Nat.cast_injective (WithTop.coe_injective hord_eq)

end VanishingOrders

end NumberField.BrauerSiegel
