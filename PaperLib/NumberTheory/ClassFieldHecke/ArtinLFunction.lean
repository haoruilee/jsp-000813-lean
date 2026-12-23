module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Series
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive

import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Orthogonality
import TauCeti.NumberTheory.LFunctions.Hecke.EulerCorrection
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

/-!
# Abelian Artin `L`-Series, Primitive Hecke `L`-Functions, and Nonvanishing on `Re(s) ≥ 1`

For a finite abelian extension `L/K` of number fields and `χ : Gal(L/K) →* ℂˣ`, global class field
theory realizes `χ ∘ Art_{L/K}` as a unique primitive ray class character
`primitiveArtinCharacter K L χ` of conductor `abelianConductor K L^{ker χ}`. Comparing its ideal
weight with `χ.galoisCharacterWeight` and transferring ray-class partial-sum cancellation yields
analytic continuation across `Re(s) = 1` and nonvanishing on `{s : ℂ | 1 ≤ s.re}`.

## Main declarations

* `TauCeti.ClassFieldTheory.primitiveArtinCharacter`, `of_artinRayClassCharacter`,
  `conductor_primitiveArtinCharacter`: primitive ray-class realization and conductor formula.
* `TauCeti.ClassFieldTheory.support_abelianConductor_eq_ramifiedPrimes`, `descendToFixedFieldKer`,
  `galoisCharacterWeight_descendToFixedFieldKer`,
  `galoisCharacterUnitaryWeight_eq_restrictAway_primitiveArtinCharacter`: weight comparisons.
* `TauCeti.ClassFieldTheory.hasCancellation_primitiveArtinCharacter`,
  `hasCancellation_galoisCharacterUnitaryWeight`,
  `continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_eq_mul`: continuation across `Re(s) = 1`.
* `TauCeti.ClassFieldTheory.continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero`,
  `continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_ne_zero`,
  `continuedLFunctionOfWeight_rayClassCharacter_ne_zero`: nonvanishing on `{s : ℂ | 1 ≤ s.re}`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain _root_.NumberField NumberField.Chebotarev
open TauCeti TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension nonZeroDivisors NumberField Topology

namespace TauCeti
section GeneralWeightsAndContinuation
variable {K : Type*} [Field K] [NumberField K]

private theorem restrictAway_eq_self_of_subset_badPrimes (χ : UnitaryIdealWeight K)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (hsub : S ⊆ χ.1.badPrimes) :
    χ.restrictAway S hS = χ := by
  refine Subtype.ext ((UnitaryIdealWeight.val_restrictAway χ hS).trans
    (MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_))
  rw [MultiplicativeIdealWeight.restrictAway_apply, Ideal.isPrimeTo_asIdeal_iff]
  by_cases h𝔭 : 𝔭 ∈ S
  · simp [h𝔭, MultiplicativeIdealWeight.mem_badPrimes.mp (hsub h𝔭)]
  · simp [h𝔭]

/-- **Uniqueness of analytic continuation for a cancelling unitary ideal weight**: any function
holomorphic on `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}` agreeing with the `L`-series of `w` on
`{s : ℂ | 1 < s.re}` equals `continuedLFunctionOfWeight w` on `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`. -/
theorem eqOn_continuedLFunctionOfWeight_of_differentiableOn {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re})
    (hfL : ∀ s : ℂ, 1 < s.re → f s = LSeries (normCoeff K w.toIdealArithmeticFunction) s) :
    Set.EqOn f (continuedLFunctionOfWeight w) {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  hf.eqOn_of_eqOn_re_gt (differentiableOn_continuedLFunctionOfWeight hw)
    fun z hz ↦ (hfL z hz).trans (continuedLFunctionOfWeight_eq_LSeries w hz).symm

private theorem analyticAt_continuedLFunctionOfWeight {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) {s : ℂ} (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    AnalyticAt ℂ (continuedLFunctionOfWeight w) s :=
  (differentiableOn_continuedLFunctionOfWeight hw).analyticAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

private theorem analyticAt_logDeriv_continuedLFunctionOfWeight {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) {s : ℂ} (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re)
    (hne : continuedLFunctionOfWeight w s ≠ 0) :
    AnalyticAt ℂ (logDeriv (continuedLFunctionOfWeight w)) s := by
  have hana := analyticAt_continuedLFunctionOfWeight hw hs
  rw [show logDeriv (continuedLFunctionOfWeight w) =
      fun z ↦ deriv (continuedLFunctionOfWeight w) z / continuedLFunctionOfWeight w z from
    funext fun z ↦ logDeriv_apply _ z]
  exact hana.deriv.div hana hne

/-- If `w` has cancellation and `continuedLFunctionOfWeight w` vanishes nowhere on
`{s : ℂ | 1 ≤ s.re}`, then `logDeriv (continuedLFunctionOfWeight w)` is analytic on an open
neighborhood of `{s : ℂ | 1 ≤ s.re}`. -/
theorem exists_isOpen_analyticOnNhd_logDeriv_continuedLFunctionOfWeight {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) (hne : ∀ s : ℂ, 1 ≤ s.re → continuedLFunctionOfWeight w s ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 1 ≤ s.re} ⊆ U ∧
      AnalyticOnNhd ℂ (logDeriv (continuedLFunctionOfWeight w)) U :=
  ⟨{z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} ∩
      {z : ℂ | continuedLFunctionOfWeight w z ≠ 0},
    isOpen_iff_mem_nhds.mpr fun _ ⟨hz1, hz2⟩ ↦ Filter.inter_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds hz1)
      ((analyticAt_continuedLFunctionOfWeight hw hz1).continuousAt.tendsto.eventually_ne hz2),
    fun s hs ↦ ⟨(cancellationExponent_lt_one (K := K)).trans_le hs, hne s hs⟩,
    fun _ hz ↦ analyticAt_logDeriv_continuedLFunctionOfWeight hw hz.1 hz.2⟩

private theorem continuousOn_logDeriv_continuedLFunctionOfWeight {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) (hne : ∀ s : ℂ, 1 ≤ s.re → continuedLFunctionOfWeight w s ≠ 0) :
    ContinuousOn (logDeriv (continuedLFunctionOfWeight w)) {s | 1 ≤ s.re} := fun s hs ↦
  (analyticAt_logDeriv_continuedLFunctionOfWeight hw
    ((cancellationExponent_lt_one (K := K)).trans_le hs) (hne s hs)).continuousAt.continuousWithinAt
end GeneralWeightsAndContinuation

namespace LFunctions.PrimitiveRayClassCharacter
variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- **Primitive ray-class characters are determined by their Hecke pullbacks**. -/
theorem eq_of_ofRayClassCharacter_eq {ψ ψ' : PrimitiveRayClassCharacter K}
    (h : HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character =
      HeckeCharacter.ofRayClassCharacter ψ'.conductor ψ'.character) : ψ = ψ' := by
  refine eq_of_induced_eq (Modulus.dvd_lcm_left ψ.conductor ψ'.conductor)
    (Modulus.dvd_lcm_right ψ.conductor ψ'.conductor)
    (HeckeCharacter.ofRayClassCharacter_injective _ ?_)
  rw [HeckeCharacter.ofRayClassCharacter_induced, HeckeCharacter.ofRayClassCharacter_induced, h]

/-- A primitive ray-class character has trivial underlying ray-class character if and only if
it is `1`. -/
@[simp]
theorem character_eq_one_iff {ψ : PrimitiveRayClassCharacter K} : ψ.character = 1 ↔ ψ = 1 :=
  ⟨fun h ↦ by rw [← of_character ψ, h, of_one], fun h ↦ h ▸ character_one⟩

/-- The unitary weight of `η : RayClassCharacter 𝔪` is the restriction of `(of η).character`'s
unitary weight away from `𝔪.support`. -/
theorem toUnitaryIdealWeight_eq_restrictAway_of (η : RayClassCharacter 𝔪) :
    η.toUnitaryIdealWeight = (of η).character.toUnitaryIdealWeight.restrictAway
      (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet := by
  conv_lhs => rw [← induced_character_of η]
  exact RayClassCharacter.toUnitaryIdealWeight_induced (conductor_of_dvd η) (of η).character

private theorem toUnitaryIdealWeight_character_of_of_support_subset {η : RayClassCharacter 𝔪}
    (hsub : 𝔪.support ⊆ (of η).conductor.support) :
    (of η).character.toUnitaryIdealWeight = η.toUnitaryIdealWeight := by
  rw [toUnitaryIdealWeight_eq_restrictAway_of η]
  refine (restrictAway_eq_self_of_subset_badPrimes _ _ ?_).symm
  rw [RayClassCharacter.val_toUnitaryIdealWeight,
    RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
  exact Finset.coe_subset.mpr hsub
end LFunctions.PrimitiveRayClassCharacter

namespace GlobalNumberFields.RayClassCharacter
variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The unitary ideal weight of the trivial ray class character modulo `Modulus.one K` is `1`. -/
@[simp]
theorem toUnitaryIdealWeight_one_modulus_one :
    (1 : RayClassCharacter (Modulus.one K)).toUnitaryIdealWeight = 1 :=
  Subtype.ext <| by
    simp [← MultiplicativeIdealWeight.one_restrictAway]

/-- **Analytic continuation of presented vs. primitive ray-class `L`-functions** across `Re s = 1`
for any nontrivial `ψ : RayClassCharacter 𝔪`. -/
theorem continuedLFunctionOfWeight_eq_continuedLFunctionOfWeight_of_mul {ψ : RayClassCharacter 𝔪}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    continuedLFunctionOfWeight ψ.toUnitaryIdealWeight s =
      continuedLFunctionOfWeight
          (LFunctions.PrimitiveRayClassCharacter.of ψ).character.toUnitaryIdealWeight s *
        (LFunctions.PrimitiveRayClassCharacter.of ψ).character.eulerCorrection 𝔪 s := by
  have hprim_ne : (LFunctions.PrimitiveRayClassCharacter.of ψ).character ≠ 1 := fun h1 ↦ hψ (by
    rw [← LFunctions.PrimitiveRayClassCharacter.induced_character_of ψ, h1, map_one])
  rw [LFunctions.PrimitiveRayClassCharacter.toUnitaryIdealWeight_eq_restrictAway_of ψ,
    continuedLFunctionOfWeight_restrictAway (hasCancellation_toUnitaryIdealWeight hprim_ne)
      𝔪.support hs, eulerCorrection_eq_prod_support]
  congr 1
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [val_toUnitaryIdealWeight, div_eq_mul_inv, cpow_neg]
end GlobalNumberFields.RayClassCharacter

end TauCeti

namespace TauCeti.ClassFieldTheory

section PrimitiveArtinCharacter
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **The primitive ray-class character of an abelian Galois character**: bundles the conductor
`𝔣_χ = abelianConductor K L^{ker χ}` with the unique primitive ray-class character `ψ_χ` of `𝔣_χ`
whose pullback to `C_K` equals `χ ∘ Art_{L/K}`. -/
def primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) : LFunctions.PrimitiveRayClassCharacter K :=
  LFunctions.PrimitiveRayClassCharacter.of
    (artinRayClassCharacter (isAdmissibleModulus_abelianConductor K L) χ)

/-- Definitional expansion of `primitiveArtinCharacter K L χ`. -/
theorem primitiveArtinCharacter_def (χ : Gal(L/K) →* ℂˣ) :
    primitiveArtinCharacter K L χ = LFunctions.PrimitiveRayClassCharacter.of
      (artinRayClassCharacter (isAdmissibleModulus_abelianConductor K L) χ) := (rfl)

variable {K L}

/-- **Modulus independence of `primitiveArtinCharacter`**: extracting the primitive ray class
character of `artinRayClassCharacter h χ` at any admissible modulus `𝔪` recovers
`primitiveArtinCharacter K L χ`. -/
@[simp]
theorem of_artinRayClassCharacter {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (χ : Gal(L/K) →* ℂˣ) :
    LFunctions.PrimitiveRayClassCharacter.of (artinRayClassCharacter h χ) =
      primitiveArtinCharacter K L χ := by
  rw [← artinRayClassCharacter_induced (isAdmissibleModulus_abelianConductor K L)
      ((isAdmissibleModulus_iff_abelianConductor_dvd 𝔪).mp h) χ,
    LFunctions.PrimitiveRayClassCharacter.of_induced, primitiveArtinCharacter_def]

variable (K L) in
/-- **Conductor of `primitiveArtinCharacter`**: equals the class-field conductor
`abelianConductor K (IntermediateField.fixedField χ.ker)`. -/
@[simp]
theorem conductor_primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) :
    (primitiveArtinCharacter K L χ).conductor =
      abelianConductor K (IntermediateField.fixedField χ.ker) := by
  rw [primitiveArtinCharacter_def, LFunctions.PrimitiveRayClassCharacter.conductor_of,
    conductor_artinRayClassCharacter]

/-- For an injective Galois character `χ`, `(primitiveArtinCharacter K L χ).conductor` equals
`abelianConductor K L`. -/
theorem conductor_primitiveArtinCharacter_of_injective {χ : Gal(L/K) →* ℂˣ}
    (hχ : Function.Injective χ) :
    (primitiveArtinCharacter K L χ).conductor = abelianConductor K L := by
  rw [conductor_primitiveArtinCharacter, (MonoidHom.ker_eq_bot_iff χ).mpr hχ,
    abelianConductor_fixedField_bot]

private theorem conductor_primitiveArtinCharacter_dvd_of_isAdmissibleModulus {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(L/K) →* ℂˣ) :
    (primitiveArtinCharacter K L χ).conductor ∣ 𝔪 := by
  rw [← of_artinRayClassCharacter h χ]
  exact LFunctions.PrimitiveRayClassCharacter.conductor_of_dvd _

/-- Inducing `(primitiveArtinCharacter K L χ).character` to any admissible modulus `𝔪` recovers
`artinRayClassCharacter h χ`. -/
@[simp]
theorem induced_character_primitiveArtinCharacter {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (χ : Gal(L/K) →* ℂˣ) (hdvd : (primitiveArtinCharacter K L χ).conductor ∣ 𝔪) :
    (primitiveArtinCharacter K L χ).character.induced hdvd = artinRayClassCharacter h χ :=
  (LFunctions.PrimitiveRayClassCharacter.of_eq_iff.mp (of_artinRayClassCharacter h χ)).choose_spec

variable (K L)

/-- **Idelic pullback of `primitiveArtinCharacter`**: pulling its primitive ray class character
back to `C_K` recovers `artinHeckeCharacter K L χ`. -/
@[simp]
theorem ofRayClassCharacter_character_primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) :
    HeckeCharacter.ofRayClassCharacter (primitiveArtinCharacter K L χ).conductor
        (primitiveArtinCharacter K L χ).character = artinHeckeCharacter K L χ := by
  rw [← HeckeCharacter.ofRayClassCharacter_induced
      (conductor_primitiveArtinCharacter_dvd_of_isAdmissibleModulus
        (isAdmissibleModulus_abelianConductor K L) χ),
    induced_character_primitiveArtinCharacter (isAdmissibleModulus_abelianConductor K L),
    ofRayClassCharacter_artinRayClassCharacter]

/-- The trivial Galois character maps to `1 : PrimitiveRayClassCharacter K`. -/
@[simp]
theorem primitiveArtinCharacter_one : primitiveArtinCharacter K L 1 = 1 := by
  rw [primitiveArtinCharacter_def, map_one, LFunctions.PrimitiveRayClassCharacter.of_one]

/-- Taking inverses commutes with `primitiveArtinCharacter K L`. -/
@[simp]
theorem primitiveArtinCharacter_inv (χ : Gal(L/K) →* ℂˣ) :
    primitiveArtinCharacter K L χ⁻¹ = (primitiveArtinCharacter K L χ)⁻¹ := by
  rw [primitiveArtinCharacter_def,
    map_inv (artinRayClassCharacter (isAdmissibleModulus_abelianConductor K L)) χ,
    LFunctions.PrimitiveRayClassCharacter.of_inv, ← primitiveArtinCharacter_def]

/-- **Injectivity of `primitiveArtinCharacter`**. -/
theorem primitiveArtinCharacter_injective : Function.Injective (primitiveArtinCharacter K L) := by
  intro χ ψ h
  apply artinHeckeCharacter_injective K L
  rw [← ofRayClassCharacter_character_primitiveArtinCharacter K L χ,
    ← ofRayClassCharacter_character_primitiveArtinCharacter K L ψ, h]

/-- `primitiveArtinCharacter K L χ = 1` if and only if `χ = 1`. -/
@[simp]
theorem primitiveArtinCharacter_eq_one_iff {χ : Gal(L/K) →* ℂˣ} :
    primitiveArtinCharacter K L χ = 1 ↔ χ = 1 :=
  ⟨fun h ↦ primitiveArtinCharacter_injective K L (h.trans (primitiveArtinCharacter_one K L).symm),
    fun h ↦ h ▸ primitiveArtinCharacter_one K L⟩

/-- `(primitiveArtinCharacter K L χ).character` is trivial if and only if `χ = 1`. -/
theorem character_primitiveArtinCharacter_eq_one_iff {χ : Gal(L/K) →* ℂˣ} :
    (primitiveArtinCharacter K L χ).character = 1 ↔ χ = 1 := by
  rw [LFunctions.PrimitiveRayClassCharacter.character_eq_one_iff,
    primitiveArtinCharacter_eq_one_iff]

/-- **Tower inflation invariance of `primitiveArtinCharacter`**: inflating `χ : Gal(M/K) →* ℂˣ`
along `f.restrictNormalHom` preserves `primitiveArtinCharacter`. -/
@[simp]
theorem primitiveArtinCharacter_comp_restrictNormalHom {M : Type} [Field M] [NumberField M]
    [Algebra K M] [IsAbelianGalois K M] (f : M →ₐ[K] L) (χ : Gal(M/K) →* ℂˣ) :
    primitiveArtinCharacter K L (χ.comp f.restrictNormalHom) = primitiveArtinCharacter K M χ := by
  apply LFunctions.PrimitiveRayClassCharacter.eq_of_ofRayClassCharacter_eq
  rw [ofRayClassCharacter_character_primitiveArtinCharacter,
    ofRayClassCharacter_character_primitiveArtinCharacter,
    artinHeckeCharacter_comp_restrictNormalHom]

variable {K L}

/-- **Ray-class-field specialization of `primitiveArtinCharacter`**: on `rayClassField 𝔪`,
it sends `χ` to `PrimitiveRayClassCharacter.of (rayClassFieldCharEquiv 𝔪 χ)`. -/
@[simp]
theorem primitiveArtinCharacter_rayClassField (𝔪 : Modulus K)
    (χ : Gal(rayClassField 𝔪/K) →* ℂˣ) :
    primitiveArtinCharacter K (rayClassField 𝔪) χ =
      LFunctions.PrimitiveRayClassCharacter.of (rayClassFieldCharEquiv 𝔪 χ) := by
  rw [rayClassFieldCharEquiv_eq_artinRayClassCharacter, of_artinRayClassCharacter]

/-- Inverse ray-class-field specialization: `primitiveArtinCharacter` of
`(rayClassFieldCharEquiv 𝔪).symm η` equals `PrimitiveRayClassCharacter.of η`. -/
theorem primitiveArtinCharacter_rayClassFieldCharEquiv_symm (𝔪 : Modulus K)
    (η : RayClassCharacter 𝔪) :
    primitiveArtinCharacter K (rayClassField 𝔪) ((rayClassFieldCharEquiv 𝔪).symm η) =
      LFunctions.PrimitiveRayClassCharacter.of η := by
  rw [primitiveArtinCharacter_rayClassField, MulEquiv.apply_symm_apply]
end PrimitiveArtinCharacter

section WeightComparison
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **Conductor–ramification support identity**: the finite prime support of `abelianConductor K L`
equals `ramifiedPrimes K L`. -/
@[simp]
theorem support_abelianConductor_eq_ramifiedPrimes :
    (abelianConductor K L).support = ramifiedPrimes K L := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ not_not.mp fun hnot ↦ (mem_ramifiedPrimes_iff v).mp hv
    ((isAdmissibleModulus_abelianConductor K L).isUnramifiedAway v hnot)⟩
  rw [mem_ramifiedPrimes_iff]
  intro hur
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ w⟩
  have := HeightOneSpectrum.isAbelianGalois_adicCompletion (w.under (𝓞 K)) w
  refine (Modulus.mem_support_iff_exponent_ne_zero _ _).mp hv ?_
  rw [exponent_abelianConductor (w.under (𝓞 K)) w, conductorExponent_eq_zero_iff,
    isUnramified_iff_ramificationIndex_eq_one, HeightOneSpectrum.ramificationIndex_adicCompletion]
  exact Ideal.ramificationIdx_eq_one_iff.mpr (hur w.asIdeal)

variable {K L}

/-- **Support of `(primitiveArtinCharacter K L χ).conductor`**: equals the finite primes of `K`
ramified in `IntermediateField.fixedField χ.ker`. -/
theorem support_conductor_primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) :
    (primitiveArtinCharacter K L χ).conductor.support =
      ramifiedPrimes K (IntermediateField.fixedField χ.ker) := by
  have := IsAbelianGalois.tower_bot K (IntermediateField.fixedField χ.ker) L
  rw [conductor_primitiveArtinCharacter, support_abelianConductor_eq_ramifiedPrimes]

/-- The support of `(primitiveArtinCharacter K L χ).conductor` lies in `ramifiedPrimes K L`. -/
theorem support_conductor_primitiveArtinCharacter_subset_ramifiedPrimes (χ : Gal(L/K) →* ℂˣ) :
    (primitiveArtinCharacter K L χ).conductor.support ⊆ ramifiedPrimes K L := by
  rw [support_conductor_primitiveArtinCharacter]; exact ramifiedPrimes_subset_ramifiedPrimes

/-- **Bad primes of `(primitiveArtinCharacter K L χ).character`**: coincide with the primes of `K`
ramified in `IntermediateField.fixedField χ.ker`. -/
theorem badPrimes_primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) :
    (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight.badPrimes =
      ↑(ramifiedPrimes K (IntermediateField.fixedField χ.ker)) := by
  rw [RayClassCharacter.badPrimes_toMultiplicativeIdealWeight,
    support_conductor_primitiveArtinCharacter]

/-- The multiplicative ideal weight of `artinRayClassCharacter h χ` is the restriction of
`χ.galoisCharacterWeight` away from `𝔪.support`. -/
@[simp]
theorem toMultiplicativeIdealWeight_artinRayClassCharacter {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(L/K) →* ℂˣ) :
    (artinRayClassCharacter h χ).toMultiplicativeIdealWeight =
      χ.galoisCharacterWeight.restrictAway
        (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet := by
  refine MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_
  rw [MultiplicativeIdealWeight.restrictAway_apply, Ideal.isPrimeTo_asIdeal_iff, Finset.mem_coe]
  by_cases h𝔭 : 𝔭 ∈ 𝔪.support
  · have hnot : ¬ Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support := by
      rw [Ideal.isPrimeTo_asIdeal_iff, Finset.mem_coe]; exact not_not.mpr h𝔭
    simp [h𝔭, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hnot]
  · have hgood : Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support :=
      Ideal.isPrimeTo_asIdeal_iff.mpr (Finset.mem_coe.not.mpr h𝔭)
    have hur := h.isUnramifiedAway 𝔭 h𝔭
    let I : integralIdealsPrimeTo 𝔪 := ⟨𝔭.asIdeal,
      NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hgood)⟩
    have : (I : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    have hout : ConjClasses.mk (artinSymbol (L := L) (I : Ideal (𝓞 K)) hur).out =
        ConjClasses.mk (rayClassArtinMap 𝔪 h (idealClass 𝔪 I)) :=
      (Quotient.out_eq _).trans (rayClassArtinMap_idealClass h I hur).symm
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hout)
    have heq : (artinSymbol (L := L) (I : Ideal (𝓞 K)) hur).out =
        rayClassArtinMap 𝔪 h (idealClass 𝔪 I) := by
      rw [← hc, (algEquiv_commute_of_isAbelianGalois c _).eq, mul_inv_cancel_right]
    simp only [h𝔭, not_false_eq_true, ↓reduceIte,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hgood,
      MonoidHom.galoisCharacterWeight_apply_of_unramified χ 𝔭 hur,
      RayClassCharacter.onIdeals_apply, artinRayClassCharacter_apply]
    exact congrArg (fun σ ↦ (χ σ : ℂ)) heq.symm

/-- The unitary ideal weight of `artinRayClassCharacter h χ` is the restriction of
`χ.galoisCharacterUnitaryWeight` away from `𝔪.support`. -/
@[simp]
theorem toUnitaryIdealWeight_artinRayClassCharacter {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(L/K) →* ℂˣ) :
    (artinRayClassCharacter h χ).toUnitaryIdealWeight =
      χ.galoisCharacterUnitaryWeight.restrictAway
        (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet :=
  Subtype.ext (by simp)

private theorem toUnitaryIdealWeight_artinRayClassCharacter_abelianConductor (χ : Gal(L/K) →* ℂˣ) :
    (artinRayClassCharacter (isAdmissibleModulus_abelianConductor K L) χ).toUnitaryIdealWeight =
      χ.galoisCharacterUnitaryWeight := by
  rw [toUnitaryIdealWeight_artinRayClassCharacter]
  refine restrictAway_eq_self_of_subset_badPrimes _ _ ?_
  rw [MonoidHom.val_galoisCharacterUnitaryWeight, MonoidHom.badPrimes_galoisCharacterWeight,
    support_abelianConductor_eq_ramifiedPrimes]

/-- For an injective Galois character `χ`, `χ.galoisCharacterUnitaryWeight` equals the primitive
Artin–Hecke unitary weight identically on all ideals of `𝓞 K`. -/
theorem galoisCharacterUnitaryWeight_eq_primitiveArtinCharacter_of_injective {χ : Gal(L/K) →* ℂˣ}
    (hχ : Function.Injective χ) :
    χ.galoisCharacterUnitaryWeight =
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight := by
  rw [← toUnitaryIdealWeight_artinRayClassCharacter_abelianConductor, primitiveArtinCharacter_def]
  refine (LFunctions.PrimitiveRayClassCharacter.toUnitaryIdealWeight_character_of_of_support_subset
    ?_).symm
  rw [LFunctions.PrimitiveRayClassCharacter.conductor_of, conductor_artinRayClassCharacter,
    (MonoidHom.ker_eq_bot_iff χ).mpr hχ, abelianConductor_fixedField_bot]

/-- **The faithful descended character on `L^{ker χ} / K`**: factors `χ : Gal(L/K) →* ℂˣ` through
`AlgEquiv.restrictNormalHom (IntermediateField.fixedField χ.ker)` with trivial kernel. -/
def descendToFixedFieldKer (χ : Gal(L/K) →* ℂˣ) :
    Gal(IntermediateField.fixedField χ.ker / K) →* ℂˣ :=
  (AlgEquiv.restrictNormalHom (IntermediateField.fixedField χ.ker)).liftOfSurjective
    (AlgEquiv.restrictNormalHom_surjective L) ⟨χ, by
      rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]⟩

/-- Definitional expansion of `descendToFixedFieldKer χ`. -/
theorem descendToFixedFieldKer_def (χ : Gal(L/K) →* ℂˣ) :
    descendToFixedFieldKer χ = (AlgEquiv.restrictNormalHom _).liftOfSurjective
      (AlgEquiv.restrictNormalHom_surjective L) ⟨χ, by
        rw [IntermediateField.restrictNormalHom_ker,
          IntermediateField.fixingSubgroup_fixedField]⟩ := (rfl)

/-- Inflating `descendToFixedFieldKer χ` along `restrictNormalHom` recovers `χ`. -/
@[simp]
theorem descendToFixedFieldKer_comp_restrictNormalHom (χ : Gal(L/K) →* ℂˣ) :
    (descendToFixedFieldKer χ).comp
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField χ.ker)) = χ :=
  MonoidHom.liftOfRightInverse_comp _ _ _ _

/-- Pointwise evaluation of `descendToFixedFieldKer χ` on `restrictNormalHom σ` equals `χ σ`. -/
@[simp]
theorem descendToFixedFieldKer_restrictNormalHom_apply (χ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    descendToFixedFieldKer χ
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField χ.ker) σ) = χ σ :=
  DFunLike.congr_fun (descendToFixedFieldKer_comp_restrictNormalHom χ) σ

/-- `descendToFixedFieldKer χ` is faithful on `Gal(L^{ker χ}/K)`. -/
theorem descendToFixedFieldKer_injective (χ : Gal(L/K) →* ℂˣ) :
    Function.Injective (descendToFixedFieldKer χ) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro τ hτ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  rw [MonoidHom.mem_ker, descendToFixedFieldKer_restrictNormalHom_apply] at hτ
  exact MonoidHom.mem_ker.mp <| by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact MonoidHom.mem_ker.mpr hτ

/-- Descent to `L^(ker χ)` preserves the associated `primitiveArtinCharacter`. -/
@[simp]
theorem primitiveArtinCharacter_descendToFixedFieldKer (χ : Gal(L/K) →* ℂˣ)
    [IsAbelianGalois K (IntermediateField.fixedField χ.ker)] :
    primitiveArtinCharacter K (IntermediateField.fixedField χ.ker) (descendToFixedFieldKer χ) =
      primitiveArtinCharacter K L χ := by
  conv_rhs =>
    rw [← descendToFixedFieldKer_comp_restrictNormalHom χ,
      ← IntermediateField.restrictNormalHom_val]
  exact (primitiveArtinCharacter_comp_restrictNormalHom K L
    (IntermediateField.fixedField χ.ker).val (descendToFixedFieldKer χ)).symm

/-- **Exact unitary weight identity on `L^{ker χ} / K`**: the Galois unitary weight of
`descendToFixedFieldKer χ` is `(primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight`. -/
@[simp]
theorem galoisCharacterUnitaryWeight_descendToFixedFieldKer (χ : Gal(L/K) →* ℂˣ) :
    (descendToFixedFieldKer χ).galoisCharacterUnitaryWeight =
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight := by
  have := IsAbelianGalois.tower_bot K (IntermediateField.fixedField χ.ker) L
  rw [galoisCharacterUnitaryWeight_eq_primitiveArtinCharacter_of_injective
    (descendToFixedFieldKer_injective χ), primitiveArtinCharacter_descendToFixedFieldKer]

/-- **Exact multiplicative ideal weight identity on `L^{ker χ} / K`**: the Galois ideal weight of
`descendToFixedFieldKer χ` coincides identically with the weight of
`(primitiveArtinCharacter K L χ).character` on all ideals of `𝓞 K`. -/
@[simp]
theorem galoisCharacterWeight_descendToFixedFieldKer (χ : Gal(L/K) →* ℂˣ) :
    (descendToFixedFieldKer χ).galoisCharacterWeight =
      (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight := by
  simpa only [MonoidHom.val_galoisCharacterUnitaryWeight,
    RayClassCharacter.val_toUnitaryIdealWeight] using
    congrArg Subtype.val (galoisCharacterUnitaryWeight_descendToFixedFieldKer χ)

/-- **Exact equality of `L`-series on `L^{ker χ} / K`** for every `s : ℂ`. -/
theorem LSeries_galoisCharacterWeight_descendToFixedFieldKer (χ : Gal(L/K) →* ℂˣ) (s : ℂ) :
    LSeries (normCoeff K (descendToFixedFieldKer χ).galoisCharacterWeight.toIdealArithmeticFunction)
        s =
      LSeries (normCoeff K
        (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)
        s := by
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    RayClassCharacter.val_toUnitaryIdealWeight, galoisCharacterWeight_descendToFixedFieldKer]

variable (K L) in
/-- For `1 : Gal(L/K) →* ℂˣ`, the primitive Artin–Hecke unitary weight is `1`. -/
theorem toUnitaryIdealWeight_character_primitiveArtinCharacter_one :
    (primitiveArtinCharacter K L 1).character.toUnitaryIdealWeight = 1 := by
  have h :=
    LFunctions.PrimitiveRayClassCharacter.toUnitaryIdealWeight_character_of_of_support_subset
      (η := (1 : RayClassCharacter (Modulus.one K))) (by simp)
  rwa [LFunctions.PrimitiveRayClassCharacter.of_one,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one, ← primitiveArtinCharacter_one K L] at h

variable (K L) in
/-- For `1 : Gal(L/K) →* ℂˣ`, the primitive Hecke `L`-series equals `dedekindZeta K s`. -/
theorem LSeries_primitiveArtinCharacter_one (s : ℂ) :
    LSeries (normCoeff K
        (primitiveArtinCharacter K L 1).character.toUnitaryIdealWeight.toIdealArithmeticFunction)
        s = dedekindZeta K s := by
  rw [toUnitaryIdealWeight_character_primitiveArtinCharacter_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one, ← dedekindZeta_eq_LSeries_normCoeff_one]

/-- **Imprimitive Galois weight as restriction of the primitive Hecke weight (unitary form)**. -/
theorem galoisCharacterUnitaryWeight_eq_restrictAway_primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) :
    χ.galoisCharacterUnitaryWeight =
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight.restrictAway
        (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))
        (ramifiedPrimes K L).finite_toSet := by
  rw [← toUnitaryIdealWeight_artinRayClassCharacter_abelianConductor,
    LFunctions.PrimitiveRayClassCharacter.toUnitaryIdealWeight_eq_restrictAway_of,
    of_artinRayClassCharacter]
  simp only [support_abelianConductor_eq_ramifiedPrimes]

/-- **Imprimitive Galois weight as restriction of the primitive Hecke weight (multiplicative
form)**. -/
theorem galoisCharacterWeight_eq_restrictAway_primitiveArtinCharacter (χ : Gal(L/K) →* ℂˣ) :
    χ.galoisCharacterWeight =
      (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight.restrictAway
        (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))
        (ramifiedPrimes K L).finite_toSet := by
  simpa only [MonoidHom.val_galoisCharacterUnitaryWeight,
    UnitaryIdealWeight.val_restrictAway, RayClassCharacter.val_toUnitaryIdealWeight] using
    congrArg Subtype.val (galoisCharacterUnitaryWeight_eq_restrictAway_primitiveArtinCharacter χ)

/-- Pointwise comparison of `χ.galoisCharacterWeight` and the primitive Artin–Hecke weight on all
ideals `𝔞` of `𝓞 K`. -/
theorem galoisCharacterWeight_apply_eq_ite
    [DecidablePred fun 𝔞 : Ideal (𝓞 K) ↦
      Ideal.IsPrimeTo 𝔞 (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))]
    (χ : Gal(L/K) →* ℂˣ) (𝔞 : Ideal (𝓞 K)) :
    χ.galoisCharacterWeight 𝔞 =
      if Ideal.IsPrimeTo 𝔞 (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) then
        (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔞
      else 0 := by
  rw [galoisCharacterWeight_eq_restrictAway_primitiveArtinCharacter,
    MultiplicativeIdealWeight.restrictAway_apply]
  congr

/-- At any maximal ideal `𝔭` of `𝓞 K` unramified in `L/K`, the primitive Artin–Hecke weight
evaluates to `χ` applied to `artinSymbol 𝔭 hur`. -/
theorem primitiveArtinCharacter_weight_apply_of_unramified (χ : Gal(L/K) →* ℂˣ)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭 =
      (χ (artinSymbol (L := L) 𝔭 hur).out : ℂ) := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨𝔭, Ideal.IsMaximal.isPrime inferInstance,
    (𝔭.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'⟩
  have hv : v ∉ ramifiedPrimes K L := by rw [mem_ramifiedPrimes_iff, not_not]; exact hur
  have hgood : Ideal.IsPrimeTo v.asIdeal (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) :=
    Ideal.isPrimeTo_asIdeal_iff.mpr (Finset.mem_coe.not.mpr hv)
  have hval := congrArg (fun w : MultiplicativeIdealWeight K ↦ w v.asIdeal)
    (galoisCharacterWeight_eq_restrictAway_primitiveArtinCharacter χ)
  rw [MultiplicativeIdealWeight.restrictAway_apply,
    MonoidHom.galoisCharacterWeight_apply_of_unramified χ v hur] at hval
  simpa only [hgood, ↓reduceIte] using hval.symm

private lemma prod_ramifiedPrimes_eq_prod_sdiff [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (χ : Gal(L/K) →* ℂˣ) (s : ℂ) :
    (∏ 𝔭 ∈ ramifiedPrimes K L,
        (1 - (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))) =
      ∏ 𝔭 ∈ ramifiedPrimes K L \ (primitiveArtinCharacter K L χ).conductor.support,
        (1 - (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) := by
  refine (Finset.prod_subset Finset.sdiff_subset fun 𝔭 hram hnot ↦ ?_).symm
  have hzero :
      (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal = 0 := by
    rw [← MultiplicativeIdealWeight.mem_badPrimes,
      RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
    exact not_not.mp fun h ↦ hnot (Finset.mem_sdiff.mpr ⟨hram, h⟩)
  rw [hzero, zero_mul, sub_zero]

/-- **Euler-factor comparison between imprimitive Galois `L`-series and primitive Hecke `L`-series**
on `{s : ℂ | 1 < s.re}` (with factors in `supp(𝔣_χ)` equal to `1`). -/
theorem LSeries_galoisCharacterWeight_eq_primitiveArtinCharacter_mul (χ : Gal(L/K) →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction) s =
      LSeries (normCoeff K
          (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)
          s *
        ∏ 𝔭 ∈ ramifiedPrimes K L,
          (1 - (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal *
            (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) := by
  have hL := RayClassCharacter.LSeries_induced
    (conductor_primitiveArtinCharacter_dvd_of_isAdmissibleModulus
      (isAdmissibleModulus_abelianConductor K L) χ)
    (primitiveArtinCharacter K L χ).character hs
  rwa [induced_character_primitiveArtinCharacter (isAdmissibleModulus_abelianConductor K L),
    toUnitaryIdealWeight_artinRayClassCharacter_abelianConductor,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    MonoidHom.val_galoisCharacterUnitaryWeight, RayClassCharacter.eulerCorrection_eq_prod_support,
    support_abelianConductor_eq_ramifiedPrimes] at hL

/-- Explicit set-difference form of `LSeries_galoisCharacterWeight_eq_primitiveArtinCharacter_mul`
over `ramifiedPrimes K L \ (primitiveArtinCharacter K L χ).conductor.support`. -/
theorem LSeries_galoisCharacterWeight_eq_primitiveArtinCharacter_mul_sdiff
    [DecidableEq (HeightOneSpectrum (𝓞 K))] (χ : Gal(L/K) →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction) s =
      LSeries (normCoeff K
          (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)
          s *
        ∏ 𝔭 ∈ ramifiedPrimes K L \ (primitiveArtinCharacter K L χ).conductor.support,
          (1 - (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal *
            (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) := by
  rw [LSeries_galoisCharacterWeight_eq_primitiveArtinCharacter_mul χ hs,
    prod_ramifiedPrimes_eq_prod_sdiff]
end WeightComparison

section AnalyticContinuation
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **Partial-sum cancellation for the primitive Artin–Hecke weight** of `χ ≠ 1`. -/
theorem hasCancellation_primitiveArtinCharacter {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    HasCancellation (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight :=
  RayClassCharacter.hasCancellation_toUnitaryIdealWeight
    ((character_primitiveArtinCharacter_eq_one_iff K L).not.mpr hχ)

/-- **Partial-sum cancellation for `χ.galoisCharacterUnitaryWeight`** of `χ ≠ 1`. -/
theorem hasCancellation_galoisCharacterUnitaryWeight {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    HasCancellation χ.galoisCharacterUnitaryWeight := by
  rw [galoisCharacterUnitaryWeight_eq_restrictAway_primitiveArtinCharacter]
  exact (hasCancellation_primitiveArtinCharacter hχ).restrictAway _ _

/-- **Holomorphic continuation of `L(s, ψ_χ)`** to `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}` for
`χ ≠ 1`. -/
theorem differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter {χ : Gal(L/K) →* ℂˣ}
    (hχ : χ ≠ 1) :
    DifferentiableOn ℂ
      (continuedLFunctionOfWeight (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight)
      {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  differentiableOn_continuedLFunctionOfWeight (hasCancellation_primitiveArtinCharacter hχ)

/-- **Holomorphic continuation of `L_Gal(L/K, χ, s)`** to `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}` for
`χ ≠ 1`. -/
theorem differentiableOn_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight)
      {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  differentiableOn_continuedLFunctionOfWeight (hasCancellation_galoisCharacterUnitaryWeight hχ)

private theorem analyticAt_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_one
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    AnalyticAt ℂ (continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight) 1 :=
  analyticAt_continuedLFunctionOfWeight (hasCancellation_galoisCharacterUnitaryWeight hχ)
    (by simpa using cancellationExponent_lt_one (K := K))

/-- **Uniqueness of the holomorphic continuation of `L(s, ψ_χ)`** on
`{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`. -/
theorem eqOn_continuedLFunctionOfWeight_primitiveArtinCharacter {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re})
    (hfL : ∀ s : ℂ, 1 < s.re → f s = LSeries (normCoeff K
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction) s) :
    Set.EqOn f
      (continuedLFunctionOfWeight (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight)
      {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  eqOn_continuedLFunctionOfWeight_of_differentiableOn
    (hasCancellation_primitiveArtinCharacter hχ) hf hfL

/-- **Uniqueness of the holomorphic continuation of `L_Gal(L/K, χ, s)`** on
`{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`. -/
theorem eqOn_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight {χ : Gal(L/K) →* ℂˣ}
    (hχ : χ ≠ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re})
    (hfL : ∀ s : ℂ, 1 < s.re →
      f s = LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction) s) :
    Set.EqOn f (continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight)
      {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  eqOn_continuedLFunctionOfWeight_of_differentiableOn
    (hasCancellation_galoisCharacterUnitaryWeight hχ) hf fun s hs ↦ by
      rw [hfL s hs, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MonoidHom.val_galoisCharacterUnitaryWeight]

/-- **Continued Euler-factor identity across `Re(s) = 1`** throughout
`{s : ℂ | 1 - 1 / [K : ℚ] < s.re}` for `χ ≠ 1`. -/
theorem continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_eq_mul {χ : Gal(L/K) →* ℂˣ}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight s =
      continuedLFunctionOfWeight (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight s *
        ∏ 𝔭 ∈ ramifiedPrimes K L,
          (1 - (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal *
            (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) := by
  have h := RayClassCharacter.continuedLFunctionOfWeight_eq_continuedLFunctionOfWeight_of_mul
    (ψ := artinRayClassCharacter (isAdmissibleModulus_abelianConductor K L) χ)
    (mt (artinRayClassCharacter_eq_one_iff _).mp hχ) hs
  rwa [toUnitaryIdealWeight_artinRayClassCharacter_abelianConductor, of_artinRayClassCharacter,
    RayClassCharacter.eulerCorrection_eq_prod_support,
    support_abelianConductor_eq_ramifiedPrimes] at h

/-- Explicit set-difference form of `continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_eq_mul`
over `ramifiedPrimes K L \ (primitiveArtinCharacter K L χ).conductor.support`. -/
theorem continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_eq_mul_sdiff
    [DecidableEq (HeightOneSpectrum (𝓞 K))] {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight s =
      continuedLFunctionOfWeight (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight s *
        ∏ 𝔭 ∈ ramifiedPrimes K L \ (primitiveArtinCharacter K L χ).conductor.support,
          (1 - (primitiveArtinCharacter K L χ).character.toMultiplicativeIdealWeight 𝔭.asIdeal *
            (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) := by
  rw [continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_eq_mul hχ hs,
    prod_ramifiedPrimes_eq_prod_sdiff]

/-- For `L = K(μ_m)` and `χ ≠ 1`, `cyclotomicCharacterSeriesC K L χ` coincides with
`continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight` on
`{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`. -/
theorem cyclotomicCharacterSeriesC_eq_continuedLFunctionOfWeight (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re) :
    cyclotomicCharacterSeriesC K L χ s =
      continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight s :=
  eqOn_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight hχ
    (differentiableOn_cyclotomicCharacterSeriesC K L m χ hχ)
    (fun _ hz ↦ cyclotomicCharacterSeriesC_eq_LSeries K L χ hz) hs
end AnalyticContinuation

end TauCeti.ClassFieldTheory

namespace NumberField.Chebotarev
section NonvanishingAtOneGeneral
variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [IsGalois K F]

private theorem exists_sum_galoisCharacterWeight_pow_eq' [IsMulCommutative (F ≃ₐ[K] F)]
    (P : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ψ.galoisCharacterWeight P.asIdeal ^ (j + 1) = r ∧
      (P ∈ frobeniusPrimeSet K F 1 → j = 0 → r = Nat.card (F ≃ₐ[K] F)) := by
  classical
  by_cases hP : P ∈ ramifiedPrimes K F
  · refine ⟨0, le_rfl, ?_, fun h _ ↦ absurd (Finset.mem_coe.mpr hP)
      (frobeniusPrimeSet_subset_compl_ramifiedPrimes 1 h)⟩
    simp [(MonoidHom.galoisCharacterWeight_apply_eq_zero_iff _ P).mpr hP]
  · rw [mem_ramifiedPrimes_iff, not_not] at hP
    have : P.asIdeal.IsMaximal := P.isMaximal
    refine ⟨if (artinSymbol P.asIdeal hP).out ^ (j + 1) = 1 then Nat.card (F ≃ₐ[K] F) else 0,
      by positivity, by simpa [apply_ite] using
        AlgEquiv.sum_inv_mul_galoisCharacterWeight_pow_apply_of_unramified 1 P hP (j + 1),
      fun h1 hj ↦ ?_⟩
    have hout : (artinSymbol P.asIdeal hP).out = 1 := by
      rw [← isConj_one_left, ← ConjClasses.mk_eq_mk_iff_isConj, ← ConjClasses.one_eq_mk_one,
        ← (mem_frobeniusPrimeSet_iff_artinSymbol_eq hP 1).mp h1]
      exact Quotient.out_eq _
    simp [hj, hout]

private theorem tendsto_norm_prod_LSeries_atTop' [IsMulCommutative (F ≃ₐ[K] F)] :
    Tendsto (fun σ : ℝ ↦ ‖∏ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      LSeries (normCoeff K ψ.galoisCharacterWeight.toIdealArithmeticFunction) σ‖)
      (𝓝[>] 1) atTop := by
  have hlog := Real.tendsto_log_one_div_sub_atTop 1
  have hsplit : Tendsto (fun σ : ℝ ↦ (frobeniusPrimeSet K F 1).primeIdealZetaSum σ)
      (𝓝[>] 1) atTop :=
    (((Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one _ _).mp
      (hasDirichletDensity_frobeniusPrimeSet_one K F)).pos_mul_atTop (by simp [Module.finrank_pos])
        hlog).congr' <| (hlog.eventually_gt_atTop 0).mono fun σ hσ ↦ div_mul_cancel₀ _ hσ.ne'
  choose r hr0 hr hrn using exists_sum_galoisCharacterWeight_pow_eq' (K := K) (F := F)
  let ρ : ℝ → HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun σ pe ↦
    r pe.1 pe.2 / ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ σ) ^ (pe.2 + 1) / (pe.2 + 1)
  have hρ0 (σ : ℝ) (pe) : 0 ≤ ρ σ pe := by have := hr0 pe.1 pe.2; positivity
  refine tendsto_atTop_mono' _ ?_
    (hsplit.const_mul_atTop (Nat.cast_pos.mpr Nat.card_pos : (0 : ℝ) < Nat.card (F ≃ₐ[K] F)))
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  have hs (ψ : (F ≃ₐ[K] F) →* ℂˣ) :=
    ψ.summable_idealTerm_galoisCharacterWeight (K := K) (s := σ) (by simpa using hσ)
  have hsum : HasSum (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦ ((ρ σ pe : ℝ) : ℂ))
      (∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (ψ.galoisCharacterWeight pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)) ^
          (pe.2 + 1) / ((pe.2 : ℂ) + 1)) :=
    (hasSum_sum fun (ψ : (F ≃ₐ[K] F) →* ℂˣ) _ ↦ (Complex.summable_taylorSeries_neg_log
      (ψ.galoisCharacterWeight.summable_div_of_summable_idealTerm (hs ψ))
      (ψ.galoisCharacterWeight.norm_div_lt_one_of_summable_idealTerm (hs ψ))).hasSum).congr_fun
      fun pe ↦ by simp [ρ, div_pow, ← Finset.sum_div, hr, Complex.ofReal_cpow]
  rw [← Finset.prod_congr rfl fun ψ _ ↦
      MultiplicativeIdealWeight.exp_tsum_prime_pow_eq_LSeries _ (hs ψ),
    ← Complex.exp_sum, ← hsum.tsum_eq, ← Complex.ofReal_tsum, Complex.norm_exp_ofReal,
    Set.primeIdealZetaSum_def, ← tsum_mul_left]
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine le_of_eq_of_le (tsum_congr fun P ↦ ?_) (tsum_comp_le_tsum_of_inj
    (Complex.summable_ofReal.mp hsum.summable) (hρ0 σ)
    (i := fun P : frobeniusPrimeSet K F 1 ↦ (P.1, 0)) fun P Q h ↦ Subtype.ext (congrArg Prod.fst h))
  simp [ρ, hrn P.1 0 P.2 rfl, Real.rpow_neg, div_eq_mul_inv]

/-- **General character-product nonvanishing criterion at `s = 1`**: for any finite abelian Galois
extension `F/K`, if `continuedLFunctionOfWeight ψ.galoisCharacterUnitaryWeight` is analytic at `1`
for every nontrivial `ψ ≠ 1`, then it is nonzero at `1` for every `χ ≠ 1`. -/
theorem continuedLFunctionOfWeight_galoisCharacter_one_ne_zero_of_analyticAt
    [IsMulCommutative (F ≃ₐ[K] F)]
    (hana : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ, ψ ≠ 1 →
      AnalyticAt ℂ (continuedLFunctionOfWeight ψ.galoisCharacterUnitaryWeight) 1)
    {χ : (F ≃ₐ[K] F) →* ℂˣ} (hχ : χ ≠ 1) :
    continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight 1 ≠ 0 := by
  classical
  intro h0
  have hray : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    Complex.ofReal_one ▸ Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      fun σ (hσ : 1 < σ) ↦ Complex.ofReal_injective.ne hσ.ne'
  have hfactor (ψ : (F ≃ₐ[K] F) →* ℂˣ) :
      ∃ z, Tendsto (fun σ : ℝ ↦ Pi.mulSingle (M := fun _ ↦ ℂ) 1 ((σ : ℂ) - 1) ψ *
        Pi.mulSingle (M := fun _ ↦ ℂ) χ ((σ : ℂ) - 1)⁻¹ ψ *
          LSeries (normCoeff K ψ.galoisCharacterWeight.toIdealArithmeticFunction) σ)
        (𝓝[>] 1) (𝓝 z) := by
    have hL : ∀ᶠ σ : ℝ in 𝓝[>] 1, continuedLFunctionOfWeight ψ.galoisCharacterUnitaryWeight σ =
        LSeries (normCoeff K ψ.galoisCharacterWeight.toIdealArithmeticFunction) σ :=
      eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ by
        rw [continuedLFunctionOfWeight_eq_LSeries _ (by simpa using hσ),
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MonoidHom.val_galoisCharacterUnitaryWeight]
    by_cases h1 : ψ = 1
    · subst h1
      exact ⟨_, (tendsto_sub_one_mul_LSeries_ofBadPrimes (ramifiedPrimes K F)).congr fun σ ↦ by
        simp [Ne.symm hχ]⟩
    by_cases h2 : ψ = χ
    · subst h2
      refine ⟨_, ((hasDerivAt_iff_tendsto_slope.mp (hana ψ h1).differentiableAt.hasDerivAt).comp
        hray).congr' ?_⟩
      filter_upwards [hL] with σ hσ
      simp [slope_def_field, h0, hσ, h1, div_eq_inv_mul]
    · refine ⟨_, ((hana ψ h1).continuousAt.tendsto.comp
        (hray.mono_right nhdsWithin_le_nhds)).congr' ?_⟩
      filter_upwards [hL] with σ hσ
      simp [h1, h2, hσ]
  choose z hz using hfactor
  refine not_tendsto_atTop_of_tendsto_nhds (tendsto_finsetProd Finset.univ fun ψ _ ↦ hz ψ).norm
    ((tendsto_norm_prod_LSeries_atTop' (K := K) (F := F)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  have hσ1 : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hσ.ne')
  simp [Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', hσ1]
end NonvanishingAtOneGeneral

end NumberField.Chebotarev

namespace TauCeti.ClassFieldTheory
section Nonvanishing
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

open scoped IsMulCommutative in
/-- **Nonvanishing at `s = 1` of the continued Galois `L`-function** for every `χ ≠ 1`. -/
theorem continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_one_ne_zero
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight 1 ≠ 0 :=
  continuedLFunctionOfWeight_galoisCharacter_one_ne_zero_of_analyticAt
    (fun _ hψ ↦ analyticAt_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_one hψ) hχ

/-- **Nonvanishing on `{s : ℂ | 1 ≤ s.re}` of the continued Galois `L`-function** for `χ ≠ 1`. -/
theorem continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_ne_zero
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight s ≠ 0 := by
  have hcanc := hasCancellation_galoisCharacterUnitaryWeight hχ
  have hsq : χ.galoisCharacterUnitaryWeight ^ 2 = (χ ^ 2).galoisCharacterUnitaryWeight :=
    Subtype.ext (by simp [sq, MonoidHom.galoisCharacterWeight_mul])
  by_cases hχ2 : χ ^ 2 = 1
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_one_ne_zero hχ
    · refine continuedLFunctionOfWeight_ne_zero_of_isTrivialOnGood_sq hcanc ?_ hs hs1
      rw [hsq, hχ2, MonoidHom.val_galoisCharacterUnitaryWeight, MonoidHom.galoisCharacterWeight_one]
      exact MultiplicativeIdealWeight.isTrivialOnGood_ofBadPrimes _
  · refine continuedLFunctionOfWeight_ne_zero_of_hasCancellation_sq hcanc ?_ hs
    rw [hsq]; exact hasCancellation_galoisCharacterUnitaryWeight hχ2

/-- **Nonvanishing on `{s : ℂ | 1 ≤ s.re}` of `L_cont(s, ψ_χ)`** for `χ ≠ 1`. -/
theorem continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    continuedLFunctionOfWeight
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight s ≠ 0 :=
  left_ne_zero_of_mul (continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_eq_mul hχ
    ((cancellationExponent_lt_one (K := K)).trans_le hs) ▸
      continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_ne_zero hχ hs)

/-- **Nonvanishing at `s = 1` of `L_cont(1, ψ_χ)`** for `χ ≠ 1`. -/
theorem continuedLFunctionOfWeight_primitiveArtinCharacter_one_ne_zero
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    continuedLFunctionOfWeight
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight 1 ≠ 0 :=
  continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero hχ (by norm_num)

/-- **Continuity on `{s : ℂ | 1 ≤ s.re}` of the logarithmic derivative** of `L_cont(s, ψ_χ)`. -/
theorem continuousOn_logDeriv_continuedLFunctionOfWeight_primitiveArtinCharacter
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    ContinuousOn (logDeriv (continuedLFunctionOfWeight
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight)) {s | 1 ≤ s.re} :=
  continuousOn_logDeriv_continuedLFunctionOfWeight (hasCancellation_primitiveArtinCharacter hχ)
    (fun _ hs ↦ continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero hχ hs)

/-- **Continuity on `{s : ℂ | 1 ≤ s.re}` of `logDeriv`** of the continued Galois `L`-function. -/
theorem continuousOn_logDeriv_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight
    {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    ContinuousOn (logDeriv (continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight))
      {s | 1 ≤ s.re} :=
  continuousOn_logDeriv_continuedLFunctionOfWeight (hasCancellation_galoisCharacterUnitaryWeight hχ)
    (fun _ hs ↦ continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_ne_zero hχ hs)
end Nonvanishing

section RayClassCharacterNonvanishing
variable {K : Type} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- **Nonvanishing on `{s : ℂ | 1 ≤ s.re}` for every nontrivial ray class character**
`ψ ≠ 1` in `RayClassCharacter 𝔪`. -/
theorem continuedLFunctionOfWeight_rayClassCharacter_ne_zero {ψ : RayClassCharacter 𝔪}
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    continuedLFunctionOfWeight ψ.toUnitaryIdealWeight s ≠ 0 := by
  let χ : Gal(rayClassField 𝔪 / K) →* ℂˣ := (rayClassFieldCharEquiv 𝔪).symm ψ
  have hχ : χ ≠ 1 := fun h1 ↦ hψ (by
    rw [← (rayClassFieldCharEquiv 𝔪).apply_symm_apply ψ]
    exact (congrArg (rayClassFieldCharEquiv 𝔪) h1).trans (map_one _))
  have hprim_ne : continuedLFunctionOfWeight
      (LFunctions.PrimitiveRayClassCharacter.of ψ).character.toUnitaryIdealWeight s ≠ 0 := by
    rw [← primitiveArtinCharacter_rayClassFieldCharEquiv_symm 𝔪 ψ]
    exact continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero hχ hs
  rw [RayClassCharacter.continuedLFunctionOfWeight_eq_continuedLFunctionOfWeight_of_mul
    hψ ((cancellationExponent_lt_one (K := K)).trans_le hs)]
  exact mul_ne_zero hprim_ne
    ((LFunctions.PrimitiveRayClassCharacter.of ψ).character.eulerCorrection_ne_zero 𝔪 (by linarith))

/-- **Nonvanishing at `s = 1` for every nontrivial ray class character** `ψ ≠ 1`. -/
theorem continuedLFunctionOfWeight_rayClassCharacter_one_ne_zero {ψ : RayClassCharacter 𝔪}
    (hψ : ψ ≠ 1) : continuedLFunctionOfWeight ψ.toUnitaryIdealWeight 1 ≠ 0 :=
  continuedLFunctionOfWeight_rayClassCharacter_ne_zero hψ (by norm_num)

/-- **Continuity on `{s : ℂ | 1 ≤ s.re}` of `logDeriv`** for any nontrivial
`ψ : RayClassCharacter 𝔪`. -/
theorem continuousOn_logDeriv_continuedLFunctionOfWeight_rayClassCharacter
    {ψ : RayClassCharacter 𝔪} (hψ : ψ ≠ 1) :
    ContinuousOn (logDeriv (continuedLFunctionOfWeight ψ.toUnitaryIdealWeight)) {s | 1 ≤ s.re} :=
  continuousOn_logDeriv_continuedLFunctionOfWeight
    (RayClassCharacter.hasCancellation_toUnitaryIdealWeight hψ)
    (fun _ hs ↦ continuedLFunctionOfWeight_rayClassCharacter_ne_zero hψ hs)
end RayClassCharacterNonvanishing

section Witnesses
/-- **Nontrivial Artin–Hecke `L`-function witness on `CyclotomicField 4 ℚ / ℚ`**: exhibits a
faithful nontrivial character `χ : Gal(CyclotomicField 4 ℚ / ℚ) →* ℂˣ` with conductor
`ratModulus 4 four_ne_zero`, unitary weight equal to `χ.galoisCharacterUnitaryWeight`, holomorphic
continuation on `{s : ℂ | 0 < s.re}`, and nonvanishing on `{s : ℂ | 1 ≤ s.re}` (in particular at
`s = 1`), alongside failure of `HasCancellation` for `1`. -/
theorem exists_primitiveArtinCharacter_cyclotomicFour :
    have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
    ∃ χ : Gal(CyclotomicField 4 ℚ / ℚ) →* ℂˣ, χ ≠ 1 ∧ Function.Injective χ ∧
      (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ).conductor = ratModulus 4 four_ne_zero ∧
      (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ).character.toUnitaryIdealWeight =
        χ.galoisCharacterUnitaryWeight ∧
      DifferentiableOn ℂ (continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ).character.toUnitaryIdealWeight)
        {s | 0 < s.re} ∧
      (∀ s : ℂ, 1 ≤ s.re → continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ).character.toUnitaryIdealWeight s ≠ 0) ∧
      ¬ HasCancellation
        (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) 1).character.toUnitaryIdealWeight := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
  obtain ⟨χ, _, hinj, _, _, hne1, hcond, _⟩ :=
    exists_artinHeckeCharacter_cyclotomicFour_conductor_eq_ratModulus (CyclotomicField 4 ℚ)
  have hχ : χ ≠ 1 := mt (artinHeckeCharacter_eq_one_iff ℚ (CyclotomicField 4 ℚ)).mpr hne1
  rw [conductor_artinHeckeCharacter χ
      (isFiniteOrder_artinHeckeCharacter ℚ (CyclotomicField 4 ℚ) χ),
    ← conductor_primitiveArtinCharacter] at hcond
  have hd := differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ
  rw [Module.finrank_self, Nat.cast_one, div_one, sub_self] at hd
  refine ⟨χ, hχ, hinj, hcond,
    (galoisCharacterUnitaryWeight_eq_primitiveArtinCharacter_of_injective hinj).symm,
    hd, fun _ hs ↦ continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero hχ hs, ?_⟩
  rw [toUnitaryIdealWeight_character_primitiveArtinCharacter_one]
  exact not_hasCancellation_one
end Witnesses

end TauCeti.ClassFieldTheory
