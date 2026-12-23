module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant

/-!
# Artin Hecke Characters, Class-Field Character Duality, and Conductors

For a finite abelian extension `L/K` of number fields, global reciprocity makes
`ideleClassArtinMap K L : C_K →* Gal(L/K)` surjective with open kernel `N_{L/K}(C_L)`. Pulling
`χ : Gal(L/K) →* ℂˣ` back along `ideleClassArtinMap K L` yields finite-order Hecke characters of
`K` and identifies `Gal(L/K) →* ℂˣ` with the kernel of `HeckeCharacter.baseChange L`:

1. **Artin Hecke and ray-class characters** (`artinHeckeCharacter`, `artinRayClassCharacter`):
   openness of the Artin kernel, injectivity, finite order, algebraicity, zero shift, exactness with
   `HeckeCharacter.baseChange L`, and tower compatibility along `AlgHom.restrictNormalHom`.
2. **Class-field character equivalences** (`rayClassFieldCharEquiv`, `hilbertClassFieldCharEquiv`,
   `narrowHilbertClassFieldCharEquiv`, `ringClassFieldCharEquiv`): multiplicative isomorphisms
   identifying Galois characters of class fields with characters of class and Picard groups.
3. **Artin and Hecke conductors** (`conductor_artinHeckeCharacter`,
   `conductor_artinRayClassCharacter`): equality of the Hecke/ray-class conductor of `χ` with
   `abelianConductor K L^{ker χ}` and characterization of `abelianConductor K L`.
4. **Conductor–discriminant formula** (`relDiscr_eq_finprod_finiteConductor_artinHeckeCharacter`,
   `relDiscr_rayClassField_eq_finprod_finitePart_conductor`): Hasse's formula in Hecke-character
   and ray-class-character form, plus nontrivial witnesses on `CyclotomicField 4 ℚ / ℚ`.

## Main declarations

* `TauCeti.ClassFieldTheory.artinHeckeCharacter`, `artinRayClassCharacter`: Artin pullbacks.
* `TauCeti.ClassFieldTheory.ker_baseChange_eq_range_artinHeckeCharacter`,
  `TauCeti.ClassFieldTheory.artinHeckeCharacter_comp_restrictNormalHom`: base-change exactness and
  tower compatibility (`mem_range_artinHeckeCharacter_iff`, `restrictNormalHom_ideleClassArtinMap`).
* `TauCeti.ClassFieldTheory.rayClassFieldCharEquiv`, `hilbertClassFieldCharEquiv`,
  `narrowHilbertClassFieldCharEquiv`, `ringClassFieldCharEquiv`: class-field character isomorphisms.
* `TauCeti.ClassFieldTheory.conductor_artinHeckeCharacter`, `conductor_artinRayClassCharacter`:
  equality of Hecke and Artin conductors.
* `TauCeti.ClassFieldTheory.relDiscr_eq_finprod_finiteConductor_artinHeckeCharacter`,
  `TauCeti.ClassFieldTheory.relDiscr_rayClassField_eq_finprod_finitePart_conductor`: Hasse's
  conductor–discriminant formula in Hecke-character and ray-class-character form.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped nonZeroDivisors

/-! ### Artin Hecke characters and ray-class Artin characters -/

section ArtinHeckeCharacter

variable (K : Type) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **The kernel of the global Artin map of a finite abelian extension is open**: by global
reciprocity it equals the idele-class norm group `N_{L/K}(C_L)`, which is open in `C_K`. -/
theorem isOpen_ker_ideleClassArtinMap :
    IsOpen ((ideleClassArtinMap K L).ker : Set (IdeleClassGroup (𝓞 K) K)) := by
  rw [ker_ideleClassArtinMap]
  exact isOpen_range_ideleClassNormMap K L

/-- A character pulled back along `ideleClassArtinMap K L` kills the kernel of the Artin map. -/
theorem ker_ideleClassArtinMap_le_ker_comp (χ : Gal(L/K) →* ℂˣ) :
    (ideleClassArtinMap K L).ker ≤ (χ.comp (ideleClassArtinMap K L)).ker := by
  rw [← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

/-- **The Artin Hecke character homomorphism** `(Gal(L/K) →* ℂˣ) →* HeckeCharacter K` of a finite
abelian extension `L/K` of number fields: sends `χ` to the continuous character
`χ ∘ ideleClassArtinMap K L` of `C_K`. Continuity holds since `(ideleClassArtinMap K L).ker` is
open (`isOpen_ker_ideleClassArtinMap`) and lies inside the kernel of the composite. -/
def artinHeckeCharacter : (Gal(L/K) →* ℂˣ) →* HeckeCharacter K where
  toFun χ :=
    { toMonoidHom := χ.comp (ideleClassArtinMap K L)
      continuous_toFun := MonoidHom.continuous_of_isOpen_ker _
        (Subgroup.isOpen_mono (ker_ideleClassArtinMap_le_ker_comp K L χ)
          (isOpen_ker_ideleClassArtinMap K L)) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `artinHeckeCharacter K L χ`. -/
theorem artinHeckeCharacter_def (χ : Gal(L/K) →* ℂˣ) :
    artinHeckeCharacter K L χ =
      ⟨χ.comp (ideleClassArtinMap K L),
        MonoidHom.continuous_of_isOpen_ker _
          (Subgroup.isOpen_mono (ker_ideleClassArtinMap_le_ker_comp K L χ)
            (isOpen_ker_ideleClassArtinMap K L))⟩ :=
  (rfl)

/-- Evaluation of `artinHeckeCharacter K L χ` at an idele class `c` is
`χ (ideleClassArtinMap K L c)`. -/
@[simp]
theorem artinHeckeCharacter_apply (χ : Gal(L/K) →* ℂˣ) (c : IdeleClassGroup (𝓞 K) K) :
    artinHeckeCharacter K L χ c = χ (ideleClassArtinMap K L c) :=
  (rfl)

/-- Underlying monoid homomorphism of `artinHeckeCharacter K L χ`. -/
@[simp]
theorem toMonoidHom_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter K L χ : IdeleClassGroup (𝓞 K) K →* ℂˣ) =
      χ.comp (ideleClassArtinMap K L) :=
  (rfl)

/-- **Artin pullback to Hecke characters is injective**, because `ideleClassArtinMap K L` is
surjective. -/
theorem artinHeckeCharacter_injective : Function.Injective (artinHeckeCharacter K L) := by
  intro χ ψ h
  refine MonoidHom.ext fun σ ↦ ?_
  obtain ⟨c, rfl⟩ := ideleClassArtinMap_surjective K L σ
  exact DFunLike.congr_fun h c

/-- `artinHeckeCharacter K L χ = 1` if and only if `χ = 1`. -/
@[simp]
theorem artinHeckeCharacter_eq_one_iff {χ : Gal(L/K) →* ℂˣ} :
    artinHeckeCharacter K L χ = 1 ↔ χ = 1 :=
  (artinHeckeCharacter_injective K L).eq_iff' (map_one _)

/-- **Every Artin Hecke character has finite order**, since `Gal(L/K)` is finite. -/
theorem isFiniteOrder_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter K L χ).IsFiniteOrder :=
  (artinHeckeCharacter K L).isOfFinOrder (isOfFinOrder_of_finite χ)

/-- **The order of `artinHeckeCharacter K L χ` divides `#Gal(L/K)`**: by Lagrange's theorem on
`Gal(L/K)`, raising `χ` to `Nat.card Gal(L/K)` kills `χ` and hence its Artin Hecke pullback. -/
theorem orderOf_artinHeckeCharacter_dvd_card (χ : Gal(L/K) →* ℂˣ) :
    orderOf (artinHeckeCharacter K L χ) ∣ Nat.card Gal(L/K) := by
  refine orderOf_dvd_iff_pow_eq_one.mpr ?_
  rw [← map_pow]
  have hpow : χ ^ Nat.card Gal(L/K) = 1 := by
    ext σ
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one', map_one]
  rw [hpow, map_one]

/-- **The order of `artinHeckeCharacter K L χ` divides `[L : K]`**. -/
theorem orderOf_artinHeckeCharacter_dvd_finrank (χ : Gal(L/K) →* ℂˣ) :
    orderOf (artinHeckeCharacter K L χ) ∣ Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact orderOf_artinHeckeCharacter_dvd_card K L χ

/-- **Every Artin Hecke character is algebraic** (of Weil type `A₀`), being of finite order. -/
theorem isAlgebraic_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter K L χ).IsAlgebraic :=
  HeckeCharacter.isAlgebraic_of_isFiniteOrder (isFiniteOrder_artinHeckeCharacter K L χ)

/-- **Every Artin Hecke character is unitary** (`shift = 0`), since its values are roots of
unity. -/
@[simp]
theorem shift_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter K L χ).shift = 0 :=
  HeckeCharacter.shift_eq_zero_of_isOfFinOrder (isFiniteOrder_artinHeckeCharacter K L χ)

/-- **Characterization of the image of `artinHeckeCharacter`**: a Hecke character `ψ` of `K` comes
from a character of `Gal(L/K)` if and only if `ψ` is trivial on the idele-class norm group
`N_{L/K}(C_L)`. -/
theorem mem_range_artinHeckeCharacter_iff {ψ : HeckeCharacter K} :
    ψ ∈ (artinHeckeCharacter K L).range ↔
      (ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ≤
        (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨χ, rfl⟩ c hc
    rw [← ker_ideleClassArtinMap] at hc
    rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, artinHeckeCharacter_apply,
      MonoidHom.mem_ker.mp hc, map_one]
  · rw [← ker_ideleClassArtinMap] at h
    refine ⟨(ideleClassArtinMap K L).liftOfSurjective (ideleClassArtinMap_surjective K L)
      ⟨(ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ), h⟩, ContinuousMonoidHom.ext fun c ↦ ?_⟩
    rw [artinHeckeCharacter_apply]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c

omit [IsAbelianGalois K L] in
/-- Any monoid homomorphism `ψ : C_K →* ℂˣ` vanishing on `N_{L/K}(C_L)` automatically has open
kernel in `C_K`, since `N_{L/K}(C_L)` is open. -/
theorem isOpen_ker_of_range_ideleClassNormMap_le
    {ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ}
    (h : (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ≤ ψ.ker) :
    IsOpen (ψ.ker : Set (IdeleClassGroup (𝓞 K) K)) :=
  Subgroup.isOpen_mono h (isOpen_range_ideleClassNormMap K L)

/-- Any Hecke character `ψ : HeckeCharacter K` vanishing on `N_{L/K}(C_L)` has finite order dividing
`[L : K]`. -/
theorem orderOf_dvd_finrank_of_range_ideleClassNormMap_le {ψ : HeckeCharacter K}
    (h : (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ≤
      (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker) :
    orderOf ψ ∣ Module.finrank K L := by
  obtain ⟨χ, rfl⟩ := (mem_range_artinHeckeCharacter_iff K L).mpr h
  exact orderOf_artinHeckeCharacter_dvd_finrank K L χ

/-- **Base change to `L` kills every Artin Hecke character of `L/K`**, since norms from `C_L` lie
in the kernel of `ideleClassArtinMap K L`. -/
@[simp]
theorem baseChange_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ) :
    HeckeCharacter.baseChange L (artinHeckeCharacter K L χ) = 1 := by
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  have hc : ideleClassNormMap K L c ∈ (ideleClassArtinMap K L).ker := by
    rw [ker_ideleClassArtinMap]
    exact ⟨c, rfl⟩
  rw [HeckeCharacter.baseChange_apply, artinHeckeCharacter_apply, MonoidHom.mem_ker.mp hc,
    map_one, ContinuousMonoidHom.coe_one, Pi.one_apply]

/-- **Exactness of `1 → (Gal(L/K) →* ℂˣ) → HeckeCharacter K → HeckeCharacter L`**: the kernel of
`HeckeCharacter.baseChange L` is precisely the range of `artinHeckeCharacter K L`. -/
theorem ker_baseChange_eq_range_artinHeckeCharacter :
    (HeckeCharacter.baseChange (K := K) L).ker = (artinHeckeCharacter K L).range := by
  ext ψ
  rw [MonoidHom.mem_ker, mem_range_artinHeckeCharacter_iff, ContinuousMonoidHom.ext_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hc
    simpa [HeckeCharacter.baseChange_apply] using h x
  · simpa [HeckeCharacter.baseChange_apply] using MonoidHom.mem_ker.mp (h ⟨c, rfl⟩)

/-- A Hecke character `ψ` of `K` has trivial base change to a finite abelian extension `L` if and
only if `ψ` is an Artin Hecke character of `L/K`. -/
theorem baseChange_eq_one_iff_mem_range_artinHeckeCharacter {ψ : HeckeCharacter K} :
    HeckeCharacter.baseChange L ψ = 1 ↔ ψ ∈ (artinHeckeCharacter K L).range := by
  rw [← MonoidHom.mem_ker, ker_baseChange_eq_range_artinHeckeCharacter]

/-- **Tower compatibility of the abelian global Artin map**: for a `K`-algebra homomorphism
`f : M →ₐ[K] L` between finite abelian extensions of `K`, restricting the Artin symbol of `c ∈ C_K`
along `f` yields the Artin symbol of `c` in `Gal(M/K)`. -/
theorem restrictNormalHom_ideleClassArtinMap {M : Type*} [Field M] [NumberField M]
    [Algebra K M] [IsAbelianGalois K M] (f : M →ₐ[K] L) (c : IdeleClassGroup (𝓞 K) K) :
    f.restrictNormalHom (ideleClassArtinMap K L c) = ideleClassArtinMap K M c := by
  apply Group.Abelianization.of_injective
  rw [← Group.Abelianization.map_of, of_ideleClassArtinMap K L IsSepClosed.lift,
    of_ideleClassArtinMap K M (IsSepClosed.lift.comp f), ← globalArtinMap_comp K L f]
  rfl

/-- **Inflation invariance of Artin Hecke characters in towers**: inflating a character
`χ : Gal(M/K) →* ℂˣ` along `f.restrictNormalHom : Gal(L/K) →* Gal(M/K)` produces the same Hecke
character of `K` as `artinHeckeCharacter K M χ`. -/
@[simp]
theorem artinHeckeCharacter_comp_restrictNormalHom {M : Type*} [Field M] [NumberField M]
    [Algebra K M] [IsAbelianGalois K M] (f : M →ₐ[K] L) (χ : Gal(M/K) →* ℂˣ) :
    artinHeckeCharacter K L (χ.comp f.restrictNormalHom) = artinHeckeCharacter K M χ := by
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  rw [artinHeckeCharacter_apply, MonoidHom.comp_apply, restrictNormalHom_ideleClassArtinMap,
    artinHeckeCharacter_apply]

end ArtinHeckeCharacter

section ArtinRayClassCharacter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

/-- **The ray-class Artin character homomorphism** `(Gal(L/K) →* ℂˣ) →* RayClassCharacter 𝔪` for
a modulus `𝔪` admissible for `L/K`: pulls a Galois character `χ` back along the ray-class Artin
surjection `rayClassArtinMap 𝔪 h : Cl_𝔪 →* Gal(L/K)`. -/
def artinRayClassCharacter {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪) :
    (Gal(L/K) →* ℂˣ) →* RayClassCharacter 𝔪 :=
  (rayClassArtinMap 𝔪 h).compHom'

/-- Definitional expansion of `artinRayClassCharacter h`. -/
theorem artinRayClassCharacter_def {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪) :
    artinRayClassCharacter h = (rayClassArtinMap 𝔪 h).compHom' :=
  (rfl)

/-- Evaluation of `artinRayClassCharacter h χ` at a ray class `x` is
`χ (rayClassArtinMap 𝔪 h x)`. -/
@[simp]
theorem artinRayClassCharacter_apply {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (χ : Gal(L/K) →* ℂˣ) (x : RayClassGroup 𝔪) :
    artinRayClassCharacter h χ x = χ (rayClassArtinMap 𝔪 h x) :=
  (rfl)

/-- **Pullback to ray class characters at an admissible modulus is injective**, because
`rayClassArtinMap 𝔪 h` is surjective. -/
theorem artinRayClassCharacter_injective {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪) :
    Function.Injective (artinRayClassCharacter h) := by
  intro χ ψ hχψ
  refine MonoidHom.ext fun σ ↦ ?_
  obtain ⟨x, rfl⟩ := rayClassArtinMap_surjective h σ
  exact DFunLike.congr_fun hχψ x

/-- `artinRayClassCharacter h χ = 1` if and only if `χ = 1`. -/
@[simp]
theorem artinRayClassCharacter_eq_one_iff {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    {χ : Gal(L/K) →* ℂˣ} :
    artinRayClassCharacter h χ = 1 ↔ χ = 1 :=
  (artinRayClassCharacter_injective h).eq_iff' (map_one _)

/-- **Compatibility of ray-class and idelic Artin characters**: pulling `artinRayClassCharacter h χ`
back to `C_K` via `HeckeCharacter.ofRayClassCharacter 𝔪` recovers `artinHeckeCharacter K L χ`. -/
@[simp]
theorem ofRayClassCharacter_artinRayClassCharacter {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(L/K) →* ℂˣ) :
    HeckeCharacter.ofRayClassCharacter 𝔪 (artinRayClassCharacter h χ) =
      artinHeckeCharacter K L χ := by
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  rw [HeckeCharacter.ofRayClassCharacter_apply, artinRayClassCharacter_apply,
    rayClassArtinMap_rayClassQuotient, artinHeckeCharacter_apply]

/-- **Change-of-modulus compatibility for `artinRayClassCharacter`**: inducing the ray-class Artin
character of `χ` along `h : 𝔪 ∣ 𝔫` gives the ray-class Artin character at `𝔫`. -/
@[simp]
theorem artinRayClassCharacter_induced {𝔪 𝔫 : Modulus K} (h𝔪 : IsAdmissibleModulus K L 𝔪)
    (h : 𝔪 ∣ 𝔫) (χ : Gal(L/K) →* ℂˣ) :
    (artinRayClassCharacter h𝔪 χ).induced h =
      artinRayClassCharacter (h𝔪.of_dvd h) χ := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔫 x
  rw [RayClassCharacter.induced_apply, classMap_rayClassQuotient,
    artinRayClassCharacter_apply, rayClassArtinMap_rayClassQuotient,
    artinRayClassCharacter_apply, rayClassArtinMap_rayClassQuotient]

/-- A ray class character of an admissible modulus `𝔪` lies in the range of
`artinRayClassCharacter h` if and only if it kills the kernel of `rayClassArtinMap 𝔪 h`. -/
theorem mem_range_artinRayClassCharacter_iff {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    {η : RayClassCharacter 𝔪} :
    η ∈ (artinRayClassCharacter h).range ↔ (rayClassArtinMap 𝔪 h).ker ≤ η.ker := by
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨χ, rfl⟩ x hx
    rw [MonoidHom.mem_ker, artinRayClassCharacter_apply, MonoidHom.mem_ker.mp hx, map_one]
  · refine ⟨(rayClassArtinMap 𝔪 h).liftOfSurjective (rayClassArtinMap_surjective h) ⟨η, hker⟩,
      MonoidHom.ext fun x ↦ ?_⟩
    rw [artinRayClassCharacter_apply]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- **Evaluation of `artinRayClassCharacter` on integral ideals prime to `𝔪`**: agrees with `χ`
evaluated on the ideal-theoretic Artin automorphism `artinHomAway`. -/
theorem onIdeals_artinRayClassCharacter {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (χ : Gal(L/K) →* ℂˣ) (I : integralIdealsPrimeTo 𝔪) :
    (artinRayClassCharacter h χ).onIdeals I =
      χ (NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois 𝔪.support
        h.isUnramifiedAway
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I)) := by
  rw [RayClassCharacter.onIdeals_apply, artinRayClassCharacter_apply, idealClass_apply,
    rayClassArtinMap_rayClassMk]

/-- **Local uniformizer evaluation of `artinHeckeCharacter`**: at a finite place `v` outside the
support of an admissible modulus `𝔪`, the `v`-component of `artinHeckeCharacter K L χ` sends any
uniformizer `π` of `K_v` to the value of `artinRayClassCharacter h χ` on `v.asIdeal`. -/
theorem finiteComponent_artinHeckeCharacter_of_isUniformizer {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(L/K) →* ℂˣ)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support)
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) :
    (artinHeckeCharacter K L χ).finiteComponent v π =
      (artinRayClassCharacter h χ).onIdeals
        ⟨v.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩ := by
  rw [← ofRayClassCharacter_artinRayClassCharacter h χ,
    HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer _ hv hπ]

omit [IsAbelianGalois K L] in
/-- **Admissibility descent along a `K`-algebra homomorphism**: if `𝔪` is admissible for `L/K` and
`f : M →ₐ[K] L` maps `M` into `L`, then `𝔪` is also admissible for `M/K`. -/
theorem IsAdmissibleModulus.of_algHom {M : Type} [Field M] [NumberField M] [Algebra K M]
    (f : M →ₐ[K] L) {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪) :
    IsAdmissibleModulus K M 𝔪 :=
  isAdmissibleModulus_iff.mpr
    ((isAdmissibleModulus_iff.mp h).trans (range_ideleClassNormMap_le_of_algHom f))

/-- **Tower compatibility of the ray-class Artin map**: for `f : M →ₐ[K] L` between finite abelian
extensions of `K` and a modulus `𝔪` admissible for `L/K`, restricting `rayClassArtinMap 𝔪 h x`
along `f` gives `rayClassArtinMap 𝔪 (h.of_algHom f) x`. -/
theorem restrictNormalHom_rayClassArtinMap {M : Type} [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (f : M →ₐ[K] L) {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (x : RayClassGroup 𝔪) :
    f.restrictNormalHom (rayClassArtinMap 𝔪 h x) = rayClassArtinMap 𝔪 (h.of_algHom f) x := by
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔪 x
  rw [rayClassArtinMap_rayClassQuotient, restrictNormalHom_ideleClassArtinMap K L f c,
    rayClassArtinMap_rayClassQuotient]

/-- **Inflation invariance of ray-class Artin characters in towers**: for `f : M →ₐ[K] L` between
finite abelian extensions of `K` and a modulus `𝔪` admissible for `L/K`, inflating a character
`χ : Gal(M/K) →* ℂˣ` via `f.restrictNormalHom` gives `artinRayClassCharacter (h.of_algHom f) χ`. -/
@[simp]
theorem artinRayClassCharacter_comp_restrictNormalHom {M : Type} [Field M] [NumberField M]
    [Algebra K M] [IsAbelianGalois K M] (f : M →ₐ[K] L) {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(M/K) →* ℂˣ) :
    artinRayClassCharacter h (χ.comp f.restrictNormalHom) =
      artinRayClassCharacter (h.of_algHom f) χ := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [artinRayClassCharacter_apply, MonoidHom.comp_apply, restrictNormalHom_rayClassArtinMap,
    artinRayClassCharacter_apply]

end ArtinRayClassCharacter

/-! ### Canonical character-group equivalences for class fields -/

section ClassFieldCharacterEquivalences

variable {K : Type} [Field K] [NumberField K]

/-- **Character-group reciprocity for the ray class field**: precomposition with
`rayClassArtinEquiv 𝔪 : Cl_𝔪 ≃* Gal(rayClassField 𝔪/K)` identifies complex Galois characters of the
ray class field of `𝔪` with `RayClassCharacter 𝔪`. -/
def rayClassFieldCharEquiv (𝔪 : Modulus K) :
    (Gal(rayClassField 𝔪/K) →* ℂˣ) ≃* RayClassCharacter 𝔪 :=
  (MulEquiv.monoidHomCongrLeft (rayClassArtinEquiv 𝔪)).symm

/-- Definitional expansion of `rayClassFieldCharEquiv 𝔪`. -/
theorem rayClassFieldCharEquiv_def (𝔪 : Modulus K) :
    rayClassFieldCharEquiv 𝔪 = (MulEquiv.monoidHomCongrLeft (rayClassArtinEquiv 𝔪)).symm :=
  (rfl)

/-- Forward evaluation of `rayClassFieldCharEquiv 𝔪` at `χ` and `x`. -/
@[simp]
theorem rayClassFieldCharEquiv_apply (𝔪 : Modulus K)
    (χ : Gal(rayClassField 𝔪/K) →* ℂˣ) (x : RayClassGroup 𝔪) :
    rayClassFieldCharEquiv 𝔪 χ x = χ (rayClassArtinEquiv 𝔪 x) :=
  (rfl)

/-- Inverse evaluation of `rayClassFieldCharEquiv 𝔪` at `η` and `σ`. -/
@[simp]
theorem rayClassFieldCharEquiv_symm_apply (𝔪 : Modulus K)
    (η : RayClassCharacter 𝔪) (σ : Gal(rayClassField 𝔪/K)) :
    (rayClassFieldCharEquiv 𝔪).symm η σ = η ((rayClassArtinEquiv 𝔪).symm σ) :=
  (rfl)

/-- On every Galois character `χ`, `rayClassFieldCharEquiv 𝔪 χ` agrees with
`artinRayClassCharacter` for `isAdmissibleModulus_rayClassField 𝔪`. -/
theorem rayClassFieldCharEquiv_eq_artinRayClassCharacter (𝔪 : Modulus K)
    (χ : Gal(rayClassField 𝔪/K) →* ℂˣ) :
    rayClassFieldCharEquiv 𝔪 χ =
      artinRayClassCharacter (isAdmissibleModulus_rayClassField 𝔪) χ :=
  MonoidHom.ext fun x ↦ by
    rw [rayClassFieldCharEquiv_apply, rayClassArtinEquiv_apply, artinRayClassCharacter_apply]

/-- As a monoid homomorphism, `rayClassFieldCharEquiv 𝔪` agrees with `artinRayClassCharacter` for
`isAdmissibleModulus_rayClassField 𝔪`. -/
theorem toMonoidHom_rayClassFieldCharEquiv (𝔪 : Modulus K) :
    (rayClassFieldCharEquiv 𝔪).toMonoidHom =
      artinRayClassCharacter (isAdmissibleModulus_rayClassField 𝔪) :=
  MonoidHom.ext (rayClassFieldCharEquiv_eq_artinRayClassCharacter 𝔪)

/-- Pulling `rayClassFieldCharEquiv 𝔪 χ` back to `HeckeCharacter K` gives the Artin Hecke character
of `χ` on `rayClassField 𝔪`. -/
@[simp]
theorem ofRayClassCharacter_rayClassFieldCharEquiv (𝔪 : Modulus K)
    (χ : Gal(rayClassField 𝔪/K) →* ℂˣ) :
    HeckeCharacter.ofRayClassCharacter 𝔪 (rayClassFieldCharEquiv 𝔪 χ) =
      artinHeckeCharacter K (rayClassField 𝔪) χ := by
  rw [rayClassFieldCharEquiv_eq_artinRayClassCharacter,
    ofRayClassCharacter_artinRayClassCharacter]

/-- The inverse character equivalence `(rayClassFieldCharEquiv 𝔪).symm` sends `η` to a Galois
character whose Artin Hecke character equals `HeckeCharacter.ofRayClassCharacter 𝔪 η`. -/
@[simp]
theorem artinHeckeCharacter_rayClassFieldCharEquiv_symm (𝔪 : Modulus K)
    (η : RayClassCharacter 𝔪) :
    artinHeckeCharacter K (rayClassField 𝔪) ((rayClassFieldCharEquiv 𝔪).symm η) =
      HeckeCharacter.ofRayClassCharacter 𝔪 η := by
  rw [← ofRayClassCharacter_rayClassFieldCharEquiv, MulEquiv.apply_symm_apply]

variable (K) in
/-- **Character-group reciprocity for the Hilbert class field**: precomposition with
`hilbertClassArtinEquiv K : ClassGroup (𝓞 K) ≃* Gal(hilbertClassField K/K)` identifies complex
Galois characters of the Hilbert class field with ideal-class characters of `K`. -/
def hilbertClassFieldCharEquiv :
    (Gal(hilbertClassField K/K) →* ℂˣ) ≃* (ClassGroup (𝓞 K) →* ℂˣ) :=
  (MulEquiv.monoidHomCongrLeft (hilbertClassArtinEquiv K)).symm

/-- Definitional expansion of `hilbertClassFieldCharEquiv K`. -/
theorem hilbertClassFieldCharEquiv_def :
    hilbertClassFieldCharEquiv K =
      (MulEquiv.monoidHomCongrLeft (hilbertClassArtinEquiv K)).symm :=
  (rfl)

/-- Forward evaluation of `hilbertClassFieldCharEquiv K` at `χ` and `x`. -/
@[simp]
theorem hilbertClassFieldCharEquiv_apply (χ : Gal(hilbertClassField K/K) →* ℂˣ)
    (x : ClassGroup (𝓞 K)) :
    hilbertClassFieldCharEquiv K χ x = χ (hilbertClassArtinEquiv K x) :=
  (rfl)

/-- Inverse evaluation of `hilbertClassFieldCharEquiv K` at `η` and `σ`. -/
@[simp]
theorem hilbertClassFieldCharEquiv_symm_apply (η : ClassGroup (𝓞 K) →* ℂˣ)
    (σ : Gal(hilbertClassField K/K)) :
    (hilbertClassFieldCharEquiv K).symm η σ = η ((hilbertClassArtinEquiv K).symm σ) :=
  (rfl)

/-- Transporting `hilbertClassFieldCharEquiv K χ` along `oneEquivClassGroup` gives the ray class
character at the trivial modulus `Modulus.one K`. -/
theorem hilbertClassFieldCharEquiv_comp_oneEquivClassGroup
    (χ : Gal(hilbertClassField K/K) →* ℂˣ) :
    (hilbertClassFieldCharEquiv K χ).comp ↑(oneEquivClassGroup (K := K)) =
      rayClassFieldCharEquiv (Modulus.one K) χ := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, hilbertClassFieldCharEquiv_apply,
    hilbertClassArtinEquiv_oneEquivClassGroup, rayClassFieldCharEquiv_apply]

/-- Pulling an ideal-class character obtained from `hilbertClassFieldCharEquiv K χ` back through
`Modulus.one K` yields `artinHeckeCharacter K (hilbertClassField K) χ`. -/
@[simp]
theorem ofRayClassCharacter_hilbertClassFieldCharEquiv
    (χ : Gal(hilbertClassField K/K) →* ℂˣ) :
    HeckeCharacter.ofRayClassCharacter (Modulus.one K)
        ((hilbertClassFieldCharEquiv K χ).comp ↑(oneEquivClassGroup (K := K))) =
      artinHeckeCharacter K (hilbertClassField K) χ := by
  rw [hilbertClassFieldCharEquiv_comp_oneEquivClassGroup,
    ofRayClassCharacter_rayClassFieldCharEquiv]

variable (K) in
/-- **Character-group reciprocity for the narrow Hilbert class field**: precomposition with
`narrowHilbertClassArtinEquiv K : NarrowClassGroup K ≃* Gal(narrowHilbertClassField K/K)`
identifies complex Galois characters of the narrow Hilbert class field with characters of the
narrow class group of `K`. -/
def narrowHilbertClassFieldCharEquiv :
    (Gal(narrowHilbertClassField K/K) →* ℂˣ) ≃* (NarrowClassGroup K →* ℂˣ) :=
  (MulEquiv.monoidHomCongrLeft (narrowHilbertClassArtinEquiv K)).symm

/-- Definitional expansion of `narrowHilbertClassFieldCharEquiv K`. -/
theorem narrowHilbertClassFieldCharEquiv_def :
    narrowHilbertClassFieldCharEquiv K =
      (MulEquiv.monoidHomCongrLeft (narrowHilbertClassArtinEquiv K)).symm :=
  (rfl)

/-- Forward evaluation of `narrowHilbertClassFieldCharEquiv K` at `χ` and `x`. -/
@[simp]
theorem narrowHilbertClassFieldCharEquiv_apply
    (χ : Gal(narrowHilbertClassField K/K) →* ℂˣ) (x : NarrowClassGroup K) :
    narrowHilbertClassFieldCharEquiv K χ x = χ (narrowHilbertClassArtinEquiv K x) :=
  (rfl)

/-- Inverse evaluation of `narrowHilbertClassFieldCharEquiv K` at `η` and `σ`. -/
@[simp]
theorem narrowHilbertClassFieldCharEquiv_symm_apply (η : NarrowClassGroup K →* ℂˣ)
    (σ : Gal(narrowHilbertClassField K/K)) :
    (narrowHilbertClassFieldCharEquiv K).symm η σ =
      η ((narrowHilbertClassArtinEquiv K).symm σ) :=
  (rfl)

/-- Transporting `narrowHilbertClassFieldCharEquiv K χ` along `narrowEquivNarrowClassGroup` gives
the ray class character at `narrowModulus K`. -/
theorem narrowHilbertClassFieldCharEquiv_comp_narrowEquivNarrowClassGroup
    (χ : Gal(narrowHilbertClassField K/K) →* ℂˣ) :
    (narrowHilbertClassFieldCharEquiv K χ).comp ↑(narrowEquivNarrowClassGroup (K := K)) =
      rayClassFieldCharEquiv (narrowModulus K) χ := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, narrowHilbertClassFieldCharEquiv_apply,
    narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup, rayClassFieldCharEquiv_apply]

/-- Pulling a narrow-class character obtained from `narrowHilbertClassFieldCharEquiv K χ` back
through `narrowModulus K` yields `artinHeckeCharacter K (narrowHilbertClassField K) χ`. -/
@[simp]
theorem ofRayClassCharacter_narrowHilbertClassFieldCharEquiv
    (χ : Gal(narrowHilbertClassField K/K) →* ℂˣ) :
    HeckeCharacter.ofRayClassCharacter (narrowModulus K)
        ((narrowHilbertClassFieldCharEquiv K χ).comp ↑(narrowEquivNarrowClassGroup (K := K))) =
      artinHeckeCharacter K (narrowHilbertClassField K) χ := by
  rw [narrowHilbertClassFieldCharEquiv_comp_narrowEquivNarrowClassGroup,
    ofRayClassCharacter_rayClassFieldCharEquiv]

/-- **Character-group reciprocity for the ring class field of an order**: precomposition with
`ringClassArtinEquiv O : Pic O ≃* Gal(ringClassField O/K)` identifies complex Galois characters of
`ringClassField O` with characters of the Picard group `Pic O`. -/
def ringClassFieldCharEquiv (O : NumberFieldOrder K) :
    (Gal(ringClassField O/K) →* ℂˣ) ≃* (Pic O →* ℂˣ) :=
  (MulEquiv.monoidHomCongrLeft (ringClassArtinEquiv O)).symm

/-- Definitional expansion of `ringClassFieldCharEquiv O`. -/
theorem ringClassFieldCharEquiv_def (O : NumberFieldOrder K) :
    ringClassFieldCharEquiv O = (MulEquiv.monoidHomCongrLeft (ringClassArtinEquiv O)).symm :=
  (rfl)

/-- Forward evaluation of `ringClassFieldCharEquiv O` at `χ` and `x`. -/
@[simp]
theorem ringClassFieldCharEquiv_apply (O : NumberFieldOrder K)
    (χ : Gal(ringClassField O/K) →* ℂˣ) (x : Pic O) :
    ringClassFieldCharEquiv O χ x = χ (ringClassArtinEquiv O x) :=
  (rfl)

/-- Inverse evaluation of `ringClassFieldCharEquiv O` at `η` and `σ`. -/
@[simp]
theorem ringClassFieldCharEquiv_symm_apply (O : NumberFieldOrder K)
    (η : Pic O →* ℂˣ) (σ : Gal(ringClassField O/K)) :
    (ringClassFieldCharEquiv O).symm η σ = η ((ringClassArtinEquiv O).symm σ) :=
  (rfl)

/-- Pulling `ringClassFieldCharEquiv O χ` back along the congruence surjection `O.rayClassToPic`
gives the ray-class Artin character at `O.conductorModulus`. -/
theorem ringClassFieldCharEquiv_comp_rayClassToPic (O : NumberFieldOrder K)
    (χ : Gal(ringClassField O/K) →* ℂˣ) :
    (ringClassFieldCharEquiv O χ).comp O.rayClassToPic =
      artinRayClassCharacter (isAdmissibleModulus_ringClassField O) χ := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, ringClassFieldCharEquiv_apply, ringClassArtinEquiv_rayClassToPic,
    artinRayClassCharacter_apply]

/-- Pulling `ringClassFieldCharEquiv O χ` back to `HeckeCharacter K` along `O.rayClassToPic`
yields `artinHeckeCharacter K (ringClassField O) χ`. -/
@[simp]
theorem ofRayClassCharacter_ringClassFieldCharEquiv (O : NumberFieldOrder K)
    (χ : Gal(ringClassField O/K) →* ℂˣ) :
    HeckeCharacter.ofRayClassCharacter O.conductorModulus
        ((ringClassFieldCharEquiv O χ).comp O.rayClassToPic) =
      artinHeckeCharacter K (ringClassField O) χ := by
  rw [ringClassFieldCharEquiv_comp_rayClassToPic, ofRayClassCharacter_artinRayClassCharacter]

end ClassFieldCharacterEquivalences

/-! ### Equality of Artin subextension conductors and Hecke conductors -/

section Conductors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

omit [IsAbelianGalois K L] in
/-- `K`-isomorphic extensions of `K` have the same `abelianConductor`. -/
theorem abelianConductor_eq_of_algEquiv {M : Type} [Field M] [NumberField M] [Algebra K M]
    (e : L ≃ₐ[K] M) :
    abelianConductor K L = abelianConductor K M := by
  refine Modulus.dvd_antisymm ?_ ?_
  · rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff,
      range_ideleClassNormMap_eq_of_algEquiv e, ← isAdmissibleModulus_iff]
    exact isAdmissibleModulus_abelianConductor K M
  · rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff,
      ← range_ideleClassNormMap_eq_of_algEquiv e, ← isAdmissibleModulus_iff]
    exact isAdmissibleModulus_abelianConductor K L

omit [IsAbelianGalois K L] in
/-- The abelian conductor of the fixed field of `⊥ ≤ Gal(L/K)` equals `abelianConductor K L`. -/
@[simp]
theorem abelianConductor_fixedField_bot :
    abelianConductor K (IntermediateField.fixedField (⊥ : Subgroup Gal(L/K))) =
      abelianConductor K L :=
  abelianConductor_eq_of_algEquiv
    ((IntermediateField.equivOfEq IntermediateField.fixedField_bot).trans
      IntermediateField.topEquiv)

omit [IsAbelianGalois K L] in
/-- For a finite Galois extension `L / K`, the abelian conductor of the fixed field of
`⊤ ≤ Gal(L/K)` is the trivial modulus `Modulus.one K`. -/
@[simp]
theorem abelianConductor_fixedField_top [IsGalois K L] :
    abelianConductor K (IntermediateField.fixedField (⊤ : Subgroup Gal(L/K))) =
      Modulus.one K := by
  have htop : IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup]
  rw [abelianConductor_eq_of_algEquiv
    ((IntermediateField.equivOfEq htop).trans (IntermediateField.botEquiv K L)),
    abelianConductor_self]

/-- **The idele-class norm group of a fixed field is the Artin preimage of the subgroup**: for any
subgroup `H ≤ Gal(L/K)` of a finite abelian extension `L/K`, the norm group `N_{L^H/K}(C_{L^H})` is
`H.comap (ideleClassArtinMap K L)`. -/
theorem range_ideleClassNormMap_fixedField_eq_comap (H : Subgroup Gal(L/K)) :
    (ideleClassNormMap K (IntermediateField.fixedField H) :
        IdeleClassGroup (𝓞 (IntermediateField.fixedField H)) (IntermediateField.fixedField H) →*
          IdeleClassGroup (𝓞 K) K).range =
      H.comap (ideleClassArtinMap K L) := by
  have : IsAbelianGalois K (IntermediateField.fixedField H) :=
    IsAbelianGalois.tower_bot K (IntermediateField.fixedField H) L
  rw [← ker_ideleClassArtinMap K (IntermediateField.fixedField H)]
  ext c
  rw [MonoidHom.mem_ker, Subgroup.mem_comap,
    ← restrictNormalHom_ideleClassArtinMap K L (IntermediateField.fixedField H).val c,
    IntermediateField.restrictNormalHom_val, ← MonoidHom.mem_ker,
    IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]

/-- **The norm group of the cyclic subextension `L^{ker χ}` cut out by `χ` equals the kernel of
`artinHeckeCharacter K L χ`.** -/
theorem range_ideleClassNormMap_fixedField_ker (χ : Gal(L/K) →* ℂˣ) :
    (ideleClassNormMap K (IntermediateField.fixedField χ.ker) :
        IdeleClassGroup (𝓞 (IntermediateField.fixedField χ.ker))
          (IntermediateField.fixedField χ.ker) →* IdeleClassGroup (𝓞 K) K).range =
      (artinHeckeCharacter K L χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker := by
  rw [range_ideleClassNormMap_fixedField_eq_comap, MonoidHom.comap_ker,
    toMonoidHom_artinHeckeCharacter]

/-- **Admissibility for `L^{ker χ}` is ray-class representability of `artinHeckeCharacter`**: a
modulus `𝔫` of `K` is admissible for `L^{ker χ} / K` if and only if `artinHeckeCharacter K L χ` lies
in the range of `HeckeCharacter.ofRayClassCharacter 𝔫`. -/
theorem isAdmissibleModulus_fixedField_ker_iff (χ : Gal(L/K) →* ℂˣ) (𝔫 : Modulus K) :
    IsAdmissibleModulus K (IntermediateField.fixedField χ.ker) 𝔫 ↔
      artinHeckeCharacter K L χ ∈ (HeckeCharacter.ofRayClassCharacter 𝔫).range := by
  rw [isAdmissibleModulus_iff, range_ideleClassNormMap_fixedField_ker,
    HeckeCharacter.mem_range_ofRayClassCharacter_iff]

/-- **Equality of Hecke conductor and Artin subextension conductor**: for every character
`χ : Gal(L/K) →* ℂˣ`, the Hecke conductor of `artinHeckeCharacter K L χ` equals the class-field
conductor `abelianConductor K (IntermediateField.fixedField χ.ker)` of the subextension cut out by
`ker χ`. -/
@[simp]
theorem conductor_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ)
    (hχ : (artinHeckeCharacter K L χ).IsFiniteOrder) :
    (artinHeckeCharacter K L χ).conductor hχ =
      abelianConductor K (IntermediateField.fixedField χ.ker) := by
  refine Modulus.dvd_antisymm ?_ ?_
  · rw [HeckeCharacter.conductor_dvd_iff, ← isAdmissibleModulus_fixedField_ker_iff]
    exact isAdmissibleModulus_abelianConductor K (IntermediateField.fixedField χ.ker)
  · rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_fixedField_ker_iff]
    exact HeckeCharacter.mem_range_ofRayClassCharacter_conductor hχ

/-- **Equality of ray-class character conductor and Artin subextension conductor**: for an
admissible modulus `𝔪` of `L/K` and `χ : Gal(L/K) →* ℂˣ`, the conductor of
`artinRayClassCharacter h χ` equals `abelianConductor K (IntermediateField.fixedField χ.ker)`. -/
@[simp]
theorem conductor_artinRayClassCharacter {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (χ : Gal(L/K) →* ℂˣ) :
    (artinRayClassCharacter h χ).conductor =
      abelianConductor K (IntermediateField.fixedField χ.ker) := by
  rw [← HeckeCharacter.conductor_ofRayClassCharacter _
    (HeckeCharacter.isFiniteOrder_ofRayClassCharacter _)]
  simp only [ofRayClassCharacter_artinRayClassCharacter, conductor_artinHeckeCharacter]

/-- For an injective character `χ : Gal(L/K) →* ℂˣ`, the conductor of `artinHeckeCharacter K L χ`
equals `abelianConductor K L` itself. -/
theorem conductor_artinHeckeCharacter_of_injective {χ : Gal(L/K) →* ℂˣ}
    (hχ_inj : Function.Injective χ) (hχ : (artinHeckeCharacter K L χ).IsFiniteOrder) :
    (artinHeckeCharacter K L χ).conductor hχ = abelianConductor K L := by
  rw [conductor_artinHeckeCharacter, (MonoidHom.ker_eq_bot_iff χ).mpr hχ_inj,
    abelianConductor_fixedField_bot]

/-- **The finite conductor of `artinHeckeCharacter K L χ`** equals the finite part of
`abelianConductor K (IntermediateField.fixedField χ.ker)`. -/
@[simp]
theorem finiteConductor_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ) :
    (artinHeckeCharacter K L χ).finiteConductor =
      (abelianConductor K (IntermediateField.fixedField χ.ker)).finitePart := by
  rw [← HeckeCharacter.finitePart_conductor (isFiniteOrder_artinHeckeCharacter K L χ),
    conductor_artinHeckeCharacter]

/-- **The local conductor exponent of `artinHeckeCharacter K L χ` at a finite place `v`** equals
the exponent of `v` in `abelianConductor K (IntermediateField.fixedField χ.ker)`. -/
@[simp]
theorem conductorExponent_artinHeckeCharacter (χ : Gal(L/K) →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    (artinHeckeCharacter K L χ).conductorExponent v =
      (abelianConductor K (IntermediateField.fixedField χ.ker)).exponent v := by
  rw [← HeckeCharacter.exponent_conductor (isFiniteOrder_artinHeckeCharacter K L χ) v,
    conductor_artinHeckeCharacter]

open scoped IsMulCommutative in
/-- **The conductor of `L/K` is the least common multiple of the conductors of its Artin Hecke
characters**: a modulus `𝔫` is divisible by `abelianConductor K L` if and only if the Hecke
conductor of `artinHeckeCharacter K L χ` divides `𝔫` for every `χ : Gal(L/K) →* ℂˣ`. -/
theorem abelianConductor_dvd_iff_forall_conductor_artinHeckeCharacter_dvd {𝔫 : Modulus K} :
    abelianConductor K L ∣ 𝔫 ↔
      ∀ χ : Gal(L/K) →* ℂˣ,
        (artinHeckeCharacter K L χ).conductor (isFiniteOrder_artinHeckeCharacter K L χ) ∣ 𝔫 := by
  rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff,
    ← ker_ideleClassArtinMap]
  refine ⟨fun h χ ↦ ?_, fun h c hc ↦ by_contra fun hc' ↦ ?_⟩
  · rw [HeckeCharacter.conductor_dvd_iff, HeckeCharacter.mem_range_ofRayClassCharacter_iff]
    intro c hc
    rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, artinHeckeCharacter_apply,
      MonoidHom.mem_ker.mp (h hc), map_one]
  · obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
      (a := ideleClassArtinMap K L c) hc'
    have hmem := (HeckeCharacter.conductor_dvd_iff _).mp (h χ)
    have hker := HeckeCharacter.mem_range_ofRayClassCharacter_iff.mp hmem hc
    exact hχ (by simpa [artinHeckeCharacter_apply] using MonoidHom.mem_ker.mp hker)

private theorem fold_modulus_lcm_dvd_iff {α : Type*} (s : Finset α)
    (g : α → Modulus K) {𝔫 : Modulus K} :
    @Finset.fold α (Modulus K) (@Modulus.lcm K _ _) ⟨Modulus.lcm_comm⟩ ⟨Modulus.lcm_assoc⟩
        (Modulus.one K) g s ∣ 𝔫 ↔
      ∀ a ∈ s, g a ∣ 𝔫 := by
  classical
  have : Std.Commutative (@Modulus.lcm K _ _) := ⟨Modulus.lcm_comm⟩
  have : Std.Associative (@Modulus.lcm K _ _) := ⟨Modulus.lcm_assoc⟩
  induction s using Finset.induction with
  | empty =>
    rw [Finset.fold_empty]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    exact Modulus.one_dvd 𝔫
  | insert a s hnot ih =>
    rw [Finset.fold_insert hnot, Modulus.lcm_dvd_iff, Finset.forall_mem_insert]
    exact and_congr_right fun _ ↦ ih

open scoped IsMulCommutative in
/-- **Explicit `Modulus.lcm` formula for the class-field conductor**: `abelianConductor K L` equals
the `Modulus.lcm` fold over all Galois characters `χ : Gal(L/K) →* ℂˣ` of the Hecke conductors of
`artinHeckeCharacter K L χ`. -/
theorem abelianConductor_eq_fold_lcm_conductor_artinHeckeCharacter
    [Fintype (Gal(L/K) →* ℂˣ)] :
    abelianConductor K L =
      @Finset.fold (Gal(L/K) →* ℂˣ) (Modulus K) (@Modulus.lcm K _ _)
        ⟨Modulus.lcm_comm⟩ ⟨Modulus.lcm_assoc⟩ (Modulus.one K)
        (fun χ : Gal(L/K) →* ℂˣ ↦
          (artinHeckeCharacter K L χ).conductor (isFiniteOrder_artinHeckeCharacter K L χ))
        Finset.univ := by
  let g : (Gal(L/K) →* ℂˣ) → Modulus K := fun χ ↦
    (artinHeckeCharacter K L χ).conductor (isFiniteOrder_artinHeckeCharacter K L χ)
  refine Modulus.dvd_antisymm ?_ ?_
  · rw [abelianConductor_dvd_iff_forall_conductor_artinHeckeCharacter_dvd]
    intro χ
    exact (fold_modulus_lcm_dvd_iff Finset.univ g).mp (Modulus.dvd_refl _) χ (Finset.mem_univ χ)
  · rw [fold_modulus_lcm_dvd_iff Finset.univ g]
    intro χ _
    exact (abelianConductor_dvd_iff_forall_conductor_artinHeckeCharacter_dvd.mp
      (Modulus.dvd_refl _)) χ

end Conductors

/-! ### Hasse's conductor–discriminant formula in Hecke-character form -/

section ConductorDiscriminant

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

open scoped IsMulCommutative in
/-- **Hasse's conductor–discriminant formula at a finite place in Hecke-character form**: for a
finite abelian extension `L/K` of number fields and a finite place `v` of `K`, the multiplicity of
`v` in the relative discriminant `relDiscr (𝓞 K) (𝓞 L)` equals the sum over `χ : Gal(L/K) →* ℂˣ`
of `(artinHeckeCharacter K L χ).conductorExponent v`. -/
theorem multiplicity_relDiscr_eq_finsum_conductorExponent_artinHeckeCharacter
    (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (relDiscr (𝓞 K) (𝓞 L)) =
      ∑ᶠ χ : Gal(L/K) →* ℂˣ, (artinHeckeCharacter K L χ).conductorExponent v :=
  (multiplicity_relDiscr_eq_finsum_exponent_abelianConductor (K := K) (L := L) ℂ v).trans
    (finsum_congr fun χ ↦ (conductorExponent_artinHeckeCharacter χ v).symm)

/-- Finite-sum form of `multiplicity_relDiscr_eq_finsum_conductorExponent_artinHeckeCharacter`
when `Gal(L/K) →* ℂˣ` carries a `Fintype` instance. -/
theorem multiplicity_relDiscr_eq_sum_conductorExponent_artinHeckeCharacter
    [Fintype (Gal(L/K) →* ℂˣ)] (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (relDiscr (𝓞 K) (𝓞 L)) =
      ∑ χ : Gal(L/K) →* ℂˣ, (artinHeckeCharacter K L χ).conductorExponent v := by
  rw [multiplicity_relDiscr_eq_finsum_conductorExponent_artinHeckeCharacter,
    finsum_eq_sum_of_fintype]

open scoped IsMulCommutative in
/-- **Hasse's conductor–discriminant formula in Hecke-character form**: for a finite abelian
extension `L/K` of number fields, the relative discriminant `relDiscr (𝓞 K) (𝓞 L)` is the product
over `χ : Gal(L/K) →* ℂˣ` of the finite conductors `(artinHeckeCharacter K L χ).finiteConductor`. -/
theorem relDiscr_eq_finprod_finiteConductor_artinHeckeCharacter :
    relDiscr (𝓞 K) (𝓞 L) =
      ∏ᶠ χ : Gal(L/K) →* ℂˣ, (artinHeckeCharacter K L χ).finiteConductor :=
  (relDiscr_eq_finprod_finitePart_abelianConductor (K := K) (L := L) ℂ).trans
    (finprod_congr fun χ ↦ (finiteConductor_artinHeckeCharacter χ).symm)

/-- Finite-product form of `relDiscr_eq_finprod_finiteConductor_artinHeckeCharacter` when
`Gal(L/K) →* ℂˣ` carries a `Fintype` instance. -/
theorem relDiscr_eq_prod_finiteConductor_artinHeckeCharacter [Fintype (Gal(L/K) →* ℂˣ)] :
    relDiscr (𝓞 K) (𝓞 L) =
      ∏ χ : Gal(L/K) →* ℂˣ, (artinHeckeCharacter K L χ).finiteConductor := by
  rw [relDiscr_eq_finprod_finiteConductor_artinHeckeCharacter, finprod_eq_prod_of_fintype]

/-- **Conductor–discriminant formula for the ray class field**: for any modulus `𝔪` of `K`, the
relative discriminant of `rayClassField 𝔪 / K` equals the product over all complex ray class
characters `η : RayClassCharacter 𝔪` of the finite parts `η.conductor.finitePart` of their
conductors. -/
theorem relDiscr_rayClassField_eq_finprod_finitePart_conductor (𝔪 : Modulus K) :
    relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪)) =
      ∏ᶠ η : RayClassCharacter 𝔪, η.conductor.finitePart := by
  rw [relDiscr_eq_finprod_finiteConductor_artinHeckeCharacter,
    ← finprod_comp_equiv (rayClassFieldCharEquiv 𝔪).symm.toEquiv]
  refine finprod_congr fun η ↦ ?_
  have hη : (rayClassFieldCharEquiv 𝔪).symm.toEquiv η = (rayClassFieldCharEquiv 𝔪).symm η := rfl
  rw [hη, artinHeckeCharacter_rayClassFieldCharEquiv_symm,
    ← HeckeCharacter.finitePart_conductor (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η),
    HeckeCharacter.conductor_ofRayClassCharacter]

/-- Finite-product form of `relDiscr_rayClassField_eq_finprod_finitePart_conductor` when
`RayClassCharacter 𝔪` carries a `Fintype` instance. -/
theorem relDiscr_rayClassField_eq_prod_finitePart_conductor (𝔪 : Modulus K)
    [Fintype (RayClassCharacter 𝔪)] :
    relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪)) =
      ∏ η : RayClassCharacter 𝔪, η.conductor.finitePart := by
  rw [relDiscr_rayClassField_eq_finprod_finitePart_conductor, finprod_eq_prod_of_fintype]

/-- **Local conductor–discriminant formula for the ray class field**: at any height-one prime `v`
of `𝓞 K`, the multiplicity of `v` in `relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪))` equals the sum over all
`η : RayClassCharacter 𝔪` of `η.conductor.exponent v`. -/
theorem multiplicity_relDiscr_rayClassField_eq_finsum_exponent_conductor (𝔪 : Modulus K)
    (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪))) =
      ∑ᶠ η : RayClassCharacter 𝔪, η.conductor.exponent v := by
  rw [multiplicity_relDiscr_eq_finsum_conductorExponent_artinHeckeCharacter,
    ← finsum_comp_equiv (rayClassFieldCharEquiv 𝔪).symm.toEquiv]
  refine finsum_congr fun η ↦ ?_
  have hη : (rayClassFieldCharEquiv 𝔪).symm.toEquiv η = (rayClassFieldCharEquiv 𝔪).symm η := rfl
  rw [hη, artinHeckeCharacter_rayClassFieldCharEquiv_symm,
    ← HeckeCharacter.exponent_conductor (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η) v,
    HeckeCharacter.conductor_ofRayClassCharacter]

/-- Finite-sum form of `multiplicity_relDiscr_rayClassField_eq_finsum_exponent_conductor` when
`RayClassCharacter 𝔪` carries a `Fintype` instance. -/
theorem multiplicity_relDiscr_rayClassField_eq_sum_exponent_conductor (𝔪 : Modulus K)
    [Fintype (RayClassCharacter 𝔪)] (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪))) =
      ∑ η : RayClassCharacter 𝔪, η.conductor.exponent v := by
  rw [multiplicity_relDiscr_rayClassField_eq_finsum_exponent_conductor, finsum_eq_sum_of_fintype]

variable (K) in
/-- **The relative discriminant of the Hilbert class field `H_K / K` is the unit ideal `1` (`⊤`)**:
since `H_K = rayClassField (Modulus.one K)` and every conductor at `Modulus.one K` divides `1`, all
character conductors have trivial finite part. -/
@[simp]
theorem relDiscr_hilbertClassField :
    relDiscr (𝓞 K) (𝓞 (hilbertClassField K)) = 1 := by
  change relDiscr (𝓞 K) (𝓞 (rayClassField (Modulus.one K))) = 1
  rw [relDiscr_rayClassField_eq_finprod_finitePart_conductor]
  refine finprod_eq_one_of_forall_eq_one fun η ↦ ?_
  rw [Modulus.eq_one_of_dvd_one η.conductor_dvd, Modulus.one_finitePart, Ideal.one_eq_top]

end ConductorDiscriminant

/-! ### Non-vacuity witnesses over `ℚ` and `CyclotomicField 4 ℚ` -/

section Witnesses

/-- **Nontrivial Artin Hecke character witness on `CyclotomicField 4 ℚ / ℚ`**: for every number
field `F` realizing `ℚ(ζ₄)` over `ℚ` (such as `CyclotomicField 4 ℚ`), there exist an odd primitive
Dirichlet character `ψ` modulo `4` (witnessed by `ZMod.χ₄`) and a faithful Galois character
`χ : Gal(F/ℚ) →* ℂˣ` whose Artin Hecke character equals `HeckeCharacter.ofDirichletCharacter 4 _ ψ`,
is nontrivial, has exact Hecke conductor `ratModulus 4`, and has trivial base change to `F`. -/
theorem exists_artinHeckeCharacter_cyclotomicFour_conductor_eq_ratModulus
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {4} ℚ F]
    [IsAbelianGalois ℚ F] :
    ∃ (χ : Gal(F/ℚ) →* ℂˣ) (ψ : DirichletCharacter ℂ 4),
      Function.Injective χ ∧
      ψ.Odd ∧
      artinHeckeCharacter ℚ F χ = HeckeCharacter.ofDirichletCharacter 4 four_ne_zero ψ ∧
      artinHeckeCharacter ℚ F χ ≠ 1 ∧
      (artinHeckeCharacter ℚ F χ).conductor (isFiniteOrder_artinHeckeCharacter ℚ F χ) =
        ratModulus 4 four_ne_zero ∧
      HeckeCharacter.baseChange F (artinHeckeCharacter ℚ F χ) = 1 := by
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ : Gal(F/ℚ) →* ℂˣ :=
    ((ratDirichletEquiv 4 four_ne_zero).symm ψ).comp (ratModulusEquivGal 4 F).symm.toMonoidHom
  have hodd : ψ.Odd := by
    have h4 : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
    rw [Int.cast_neg, Int.cast_one] at h4
    simp [DirichletCharacter.Odd, ψ, h4]
  have hEq : artinHeckeCharacter ℚ F χ = HeckeCharacter.ofDirichletCharacter 4 four_ne_zero ψ := by
    refine ContinuousMonoidHom.ext fun c ↦ ?_
    rw [artinHeckeCharacter_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient 4 F,
      MulEquiv.symm_apply_apply, HeckeCharacter.ofDirichletCharacter_eq_ofRayClassCharacter,
      HeckeCharacter.ofRayClassCharacter_apply]
  have hχ_conj : χ ((IsCyclotomicExtension.Rat.galEquivZMod 4 F).symm (-1)) ≠ 1 := by
    intro h1
    simp only [χ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ratModulusEquivGal_symm_apply,
      MulEquiv.apply_symm_apply, ratDirichletEquiv_symm_apply] at h1
    have hψ1 : ψ (-1) = 1 := by simpa using congrArg Units.val h1
    have hψneg : ψ (-1) = -1 := by simpa [DirichletCharacter.Odd] using hodd
    norm_num [hψneg] at hψ1
  have hinj : Function.Injective χ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rcases (by decide : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1)
        (IsCyclotomicExtension.Rat.galEquivZMod 4 F σ) with hu | hu
    · exact (IsCyclotomicExtension.Rat.galEquivZMod 4 F).injective (hu.trans (map_one _).symm)
    · have hσ_eq : σ = (IsCyclotomicExtension.Rat.galEquivZMod 4 F).symm (-1) :=
        (IsCyclotomicExtension.Rat.galEquivZMod 4 F).injective
          (hu.trans (MulEquiv.apply_symm_apply _ _).symm)
      exact False.elim (hχ_conj (hσ_eq ▸ MonoidHom.mem_ker.mp hσ))
  have hne1 : artinHeckeCharacter ℚ F χ ≠ 1 := fun h1 ↦
    hχ_conj (DFunLike.congr_fun ((artinHeckeCharacter_eq_one_iff ℚ F).mp h1) _)
  have hcond : (artinHeckeCharacter ℚ F χ).conductor (isFiniteOrder_artinHeckeCharacter ℚ F χ) =
      ratModulus 4 four_ne_zero := by
    rw [conductor_artinHeckeCharacter_of_injective hinj,
      abelianConductor_cyclotomic_eq_ratModulus 4 F (by decide) (by decide)]
  exact ⟨χ, ψ, hinj, hodd, hEq, hne1, hcond, baseChange_artinHeckeCharacter ℚ F χ⟩

/-- **Negative separation witness**: over any number field `K` and finite abelian extension `L/K`,
the unitary norm character `HeckeCharacter.normCharacter K 1` does not lie in the range of
`artinHeckeCharacter K L` (and hence has nontrivial base change to `L`), because every Artin Hecke
character has finite order whereas `normCharacter K 1` has infinite order. -/
theorem normCharacter_one_notMem_range_artinHeckeCharacter (K : Type) [Field K] [NumberField K]
    (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] :
    HeckeCharacter.normCharacter K 1 ∉ (artinHeckeCharacter K L).range := by
  rintro ⟨χ, hχ⟩
  exact HeckeCharacter.not_isFiniteOrder_normCharacter (K := K) one_ne_zero
    (hχ ▸ isFiniteOrder_artinHeckeCharacter K L χ)

end Witnesses

end TauCeti.ClassFieldTheory
