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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Problem Specification and Arithmetic Preliminaries for JSP-000813 (Erdős Problem #980)

Defines the exact problem specification matching `FormalConjectures/ErdosProblems/980.lean`
(`Erdos980.leastNonresidue`, `Erdos980.residueSum`, and `Erdos980.leastNonresidue_two_three`)
together with foundational arithmetic properties of the least $k$-th power nonresidue $n_k(p)$
modulo primes $p \equiv 1 \pmod k$:

1. Existence of a nonresidue below $p$, primality `(leastNonresidue k p).Prime`, and bounds
   $2 \le n_k(p) < p$.
2. Divisor monotonicity `leastNonresidue k p ≤ leastNonresidue ℓ p` whenever $\ell \mid k$
   ($\ell \ge 2$), reducing uniform tail estimates for arbitrary $k \ge 2$ to the prime divisor
   $\ell = k.\mathrm{minFac}$.
3. Construction of a primitive Dirichlet character $\chi_p \pmod p$ of exact prime order $\ell$
   detecting $\ell$-th power residues on $\{1, \dots, p - 1\}$ (`χ_p n = 1 ↔ ∃ x, x ^ ℓ = n`).
-/

@[expose] public section

open Filter Asymptotics Finset

namespace Erdos980

/-- $n_k(p)$: the least positive integer which is not a $k$-th power residue modulo $p$. If every
integer is a $k$-th power residue (for example if $\gcd(k, p - 1) = 1$) the value is $0$; this
does not happen for the primes $p \equiv 1 \pmod k$ with $k \geq 2$ used below. -/
noncomputable def leastNonresidue (k p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)}

/-- $\sum n_k(p)$ over the primes $p < x$ with $p \equiv 1 \pmod k$. -/
noncomputable def residueSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1), (leastNonresidue k p : ℝ)

/-- $2$ is the least quadratic nonresidue modulo $3$. -/
theorem leastNonresidue_two_three : leastNonresidue 2 3 = 2 := by
  have h2 : 2 ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} :=
    ⟨by norm_num, by decide⟩
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro n ⟨hn, hn'⟩
  by_contra! h
  have h1 : n = 1 := by omega
  subst h1
  exact hn' ⟨1, by decide⟩

end Erdos980

namespace JSP000813

/-- Finite set of primes $p < \lceil x \rceil_+$ congruent to $1$ modulo $k$. -/
noncomputable def primesCongruentOneBelow (k : ℕ) (x : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1)

/-- Unfolding of `Erdos980.residueSum` over `primesCongruentOneBelow`. -/
theorem residueSum_eq (k : ℕ) (x : ℝ) :
    Erdos980.residueSum k x =
      ∑ p ∈ primesCongruentOneBelow k x, (Erdos980.leastNonresidue k p : ℝ) :=
  rfl

/-- If $p$ is prime, $k \ge 2$, and $p \equiv 1 \pmod k$, then $k < p$ and $k \mid p - 1$. -/
theorem lt_and_dvd_sub_one_of_prime_mod_eq_one {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hmod : p % k = 1) : k < p ∧ k ∣ p - 1 := by
  have hlt : k < p := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hplt
    · simp at hmod
    · rw [Nat.mod_eq_of_lt hplt] at hmod
      exact hp.ne_one hmod
  refine ⟨hlt, ?_⟩
  refine ⟨p / k, ?_⟩
  have hdiv := Nat.div_add_mod p k
  omega

/-- For any prime $p \equiv 1 \pmod k$ with $k \ge 2$, there exists a $k$-th power nonresidue
$n \in \{1, \dots, p - 1\}$ modulo $p$. -/
theorem exists_nonresidue_lt_prime {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hmod : p % k = 1) :
    ∃ n : ℕ, 0 < n ∧ n < p ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hkp, m, hm⟩ := lt_and_dvd_sub_one_of_prime_mod_eq_one hk hp hmod
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hm; omega
    · exact Nat.pos_of_ne_zero hm0
  have hm_lt : m < p - 1 := by
    have : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [hcard] at hg
  let u : (ZMod p)ˣ := g ^ m
  have hu_ne_one : u ≠ 1 := by
    intro hu1
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hu1
    rw [hg] at hdvd
    exact absurd (Nat.le_of_dvd hm_pos hdvd) (by omega)
  have huk : u ^ k = 1 := by
    dsimp [u]
    rw [← pow_mul, mul_comm m k, ← hm, ← hg, pow_orderOf_eq_one]
  by_contra! hall
  have hsurj : Function.Surjective (fun x : ZMod p ↦ x ^ k) := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, zero_pow (Nat.zero_lt_two.trans_le hk).ne'⟩
    · have hy_lt : y.val < p := ZMod.val_lt y
      have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦
        hy0 ((ZMod.val_eq_zero y).mp h0)
      obtain ⟨x, hx⟩ := hall y.val hy_pos hy_lt
      exact ⟨x, by simpa [ZMod.natCast_zmod_val] using hx⟩
  have hinj : Function.Injective (fun x : ZMod p ↦ x ^ k) :=
    Finite.injective_iff_surjective.mpr hsurj
  have heq_pow : ((u : (ZMod p)ˣ) : ZMod p) ^ k = (1 : ZMod p) ^ k := by
    rw [← Units.val_pow_eq_pow_val, huk, Units.val_one, one_pow]
  have hu_val_eq : ((u : (ZMod p)ˣ) : ZMod p) = 1 := hinj heq_pow
  exact hu_ne_one (Units.ext hu_val_eq)

/-- Specification of `Erdos980.leastNonresidue k p` for prime $p \equiv 1 \pmod k$, $k \ge 2$. -/
theorem leastNonresidue_spec {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hmod : p % k = 1) :
    0 < Erdos980.leastNonresidue k p ∧
      ¬ ∃ x : ZMod p, x ^ k = (Erdos980.leastNonresidue k p : ZMod p) := by
  obtain ⟨n, hn0, _, hnnr⟩ := exists_nonresidue_lt_prime hk hp hmod
  have hne : ({m : ℕ | 0 < m ∧ ¬ ∃ x : ZMod p, x ^ k = (m : ZMod p)}).Nonempty := ⟨n, hn0, hnnr⟩
  exact Nat.sInf_mem hne

/-- Every positive integer strictly smaller than `Erdos980.leastNonresidue k p` is a $k$-th power
residue modulo $p$. -/
theorem exists_pow_eq_of_lt_leastNonresidue {k p m : ℕ} (hm0 : 0 < m)
    (hmlt : m < Erdos980.leastNonresidue k p) :
    ∃ x : ZMod p, x ^ k = (m : ZMod p) := by
  by_contra hnot
  have hmem : m ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)} := ⟨hm0, hnot⟩
  exact absurd (Nat.sInf_le hmem) (not_le.mpr hmlt)

/-- For prime $p \equiv 1 \pmod k$ ($k \ge 2$), `2 ≤ Erdos980.leastNonresidue k p`. -/
theorem two_le_leastNonresidue {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hmod : p % k = 1) :
    2 ≤ Erdos980.leastNonresidue k p := by
  obtain ⟨hpos, hnr⟩ := leastNonresidue_spec hk hp hmod
  by_contra! hlt
  have h1 : Erdos980.leastNonresidue k p = 1 := by omega
  rw [h1] at hnr
  exact hnr ⟨1, by simp⟩

/-- For prime $p \equiv 1 \pmod k$ ($k \ge 2$), `Erdos980.leastNonresidue k p < p`. -/
theorem leastNonresidue_lt_prime {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hmod : p % k = 1) :
    Erdos980.leastNonresidue k p < p := by
  obtain ⟨n, hn0, hnp, hnnr⟩ := exists_nonresidue_lt_prime hk hp hmod
  have hmem : n ∈ {m : ℕ | 0 < m ∧ ¬ ∃ x : ZMod p, x ^ k = (m : ZMod p)} := ⟨hn0, hnnr⟩
  exact (Nat.sInf_le hmem).trans_lt hnp

/-- For prime $p \equiv 1 \pmod k$ ($k \ge 2$), `Erdos980.leastNonresidue k p` is prime. -/
theorem prime_leastNonresidue {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hmod : p % k = 1) :
    (Erdos980.leastNonresidue k p).Prime := by
  set n := Erdos980.leastNonresidue k p
  have hn2 : 2 ≤ n := two_le_leastNonresidue hk hp hmod
  obtain ⟨_, hnr⟩ := leastNonresidue_spec hk hp hmod
  by_contra hnotp
  have ha_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have ha_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  obtain ⟨b, hb_eq⟩ := ha_dvd
  have ha_gt1 : 1 < n.minFac := ha_pr.one_lt
  have ha_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦
    hnotp (heq ▸ ha_pr)
  have hb_pos : 0 < b := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp at hb_eq; omega
    · exact Nat.pos_of_ne_zero hb0
  have hb_lt : b < n := by
    nlinarith
  obtain ⟨xa, hxa⟩ := exists_pow_eq_of_lt_leastNonresidue (by omega) ha_lt
  obtain ⟨xb, hxb⟩ := exists_pow_eq_of_lt_leastNonresidue hb_pos hb_lt
  apply hnr
  refine ⟨xa * xb, ?_⟩
  rw [mul_pow, hxa, hxb, ← Nat.cast_mul, ← hb_eq]

/-- If $\ell \mid k$ with $\ell \ge 2$ and $p \equiv 1 \pmod k$ is prime, then
$p \equiv 1 \pmod \ell$ and `Erdos980.leastNonresidue k p ≤ Erdos980.leastNonresidue ℓ p`. -/
theorem mod_eq_one_and_leastNonresidue_le_of_dvd {ℓ k p : ℕ} (hℓ : 2 ≤ ℓ) (hdvd : ℓ ∣ k)
    (hp : p.Prime) (hmod : p % k = 1) :
    p % ℓ = 1 ∧ Erdos980.leastNonresidue k p ≤ Erdos980.leastNonresidue ℓ p := by
  have hk : 2 ≤ k := le_trans hℓ (Nat.le_of_dvd (by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hmod; exact absurd hmod hp.ne_one
    · exact Nat.pos_of_ne_zero hk0) hdvd)
  obtain ⟨_, hkdvd⟩ := lt_and_dvd_sub_one_of_prime_mod_eq_one hk hp hmod
  have hℓdvd : ℓ ∣ p - 1 := dvd_trans hdvd hkdvd
  obtain ⟨c, hc⟩ := hℓdvd
  have hp_eq : p = ℓ * c + 1 := by
    have := hp.two_le
    omega
  have hmodℓ : p % ℓ = 1 := by
    rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ]
  refine ⟨hmodℓ, ?_⟩
  obtain ⟨hn0, hnrℓ⟩ := leastNonresidue_spec hℓ hp hmodℓ
  have hmem : Erdos980.leastNonresidue ℓ p ∈
      {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)} := by
    refine ⟨hn0, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := hdvd
    apply hnrℓ
    refine ⟨x ^ m, ?_⟩
    rw [← pow_mul, mul_comm m ℓ, hx]
  exact Nat.sInf_le hmem

/-- Construction of a primitive Dirichlet character $\chi \pmod p$ of exact prime order $\ell$
detecting $\ell$-th power residues modulo a prime $p \equiv 1 \pmod \ell$. -/
theorem exists_primitive_order_dirichletCharacter {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hmod : p % ℓ = 1) :
    ∃ χ : DirichletCharacter ℂ p,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ ℓ = 1 ∧
        ∀ n : ℕ, ¬ (p ∣ n) →
          ((∃ x : ZMod p, x ^ ℓ = (n : ZMod p)) ↔ χ (n : ZMod p) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  obtain ⟨hℓp, m, hm⟩ := lt_and_dvd_sub_one_of_prime_mod_eq_one hℓ2 hp hmod
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hm; omega
    · exact Nat.pos_of_ne_zero hm0
  have hp1_gt1 : 1 < p - 1 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [hcard] at hg
  have hsurj_pow : ∀ u : (ZMod p)ˣ, ∃ a < p - 1, g ^ a = u := by
    intro u
    have hmem : u ∈ Subgroup.zpowers g := by
      have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hg, hcard])
      rw [htop]
      trivial
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hpos_p1 : (0 : ℤ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
    let a : ℕ := (z % (p - 1 : ℕ)).toNat
    have ha_lt : a < p - 1 := by
      have h1 := Int.emod_lt_of_pos z hpos_p1
      have h2 := Int.emod_nonneg z hpos_p1.ne'
      omega
    refine ⟨a, ha_lt, ?_⟩
    have hz_eq : z = (p - 1 : ℕ) * (z / (p - 1 : ℕ)) + (a : ℤ) := by
      have h2 := Int.emod_nonneg z hpos_p1.ne'
      have htoNat : ((a : ℤ)) = z % (p - 1 : ℕ) := Int.toNat_of_nonneg h2
      linarith [Int.mul_ediv_add_emod z (p - 1 : ℕ)]
    conv_rhs => rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ← hg,
      pow_orderOf_eq_one, one_zpow, one_mul]
  let expFun : (ZMod p)ˣ → ℕ := fun u ↦ Classical.choose (hsurj_pow u)
  have hexp_lt : ∀ u : (ZMod p)ˣ, expFun u < p - 1 :=
    fun u ↦ (Classical.choose_spec (hsurj_pow u)).1
  have hexp_spec : ∀ u : (ZMod p)ˣ, g ^ expFun u = u :=
    fun u ↦ (Classical.choose_spec (hsurj_pow u)).2
  have hexp_mod : ∀ (u : (ZMod p)ˣ) (k : ℕ), g ^ k = u → k ≡ expFun u [MOD (p - 1)] := by
    intro u k hk
    rw [← hexp_spec u] at hk
    rwa [pow_eq_pow_iff_modEq, hg] at hk
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hζ_ne0 : ζ ≠ 0 := hζ_prim.ne_zero hℓ.ne_zero
  let ζu : ℂˣ := Units.mk0 ζ hζ_ne0
  have hζu_pow : ζu ^ ℓ = 1 := Units.ext (by
    change ζ ^ ℓ = 1
    exact hζ_prim.pow_eq_one)
  have hζu_eq_one_iff : ∀ k : ℕ, ζu ^ k = 1 ↔ ℓ ∣ k := by
    intro k
    rw [Units.ext_iff]
    change ζ ^ k = 1 ↔ ℓ ∣ k
    exact hζ_prim.pow_eq_one_iff_dvd k
  let φ : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun u ↦ ζu ^ expFun u
      map_one' := by
        have h0 := hexp_mod 1 0 (pow_zero g)
        have h0' : expFun 1 = 0 := by
          rw [Nat.ModEq] at h0
          simpa [Nat.mod_eq_of_lt (hexp_lt 1)] using h0.symm
        simp [h0']
      map_mul' := fun u v ↦ by
        have hmul : g ^ (expFun u + expFun v) = u * v := by
          rw [pow_add, hexp_spec u, hexp_spec v]
        have hmod_uv := hexp_mod (u * v) (expFun u + expFun v) hmul
        have hmod_ℓ : expFun u + expFun v ≡ expFun (u * v) [MOD ℓ] :=
          hmod_uv.of_dvd ⟨m, hm⟩
        rw [← pow_add]
        have hpow_mod : ∀ a : ℕ, ζu ^ a = ζu ^ (a % ℓ) := fun a ↦ by
          conv_lhs => rw [← Nat.div_add_mod a ℓ, pow_add, pow_mul, hζu_pow, one_pow, one_mul]
        rw [hpow_mod (expFun (u * v)), hpow_mod (expFun u + expFun v), hmod_ℓ] }
  let χ : DirichletCharacter ℂ p := MulChar.ofUnitHom φ
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hval : χ (g : ZMod p) = 1 := by rw [h1]; exact MulChar.one_apply (Units.isUnit g)
    rw [MulChar.ofUnitHom_coe] at hval
    have hg1 : expFun g = 1 := by
      have hm1 := hexp_mod g 1 (pow_one g)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp1_gt1, Nat.mod_eq_of_lt (hexp_lt g)] at hm1
      exact hm1.symm
    have hζ1 : ζu ^ 1 = 1 := by
      apply Units.ext
      simpa [φ, hg1] using hval
    have hdvd1 : ℓ ∣ 1 := (hζu_eq_one_iff 1).mp hζ1
    exact hℓ.ne_one (Nat.dvd_one.mp hdvd1)
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    rcases hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hp_eq
    · exfalso
      exact hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    · exact hp_eq
  have hχ_pow : χ ^ ℓ = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply (Units.isUnit u), MulChar.ofUnitHom_coe]
    change ((ζu ^ expFun u : ℂˣ) : ℂ) ^ ℓ = 1
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm _ ℓ, pow_mul, hζu_pow, one_pow,
      Units.val_one]
  refine ⟨χ, hχ_prim, hχ_ne1, hχ_pow, ?_⟩
  intro n hnp
  have hnz : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  let u : (ZMod p)ˣ := Units.mk0 (n : ZMod p) hnz
  have hu_coe : (u : ZMod p) = (n : ZMod p) := rfl
  have hχ_u : χ (n : ZMod p) = ((ζu ^ expFun u : ℂˣ) : ℂ) := by
    rw [← hu_coe, MulChar.ofUnitHom_coe]
    rfl
  constructor
  · rintro ⟨x, hx⟩
    have hxu : IsUnit x := by
      apply isUnit_iff_ne_zero.mpr
      intro hx0
      rw [hx0, zero_pow hℓ.ne_zero] at hx
      exact hnz hx.symm
    obtain ⟨v, rfl⟩ := hxu
    have hvu : v ^ ℓ = u := Units.ext (by
      rw [Units.val_pow_eq_pow_val, hx, hu_coe])
    have hgv : g ^ (expFun v * ℓ) = u := by
      rw [pow_mul, hexp_spec v, hvu]
    have hmod_v := (hexp_mod u (expFun v * ℓ) hgv).of_dvd ⟨m, hm⟩
    have hdvd_u : ℓ ∣ expFun u := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.ModEq, Nat.mul_mod_left] at hmod_v
      exact hmod_v.symm
    rw [hχ_u, (hζu_eq_one_iff (expFun u)).mpr hdvd_u, Units.val_one]
  · intro h1
    have hζ1 : ζu ^ expFun u = 1 := Units.ext (by simpa [hχ_u] using h1)
    obtain ⟨b, hb⟩ := (hζu_eq_one_iff (expFun u)).mp hζ1
    refine ⟨((g ^ b : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm b ℓ, ← hb, hexp_spec u, hu_coe]

end JSP000813
