module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Homogeneous

import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.Data.ZMod.OrderOf
import TauCeti.RingTheory.Radical.NatInt

/-!
# Cyclotomic Polynomial Evaluations, Lifting the Exponent, and Valuation Bounds

This module develops the elementary, $\ell$-adic, and archimedean arithmetic of cyclotomic
polynomials evaluated at natural numbers. For $n, a \in \mathbb{N}$, `Nat.cyclotomicEval n a` is
$\lvert \Phi_n(a) \rvert \in \mathbb{N}$, bridged for $a \ge 1$ to
`TauCeti.homogeneousCyclotomic n (a : ℤ) 1`. Combining multiplicative and additive Möbius inversion
with the Lifting the Exponent (LTE) identities for $n^k - 1$ determines the prime divisors and
$\ell$-adic valuations of $\Phi_n(a)$ via the multiplicative order of $a$ in
$\mathbb{Z}/\ell\mathbb{Z}$ and $\mathrm{rad}(n / k)$. Monotone infinite-product bounds for
$\prod_{i=0}^\infty (1 - a^{-(i+1)}) > 1 / 4$ yield $\Phi_n(a) > 2^{\varphi(n)} / 4$ and
$n \le 2 \varphi(n)^2$.

## Main declarations

- `Nat.cyclotomicEval`, `Nat.intCast_cyclotomicEval_eq_homogeneousCyclotomic`: natural-number
  evaluation $\lvert \Phi_n(a) \rvert$, cast bridges, and `TauCeti.homogeneousCyclotomic` bridge.
- `eq_prod_divisors_zpow_moebius`,
  `Polynomial.cyclotomic_eq_prod_divisors_X_pow_sub_one_pow_moebius`,
  `Nat.prod_cyclotomicEval_eq_pow_sub_one`,
  `Nat.cyclotomicEval_eq_prod_pow_sub_one_pow_moebius_rat`,
  `Nat.cyclotomicEval_eq_prod_pow_sub_one_pow_moebius_real`,
  `Nat.padicValNat_cyclotomicEval_eq_sum_moebius`, `Nat.divisors_mul_prime_of_not_dvd`,
  `Nat.sum_divisors_mul_prime_moebius_zsmul`,
  `Nat.prod_divisors_mul_prime_pow_sub_one_pow_moebius_rat`, `Nat.factorization_radical`,
  `Nat.padicValNat_radical`, `Nat.dvd_radical_of_dvd_of_squarefree`: divisor products, Möbius
  inversion, prime-divisor splitting, and squarefree radical divisibility.
- `not_dvd_geom_sum_of_dvd_sub_one`, `not_dvd_geom_sum_of_padicValInt_eq`,
  `padicValInt_pow_sub_one_of_not_dvd`, `padicValInt_pow_sub_one_of_odd`,
  `Nat.padicValNat_pow_sub_one_of_not_dvd`, `Nat.padicValNat_pow_sub_one_of_odd`: Lifting the
  Exponent (LTE) identities for $b^k - 1$ over $\mathbb{Z}$ and $\mathbb{N}$.
- `Nat.orderOf_zmod_pos_of_dvd_pow_sub_one`, `Nat.orderOf_zmod_dvd_of_dvd_pow_sub_one`,
  `Nat.not_dvd_orderOf_zmod_of_dvd_pow_sub_one`,
  `Nat.padicValNat_cyclotomicEval_eq_sum_radical_divisors`,
  `Nat.orderOf_zmod_eq_of_prime_dvd_cyclotomicEval_of_not_dvd`,
  `Nat.radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval`,
  `Nat.padicValNat_cyclotomicEval_eq_one_of_odd_of_dvd`,
  `Nat.padicValNat_cyclotomicEval_le_one_of_dvd`: radical valuation sum, multiplicative order, and
  $\ell$-adic valuation bounds for prime divisors of $\Phi_n(a)$.
- `Nat.le_totient_sq_of_odd`, `Nat.le_two_mul_totient_sq`, `Nat.sqrt_half_le_totient`,
  `hasProd_ciInf_of_le_one`, `multipliable_of_nonneg_of_le_one`, `tprod_eq_ciInf_of_le_one`,
  `quarter_add_two_inv_pow_le_prod_Icc`, `quarter_lt_prod_Icc_one_sub_two_inv_pow`,
  `quarter_lt_tprod_one_sub_two_inv_pow`, `tprod_one_sub_two_inv_pow_le_tprod_one_sub_inv_pow`,
  `Nat.tprod_one_sub_inv_pow_le_prod_Icc`,
  `Nat.pow_natDegree_cyclotomic_mul_tprod_le_cyclotomicEval`,
  `Nat.two_pow_totient_div_four_lt_cyclotomicEval`,
  `Nat.sub_one_pow_totient_lt_cyclotomicEval`: totient square bound, $[0, 1]$-valued infinite
  products, archimedean lower bounds, and sharpness witnesses.
-/

public section

open scoped ArithmeticFunction.Moebius

namespace Polynomial

/-- Evaluating the divisor product of cyclotomic polynomials at $x \in R$ in a commutative ring
gives $\prod_{d \mid n} \Phi_d(x) = x^n - 1$ for $n > 0$. -/
theorem prod_cyclotomic_eval_eq_pow_sub_one {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (x : R) :
    ∏ d ∈ n.divisors, (cyclotomic d R).eval x = x ^ n - 1 := by
  simpa [eval_prod] using congr_arg (eval x) (prod_cyclotomic_eq_X_pow_sub_one hn R)

/-- Multiplicative Möbius inversion for $\Phi_n(X)$ in $\mathrm{RatFunc}(R)$ over a domain $R$,
indexed by the divisors of $n$: $\Phi_n(X) = \prod_{d \mid n} (X^{n/d} - 1)^{\mu(d)}$. -/
theorem cyclotomic_eq_prod_divisors_X_pow_sub_one_pow_moebius {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) : algebraMap R[X] (RatFunc R) (cyclotomic n R) =
      ∏ d ∈ n.divisors, algebraMap R[X] (RatFunc R) (X ^ (n / d) - 1) ^ μ d := by
  rw [cyclotomic_eq_prod_X_pow_sub_one_pow_moebius,
    Nat.prod_divisorsAntidiagonal fun x y ↦ algebraMap R[X] (RatFunc R) (X ^ y - 1) ^ μ x]

end Polynomial

/-- Divisor-indexed multiplicative Möbius inversion in a commutative group with zero: if
$f(m) \ne 0$, $g(m) \ne 0$, and $\prod_{d \mid m} f(d) = g(m)$ for all $m > 0$, then
$f(n) = \prod_{d \mid n} g(n / d)^{\mu(d)}$ for every $n > 0$. -/
theorem eq_prod_divisors_zpow_moebius {G : Type*} [CommGroupWithZero G] {f g : ℕ → G}
    (hf : ∀ m : ℕ, 0 < m → f m ≠ 0) (hg : ∀ m : ℕ, 0 < m → g m ≠ 0)
    (hprod : ∀ m > 0, (∏ d ∈ m.divisors, f d) = g m) {n : ℕ} (hn : 0 < n) :
    f n = ∏ d ∈ n.divisors, g (n / d) ^ μ d := by
  rw [← (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf hg).mp hprod n hn,
    Nat.prod_divisorsAntidiagonal fun x y ↦ g y ^ μ x]

namespace Nat

section CyclotomicEval
open Finset Polynomial ArithmeticFunction

/-- Natural-number cyclotomic evaluation $\lvert \Phi_n(a) \rvert \in \mathbb{N}$. -/
noncomputable def cyclotomicEval (n a : ℕ) : ℕ := ((cyclotomic n ℤ).eval (a : ℤ)).natAbs

/-- Definitional unfolding of `Nat.cyclotomicEval` as the integer absolute value of $\Phi_n(a)$. -/
theorem cyclotomicEval_def (n a : ℕ) :
    cyclotomicEval n a = ((cyclotomic n ℤ).eval (a : ℤ)).natAbs := by rfl

/-- Evaluation of $\lvert \Phi_0(a) \rvert = 1$. -/
@[simp, grind =] theorem cyclotomicEval_zero (a : ℕ) : cyclotomicEval 0 a = 1 := by
  simp [cyclotomicEval_def]

/-- For $a \ge 1$, $\lvert \Phi_1(a) \rvert = a - 1$. -/
@[simp, grind =] theorem cyclotomicEval_one {a : ℕ} (ha : 1 ≤ a) : cyclotomicEval 1 a = a - 1 := by
  simp only [cyclotomicEval_def, cyclotomic_one, eval_sub, eval_X, eval_one]; omega

/-- Evaluation of $\lvert \Phi_2(a) \rvert = a + 1$. -/
@[simp, grind =] theorem cyclotomicEval_two (a : ℕ) : cyclotomicEval 2 a = a + 1 := by
  simp only [cyclotomicEval_def, cyclotomic_two, eval_add, eval_X, eval_one]; omega

/-- For $a \ge 1$, `(Nat.cyclotomicEval n a : ℤ)` equals $\Phi_n(a)$ in $\mathbb{Z}$. -/
@[simp, grind =] theorem intCast_cyclotomicEval {n a : ℕ} (ha : 1 ≤ a) :
    (cyclotomicEval n a : ℤ) = (cyclotomic n ℤ).eval (a : ℤ) := by
  rw [cyclotomicEval_def, Int.natAbs_of_nonneg (cyclotomic_nonneg n (by exact_mod_cast ha))]

/-- For $a \ge 1$, `(Nat.cyclotomicEval n a : ℚ)` equals $\Phi_n(a)$ in $\mathbb{Q}$. -/
@[simp, grind =] theorem ratCast_cyclotomicEval {n a : ℕ} (ha : 1 ≤ a) :
    (cyclotomicEval n a : ℚ) = (cyclotomic n ℚ).eval (a : ℚ) := by
  rw [← Int.cast_natCast, intCast_cyclotomicEval ha]
  simpa using (cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom ℚ)).symm

/-- For $a \ge 1$, `(Nat.cyclotomicEval n a : ℝ)` equals $\Phi_n(a)$ in $\mathbb{R}$. -/
@[simp, grind =] theorem realCast_cyclotomicEval {n a : ℕ} (ha : 1 ≤ a) :
    (cyclotomicEval n a : ℝ) = (cyclotomic n ℝ).eval (a : ℝ) := by
  rw [← Int.cast_natCast, intCast_cyclotomicEval ha]
  simpa using (cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom ℝ)).symm

/-- Strict positivity $\lvert \Phi_n(a) \rvert > 0$ for $a > 1$. -/
@[simp] theorem cyclotomicEval_pos {n a : ℕ} (ha : 1 < a) : 0 < cyclotomicEval n a := by
  rw [← Int.ofNat_lt, intCast_cyclotomicEval ha.le]
  exact cyclotomic_pos' n (by exact_mod_cast ha)

/-- Nonvanishing $\lvert \Phi_n(a) \rvert \ne 0$ for $a > 1$. -/
@[simp] theorem cyclotomicEval_ne_zero {n a : ℕ} (ha : 1 < a) : cyclotomicEval n a ≠ 0 :=
  (cyclotomicEval_pos ha).ne'

/-- For $a \ge 1$, `(Nat.cyclotomicEval n a : ℤ)` equals
`TauCeti.homogeneousCyclotomic n (a : ℤ) 1`. -/
theorem intCast_cyclotomicEval_eq_homogeneousCyclotomic {n a : ℕ} (ha : 1 ≤ a) :
    (cyclotomicEval n a : ℤ) = TauCeti.homogeneousCyclotomic n (a : ℤ) 1 := by
  rw [intCast_cyclotomicEval ha, TauCeti.homogeneousCyclotomic_one_right]

/-- Sharpness of $1 \le a$ in `Nat.intCast_cyclotomicEval_eq_homogeneousCyclotomic` at $(1, 0)$. -/
theorem intCast_cyclotomicEval_one_zero_ne_homogeneousCyclotomic :
    (cyclotomicEval 1 0 : ℤ) ≠ TauCeti.homogeneousCyclotomic 1 0 1 := by simp [cyclotomicEval_def]

/-- For $n > 0$ and $a \ge 1$, $\prod_{d \mid n} \lvert \Phi_d(a) \rvert = a^n - 1$. -/
theorem prod_cyclotomicEval_eq_pow_sub_one {n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a) :
    ∏ d ∈ n.divisors, cyclotomicEval d a = a ^ n - 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_prod, Nat.cast_sub (Nat.one_le_pow n a ha)]
  simp only [intCast_cyclotomicEval ha, Nat.cast_pow, Nat.cast_one]
  exact Polynomial.prod_cyclotomic_eval_eq_pow_sub_one hn (a : ℤ)

/-- If $d \mid n$ and $a \ge 1$, then `Nat.cyclotomicEval d a` divides $a^n - 1$. -/
theorem cyclotomicEval_dvd_pow_sub_one {d n a : ℕ} (hd : d ∣ n) (ha : 1 ≤ a) :
    cyclotomicEval d a ∣ a ^ n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← prod_cyclotomicEval_eq_pow_sub_one (Nat.pos_of_ne_zero hn) ha]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hd, hn⟩)

/-- For any prime $\ell$, $n > 0$, and $a > 1$,
$v_\ell(a^n - 1) = \sum_{d \mid n} v_\ell(\lvert \Phi_d(a) \rvert)$. -/
theorem padicValNat_pow_sub_one_eq_sum_cyclotomicEval {ℓ n a : ℕ} [Fact ℓ.Prime]
    (hn : 0 < n) (ha : 1 < a) :
    padicValNat ℓ (a ^ n - 1) = ∑ d ∈ n.divisors, padicValNat ℓ (cyclotomicEval d a) := by
  have hℓ : ℓ.Prime := Fact.out
  rw [← prod_cyclotomicEval_eq_pow_sub_one hn ha.le, padicValNat_def, ← Nat.factorization_def _ hℓ,
    Nat.factorization_prod_apply (fun d _ ↦ cyclotomicEval_ne_zero ha)]
  exact sum_congr rfl fun d _ ↦ by rw [Nat.factorization_def _ hℓ, ← padicValNat_def]

/-- Multiplicative Möbius inversion for `Nat.cyclotomicEval` in $\mathbb{Q}$ ($n > 0, a > 1$). -/
theorem cyclotomicEval_eq_prod_pow_sub_one_pow_moebius_rat {n a : ℕ} (hn : 0 < n) (ha : 1 < a) :
    (cyclotomicEval n a : ℚ) = ∏ d ∈ n.divisors, ((a : ℚ) ^ (n / d) - 1) ^ μ d := by
  have hf : ∀ m : ℕ, 0 < m → (cyclotomicEval m a : ℚ) ≠ 0 :=
    fun _ _ ↦ Nat.cast_ne_zero.mpr (cyclotomicEval_ne_zero ha)
  have hg : ∀ m : ℕ, 0 < m → (a : ℚ) ^ m - 1 ≠ 0 := fun m hm ↦
    sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast ha) hm.ne').ne'
  refine eq_prod_divisors_zpow_moebius hf hg (fun m hm ↦ ?_) hn
  have hcast := congr_arg (Nat.cast : ℕ → ℚ) (prod_cyclotomicEval_eq_pow_sub_one hm ha.le)
  rwa [Nat.cast_prod, Nat.cast_sub (Nat.one_le_pow m a ha.le), Nat.cast_pow, Nat.cast_one] at hcast

/-- Multiplicative Möbius inversion for `Nat.cyclotomicEval` in $\mathbb{R}$ ($n > 0, a > 1$). -/
theorem cyclotomicEval_eq_prod_pow_sub_one_pow_moebius_real {n a : ℕ} (hn : 0 < n) (ha : 1 < a) :
    (cyclotomicEval n a : ℝ) = ∏ d ∈ n.divisors, ((a : ℝ) ^ (n / d) - 1) ^ μ d := by
  simpa using congr_arg (Rat.cast : ℚ → ℝ)
    (cyclotomicEval_eq_prod_pow_sub_one_pow_moebius_rat hn ha)

/-- Additive Möbius inversion for $v_\ell(\lvert \Phi_n(a) \rvert)$ ($n > 0, a > 1$). -/
theorem padicValNat_cyclotomicEval_eq_sum_moebius {ℓ n a : ℕ} [Fact ℓ.Prime]
    (hn : 0 < n) (ha : 1 < a) :
    (padicValNat ℓ (cyclotomicEval n a) : ℤ) =
      ∑ d ∈ n.divisors, μ d * (padicValNat ℓ (a ^ (n / d) - 1) : ℤ) := by
  have hsum : ∀ m > 0, ∑ d ∈ m.divisors, (padicValNat ℓ (cyclotomicEval d a) : ℤ) =
      (padicValNat ℓ (a ^ m - 1) : ℤ) :=
    fun m hm ↦ by exact_mod_cast (padicValNat_pow_sub_one_eq_sum_cyclotomicEval hm ha).symm
  rw [← (sum_eq_iff_sum_smul_moebius_eq (R := ℤ)).mp hsum n hn,
    Nat.sum_divisorsAntidiagonal fun x y ↦ μ x • (padicValNat ℓ (a ^ y - 1) : ℤ)]
  simp

/-- If $p \nmid s'$, the divisors of $s'$ are disjoint from their $p$-multiples $p \cdot D(s')$. -/
theorem disjoint_divisors_image_mul_prime_of_not_dvd {p s' : ℕ} (hps' : ¬ p ∣ s') :
    Disjoint s'.divisors (s'.divisors.image (p * ·)) := by
  rw [Finset.disjoint_left]; rintro x hx hv
  rcases mem_image.mp hv with ⟨d, _, rfl⟩
  exact hps' ((dvd_mul_right p d).trans (dvd_of_mem_divisors hx))

/-- If $p$ is prime and $p \nmid s'$, the divisors of $p s'$ partition into $D(s')$ and
$p \cdot D(s')$. -/
theorem divisors_mul_prime_of_not_dvd {p s' : ℕ} (hp : p.Prime) (hps' : ¬ p ∣ s') :
    (p * s').divisors = s'.divisors ∪ s'.divisors.image (p * ·) := by
  have hs'0 : s' ≠ 0 := fun h ↦ hps' (h ▸ dvd_zero p)
  ext x
  simp only [mem_divisors, mem_union, mem_image, ne_eq, mul_eq_zero, hp.ne_zero, hs'0, or_self,
    not_false_eq_true, and_true]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (dvd_mul_of_dvd_right · p) fun ⟨d, hd, hx⟩ ↦
    hx ▸ mul_dvd_mul_left p hd⟩
  by_cases hpx : p ∣ x
  · rcases hpx with ⟨d, rfl⟩; exact Or.inr ⟨d, (mul_dvd_mul_iff_left hp.ne_zero).mp h, rfl⟩
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left h)

/-- Prime-divisor splitting for Möbius sums in an additive abelian group ($p$ prime, $p \nmid s'$):
$\sum_{d \mid p s'} \mu(d) f(n / d) = \sum_{d \mid s'} \mu(d) (f(n / d) - f(n / (p d)))$. -/
theorem sum_divisors_mul_prime_moebius_zsmul {A : Type*} [AddCommGroup A] {p s' : ℕ}
    (hp : p.Prime) (hps' : ¬ p ∣ s') (f : ℕ → A) (n : ℕ) :
    ∑ d ∈ (p * s').divisors, μ d • f (n / d) =
      ∑ d ∈ s'.divisors, μ d • (f (n / d) - f (n / (p * d))) := by
  rw [divisors_mul_prime_of_not_dvd hp hps',
    sum_union (disjoint_divisors_image_mul_prime_of_not_dvd hps'),
    sum_image (fun x _ y _ h ↦ mul_left_cancel₀ hp.ne_zero h), ← sum_add_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  have hcop := (hp.coprime_iff_not_dvd.mpr hps').coprime_dvd_right (dvd_of_mem_divisors hd)
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp, neg_one_mul,
    neg_zsmul, zsmul_sub, sub_eq_add_neg]

private lemma sum_divisors_mul_prime_moebius_padicValNat {ℓ p s' n a : ℕ}
    (hp : p.Prime) (hps' : ¬ p ∣ s') :
    ∑ d ∈ (p * s').divisors, μ d * (padicValNat ℓ (a ^ (n / d) - 1) : ℤ) =
      ∑ d ∈ s'.divisors,
        μ d * ((padicValNat ℓ (a ^ (n / d) - 1) : ℤ) -
          (padicValNat ℓ (a ^ (n / (p * d)) - 1) : ℤ)) := by
  simpa [zsmul_eq_mul] using sum_divisors_mul_prime_moebius_zsmul hp hps'
    (fun k ↦ (padicValNat ℓ (a ^ k - 1) : ℤ)) n

/-- Prime-divisor splitting for rational Möbius products ($p$ prime, $p \nmid s'$, $n > 0$, $a > 1$,
$p s' \mid n$): $\prod_{d \mid p s'} (a^{n/d} - 1)^{\mu(d)}$ equals
$\prod_{d \mid s'} ((a^{n/d} - 1) / (a^{n/(pd)} - 1))^{\mu(d)}$. -/
theorem prod_divisors_mul_prime_pow_sub_one_pow_moebius_rat {p s' n a : ℕ}
    (hp : p.Prime) (hps' : ¬ p ∣ s') (hn : 0 < n) (ha : 1 < a) (hdvd : p * s' ∣ n) :
    ∏ d ∈ (p * s').divisors, ((a : ℚ) ^ (n / d) - 1) ^ μ d =
      ∏ d ∈ s'.divisors, (((a : ℚ) ^ (n / d) - 1) / ((a : ℚ) ^ (n / (p * d)) - 1)) ^ μ d := by
  rw [divisors_mul_prime_of_not_dvd hp hps',
    prod_union (disjoint_divisors_image_mul_prime_of_not_dvd hps'),
    prod_image (fun x _ y _ h ↦ mul_left_cancel₀ hp.ne_zero h), ← prod_mul_distrib]
  refine prod_congr rfl fun d hd ↦ ?_
  have hcop := (hp.coprime_iff_not_dvd.mpr hps').coprime_dvd_right (dvd_of_mem_divisors hd)
  have hpd_n : p * d ∣ n := (mul_dvd_mul_left p (dvd_of_mem_divisors hd)).trans hdvd
  have hnpd_pos : 0 < n / (p * d) :=
    Nat.div_pos (le_of_dvd hn hpd_n) (Nat.mul_pos hp.pos (pos_of_mem_divisors hd))
  have hy : (a : ℚ) ^ (n / (p * d)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast ha) hnpd_pos.ne').ne'
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp, neg_one_mul]
  calc
    ((a : ℚ) ^ (n / d) - 1) ^ μ d * ((a : ℚ) ^ (n / (p * d)) - 1) ^ (-μ d)
      = ((((a : ℚ) ^ (n / d) - 1) / ((a : ℚ) ^ (n / (p * d)) - 1)) *
          ((a : ℚ) ^ (n / (p * d)) - 1)) ^ μ d * ((a : ℚ) ^ (n / (p * d)) - 1) ^ (-μ d) := by
        rw [div_mul_cancel₀ _ hy]
    _ = (((a : ℚ) ^ (n / d) - 1) / ((a : ℚ) ^ (n / (p * d)) - 1)) ^ μ d *
          (((a : ℚ) ^ (n / (p * d)) - 1) ^ μ d * ((a : ℚ) ^ (n / (p * d)) - 1) ^ (-μ d)) := by
        rw [mul_zpow, mul_assoc]
    _ = (((a : ℚ) ^ (n / d) - 1) / ((a : ℚ) ^ (n / (p * d)) - 1)) ^ μ d := by
        rw [← zpow_add₀ hy, add_neg_cancel, zpow_zero, mul_one]

end CyclotomicEval

end Nat

section LiftingTheExponent
open Finset

private lemma emultiplicity_int_eq_padicValInt {ℓ : ℕ} [Fact ℓ.Prime] {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (ℓ : ℤ) z = padicValInt ℓ z := by
  rw [← Int.emultiplicity_natAbs, padicValInt,
    multiplicity_eq_emultiplicity (Int.natAbs_ne_zero.mpr hz)]

private lemma padicValInt_eq_of_emultiplicity_eq {ℓ : ℕ} [Fact ℓ.Prime] {z : ℤ} {e : ℕ}
    (h : emultiplicity (ℓ : ℤ) z = e) : padicValInt ℓ z = e := by
  have hz : z ≠ 0 := by rintro rfl; simp [emultiplicity_zero_right] at h
  rw [emultiplicity_int_eq_padicValInt hz] at h; exact_mod_cast h

private lemma sub_one_ne_zero_of_padicValInt_eq {ℓ e : ℕ} {n : ℤ} (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) : n - 1 ≠ 0 :=
  fun h ↦ he.ne' (hn.symm.trans (by rw [h, padicValInt.zero]))

private lemma dvd_sub_one_of_padicValInt_eq {ℓ e : ℕ} {n : ℤ} (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) : (ℓ : ℤ) ∣ n - 1 := by
  by_contra h; exact he.ne' (hn.symm.trans (padicValInt.eq_zero_of_not_dvd h))

/-- If $(\ell : \mathbb{Z}) \mid b - 1$ and $\ell \nmid k$, then
$(\ell : \mathbb{Z}) \nmid \sum_{i=0}^{k-1} b^i$. -/
theorem not_dvd_geom_sum_of_dvd_sub_one {ℓ k : ℕ} {b : ℤ}
    (hdvd : (ℓ : ℤ) ∣ b - 1) (hk : ¬ ℓ ∣ k) : ¬ (ℓ : ℤ) ∣ ∑ i ∈ range k, b ^ i := by
  intro hsum
  have hsub_dvd : (ℓ : ℤ) ∣ ∑ i ∈ range k, (b ^ i - 1) :=
    dvd_sum fun i _ ↦ hdvd.trans (by simpa using sub_dvd_pow_sub_pow b 1 i)
  have heq : (∑ i ∈ range k, b ^ i) - ∑ i ∈ range k, (b ^ i - 1) = (k : ℤ) := by
    rw [← sum_sub_distrib]; simp
  exact hk (Int.natCast_dvd_natCast.mp (heq ▸ dvd_sub hsum hsub_dvd))

/-- If $e > 0$, $v_\ell(b - 1) = e$, and $\ell \nmid k$, then
$(\ell : \mathbb{Z}) \nmid \sum_{i=0}^{k-1} b^i$. -/
theorem not_dvd_geom_sum_of_padicValInt_eq {ℓ e k : ℕ} {b : ℤ} (he : 0 < e)
    (hb : padicValInt ℓ (b - 1) = e) (hk : ¬ ℓ ∣ k) : ¬ (ℓ : ℤ) ∣ ∑ i ∈ range k, b ^ i :=
  not_dvd_geom_sum_of_dvd_sub_one (dvd_sub_one_of_padicValInt_eq he hb) hk

/-- Lifting the Exponent (coprime case over $\mathbb{Z}$): if $\ell$ is prime, $e > 0$,
$v_\ell(n - 1) = e$, and $\ell \nmid k$, then $v_\ell(n^k - 1) = e$. -/
theorem padicValInt_pow_sub_one_of_not_dvd {ℓ e k : ℕ} {n : ℤ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) (hk : ¬ ℓ ∣ k) : padicValInt ℓ (n ^ k - 1) = e := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hn0 := sub_one_ne_zero_of_padicValInt_eq he hn
  have hndvd := not_dvd_geom_sum_of_padicValInt_eq he hn hk
  have hgeom_ne : (∑ i ∈ range k, n ^ i) ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  rw [← geom_sum_mul n k, padicValInt.mul hgeom_ne hn0, padicValInt.eq_zero_of_not_dvd hndvd,
    zero_add, hn]

/-- Lifting the Exponent (coprime case over $\mathbb{Z}$, `Nat.Coprime` formulation). -/
theorem padicValInt_pow_sub_one_of_coprime {ℓ e k : ℕ} {n : ℤ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hn : padicValInt ℓ (n - 1) = e) (hk : k.Coprime ℓ) : padicValInt ℓ (n ^ k - 1) = e :=
  padicValInt_pow_sub_one_of_not_dvd hℓ he hn (hℓ.coprime_iff_not_dvd.mp hk.symm)

/-- Lifting the Exponent (wild degree-$\ell$ case over $\mathbb{Z}$): if $\ell$ is an odd prime,
$e > 0$, $v_\ell(n - 1) = e$, and $v_\ell(k) = 1$, then $v_\ell(n^k - 1) = e + 1$. -/
theorem padicValInt_pow_sub_one_of_odd {ℓ e k : ℕ} {n : ℤ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (he : 0 < e) (hn : padicValInt ℓ (n - 1) = e) (hk : padicValNat ℓ k = 1) :
    padicValInt ℓ (n ^ k - 1) = e + 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hn0 := sub_one_ne_zero_of_padicValInt_eq he hn
  have hdvd := dvd_sub_one_of_padicValInt_eq he hn
  have hndvd : ¬ (ℓ : ℤ) ∣ n := fun h ↦ by
    have h1 : (ℓ : ℤ) ∣ n - (n - 1) := dvd_sub h hdvd
    rw [sub_sub_cancel] at h1; exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hk_mult : multiplicity ℓ k = 1 := Nat.padicValNat_def.symm.trans hk
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk_mult
  apply padicValInt_eq_of_emultiplicity_eq
  have hpow := Int.emultiplicity_pow_sub_pow hℓ hodd hdvd hndvd k
  rw [one_pow, emultiplicity_int_eq_padicValInt hn0, ← multiplicity_eq_emultiplicity hk0,
    hn, hk_mult] at hpow
  exact hpow

end LiftingTheExponent

namespace Nat

section LiftingTheExponentNat

private lemma padicValNat_pow_sub_one_eq_of_padicValInt {ℓ e k n m : ℕ} (he : 0 < e)
    (hn : padicValNat ℓ (n - 1) = e)
    (hint : padicValInt ℓ ((n : ℤ) - 1) = e → padicValInt ℓ ((n : ℤ) ^ k - 1) = m) :
    padicValNat ℓ (n ^ k - 1) = m := by
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · rw [zero_tsub, padicValNat_def, multiplicity_zero_right] at hn; omega
    · omega
  have hres := hint (by
    rw [← Nat.cast_one, ← Int.ofNat_sub hn1, padicValInt.of_nat, ← padicValNat_def, hn])
  rwa [← Nat.cast_pow, ← Nat.cast_one, ← Int.ofNat_sub (Nat.one_le_pow k n hn1),
    padicValInt.of_nat, ← padicValNat_def] at hres

/-- Lifting the Exponent (coprime case over $\mathbb{N}$): if $\ell$ is prime, $e > 0$,
$v_\ell(n - 1) = e$, and $\ell \nmid k$, then $v_\ell(n^k - 1) = e$. -/
theorem padicValNat_pow_sub_one_of_not_dvd {ℓ e k n : ℕ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hn : padicValNat ℓ (n - 1) = e) (hk : ¬ ℓ ∣ k) : padicValNat ℓ (n ^ k - 1) = e :=
  padicValNat_pow_sub_one_eq_of_padicValInt he hn (padicValInt_pow_sub_one_of_not_dvd hℓ he · hk)

/-- Lifting the Exponent (coprime case over $\mathbb{N}$, `Nat.Coprime` formulation). -/
theorem padicValNat_pow_sub_one_of_coprime {ℓ e k n : ℕ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hn : padicValNat ℓ (n - 1) = e) (hk : k.Coprime ℓ) : padicValNat ℓ (n ^ k - 1) = e :=
  padicValNat_pow_sub_one_of_not_dvd hℓ he hn (hℓ.coprime_iff_not_dvd.mp hk.symm)

/-- Lifting the Exponent (wild degree-$\ell$ case over $\mathbb{N}$): if $\ell$ is an odd prime,
$e > 0$, $v_\ell(n - 1) = e$, and $v_\ell(k) = 1$, then $v_\ell(n^k - 1) = e + 1$. -/
theorem padicValNat_pow_sub_one_of_odd {ℓ e k n : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (he : 0 < e) (hn : padicValNat ℓ (n - 1) = e) (hk : padicValNat ℓ k = 1) :
    padicValNat ℓ (n ^ k - 1) = e + 1 :=
  padicValNat_pow_sub_one_eq_of_padicValInt he hn
    (padicValInt_pow_sub_one_of_odd hℓ hodd he · hk)

end LiftingTheExponentNat

section RadicalValuation
open Finset Polynomial ArithmeticFunction

private lemma padicValNat_eq_zero_of_not_dvd {ℓ m : ℕ} (h : ¬ ℓ ∣ m) : padicValNat ℓ m = 0 := by
  rw [padicValNat_def, multiplicity_eq_zero_of_not_dvd h]

private lemma padicValNat_pos_of_dvd {ℓ m : ℕ} [Fact ℓ.Prime] (hm : m ≠ 0) (h : ℓ ∣ m) :
    0 < padicValNat ℓ m := by
  rw [padicValNat_def]; exact one_le_multiplicity_of_dvd hm h

/-- Prime-factorization multiplicity of $q \in \mathbb{N}$ in $\mathrm{rad}(m)$: equal to $1$ when
$q$ is a prime dividing a nonzero $m$, and $0$ otherwise. -/
theorem factorization_radical (q m : ℕ) :
    (UniqueFactorizationMonoid.radical m).factorization q =
      if q.Prime ∧ q ∣ m ∧ m ≠ 0 then 1 else 0 := by
  simp only [Nat.factorization_radical_apply, Nat.mem_primeFactors]

/-- For any prime $q$ and $m \in \mathbb{N}$, $v_q(\mathrm{rad}(m))$ equals $1$ if $q \mid m$ and
$m \ne 0$, and $0$ otherwise. -/
theorem padicValNat_radical {q : ℕ} [hq : Fact q.Prime] (m : ℕ) :
    padicValNat q (UniqueFactorizationMonoid.radical m) = if q ∣ m ∧ m ≠ 0 then 1 else 0 := by
  rw [padicValNat_def, ← Nat.factorization_def _ hq.out, factorization_radical]; simp [hq.out]

/-- Every squarefree divisor $d$ of a nonzero natural number $m$ divides $\mathrm{rad}(m)$. -/
theorem dvd_radical_of_dvd_of_squarefree {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hsf : Squarefree d) : d ∣ UniqueFactorizationMonoid.radical m := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  rw [← factorization_le_iff_dvd hd0 UniqueFactorizationMonoid.radical_ne_zero]
  intro p; rw [Nat.factorization_radical_apply]; split_ifs with hp
  · exact (squarefree_iff_factorization_le_one hd0).mp hsf p
  · have hpm : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    have hdm := (factorization_le_iff_dvd hd0 hm).mpr hd p; omega

private lemma orderOf_zmod_dvd_sub_one {ℓ a : ℕ} [Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) :
    orderOf (a : ZMod ℓ) ∣ ℓ - 1 :=
  ZMod.orderOf_dvd_card_sub_one (mt (ZMod.natCast_eq_zero_iff a ℓ).mp ha)

private lemma not_dvd_orderOf_zmod {ℓ a : ℕ} [hℓ : Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) :
    ¬ ℓ ∣ orderOf (a : ZMod ℓ) := fun h ↦ by
  have hle := le_of_dvd (Nat.sub_pos_of_lt hℓ.out.one_lt) (h.trans (orderOf_zmod_dvd_sub_one ha))
  have hlt := hℓ.out.one_lt; omega

/-- If $\ell$ is prime, $n > 0$, $a \ge 1$, and $\ell \mid a^n - 1$, then $\ell \nmid a$. -/
theorem not_dvd_of_dvd_pow_sub_one {ℓ n a : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (ha : 1 ≤ a) (hdiv : ℓ ∣ a ^ n - 1) : ¬ ℓ ∣ a := fun hℓa ↦ by
  have h2 : ℓ ∣ a ^ n - (a ^ n - 1) := Nat.dvd_sub (dvd_pow hℓa hn.ne') hdiv
  rw [Nat.sub_sub_self (Nat.one_le_pow n a ha)] at h2; exact hℓ.not_dvd_one h2

/-- If $a \ge 1$ and $\ell \mid a^n - 1$, then the multiplicative order of $a$ in
$\mathbb{Z}/\ell\mathbb{Z}$ divides $n$. -/
theorem orderOf_zmod_dvd_of_dvd_pow_sub_one {ℓ n a : ℕ} (ha : 1 ≤ a)
    (hdiv : ℓ ∣ a ^ n - 1) : orderOf (a : ZMod ℓ) ∣ n :=
  (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha n).mp hdiv

/-- If $n > 0$, $a \ge 1$, and $\ell \mid a^n - 1$, then the multiplicative order of $a$ in
$\mathbb{Z}/\ell\mathbb{Z}$ is positive. -/
theorem orderOf_zmod_pos_of_dvd_pow_sub_one {ℓ n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a)
    (hdiv : ℓ ∣ a ^ n - 1) : 0 < orderOf (a : ZMod ℓ) :=
  pos_of_dvd_of_pos (orderOf_zmod_dvd_of_dvd_pow_sub_one ha hdiv) hn

/-- If $\ell$ is prime, $n > 0$, $a \ge 1$, and $\ell \mid a^n - 1$, then $\ell$ does not divide
the multiplicative order of $a$ in $\mathbb{Z}/\ell\mathbb{Z}$. -/
theorem not_dvd_orderOf_zmod_of_dvd_pow_sub_one {ℓ n a : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (ha : 1 ≤ a) (hdiv : ℓ ∣ a ^ n - 1) : ¬ ℓ ∣ orderOf (a : ZMod ℓ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact not_dvd_orderOf_zmod (not_dvd_of_dvd_pow_sub_one hℓ hn ha hdiv)

private lemma dvd_pow_sub_one_of_dvd_cyclotomicEval {ℓ n a : ℕ} (ha : 1 ≤ a)
    (h : ℓ ∣ cyclotomicEval n a) : ℓ ∣ a ^ n - 1 :=
  h.trans (cyclotomicEval_dvd_pow_sub_one dvd_rfl ha)

private lemma div_orderOf_zmod_ne_zero {ℓ n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a)
    (hdiv : ℓ ∣ a ^ n - 1) : n / orderOf (a : ZMod ℓ) ≠ 0 :=
  (Nat.div_pos (le_of_dvd hn (orderOf_zmod_dvd_of_dvd_pow_sub_one ha hdiv))
    (orderOf_zmod_pos_of_dvd_pow_sub_one hn ha hdiv)).ne'

/-- If $\ell$ is prime, $n > 0$, $a > 1$, and $\ell \mid a^n - 1$, the Möbius sum for
$v_\ell(\lvert \Phi_n(a) \rvert)$ restricts to divisors of
$\mathrm{rad}(n / \mathrm{ord}_{\mathbb{Z}/\ell\mathbb{Z}}(a))$. -/
theorem padicValNat_cyclotomicEval_eq_sum_radical_divisors {ℓ n a : ℕ} [Fact ℓ.Prime]
    (hn : 0 < n) (ha : 1 < a) (hdiv : ℓ ∣ a ^ n - 1) :
    (padicValNat ℓ (cyclotomicEval n a) : ℤ) =
      ∑ d ∈ (UniqueFactorizationMonoid.radical (n / orderOf (a : ZMod ℓ))).divisors,
        μ d * (padicValNat ℓ (a ^ (n / d) - 1) : ℤ) := by
  have ha0 : 0 < a := by omega
  set k := orderOf (a : ZMod ℓ)
  have hkdvd : k ∣ n := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  rw [padicValNat_cyclotomicEval_eq_sum_moebius hn ha]; symm
  refine sum_subset (divisors_subset_of_dvd hn.ne'
    (UniqueFactorizationMonoid.radical_dvd_self.trans (div_dvd_of_dvd hkdvd))) fun d hd hds ↦ ?_
  by_cases hsf : Squarefree d
  · have hd_not_dvd : ¬ d ∣ n / k := fun h ↦
      hds (mem_divisors.mpr ⟨dvd_radical_of_dvd_of_squarefree hnk0 h hsf,
        UniqueFactorizationMonoid.radical_ne_zero⟩)
    have hk_not_dvd : ¬ k ∣ n / d := fun h ↦ hd_not_dvd <| by
      rwa [Nat.dvd_div_iff_mul_dvd hkdvd, mul_comm,
        ← Nat.dvd_div_iff_mul_dvd (dvd_of_mem_divisors hd)]
    have hℓ_not_dvd := mt (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 (n / d)).mp hk_not_dvd
    rw [padicValNat_eq_zero_of_not_dvd hℓ_not_dvd, Nat.cast_zero, mul_zero]
  · rw [moebius_eq_zero_of_not_squarefree hsf, zero_mul]

/-- If a prime $\ell$ divides `Nat.cyclotomicEval n a` ($n > 0, a > 1$), then any prime dividing
$n / \mathrm{ord}_{\mathbb{Z}/\ell\mathbb{Z}}(a)$ equals $\ell$. -/
theorem eq_of_prime_dvd_div_orderOf_of_dvd_cyclotomicEval {ℓ p n a : ℕ} (hℓ : ℓ.Prime)
    (hp : p.Prime) (hn : 0 < n) (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a)
    (hp_dvd : p ∣ n / orderOf (a : ZMod ℓ)) : p = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha0 : 0 < a := by omega
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hkdvd := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  rcases (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hnk0).mpr hp_dvd with
    ⟨s', hs'⟩
  have hps' : ¬ p ∣ s' := fun h ↦ by
    have hsq := UniqueFactorizationMonoid.squarefree_radical (a := n / orderOf (a : ZMod ℓ)) p
    rw [hs'] at hsq; exact hp.not_isUnit (hsq (mul_dvd_mul_left p h))
  by_contra hpℓ
  have hval := padicValNat_cyclotomicEval_eq_sum_radical_divisors hn ha hdiv
  rw [hs', sum_divisors_mul_prime_moebius_padicValNat hp hps'] at hval
  have hzero : ∀ d ∈ s'.divisors,
      (padicValNat ℓ (a ^ (n / d) - 1) : ℤ) - (padicValNat ℓ (a ^ (n / (p * d)) - 1) : ℤ) = 0 := by
    intro d hd
    have hpd_nk : p * d ∣ n / orderOf (a : ZMod ℓ) :=
      (hs' ▸ mul_dvd_mul_left p (dvd_of_mem_divisors hd)).trans
        UniqueFactorizationMonoid.radical_dvd_self
    have hpd_n : p * d ∣ n := hpd_nk.trans (div_dvd_of_dvd hkdvd)
    have hk_npd : orderOf (a : ZMod ℓ) ∣ n / (p * d) := by
      rw [Nat.dvd_div_iff_mul_dvd hpd_n, mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hkdvd).mp hpd_nk
    have hℓ_npd := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 (n / (p * d))).mpr hk_npd
    have hnpd_pos : 0 < n / (p * d) :=
      Nat.div_pos (le_of_dvd hn hpd_n) (Nat.mul_pos hp.pos (pos_of_mem_divisors hd))
    have he_pos := padicValNat_pos_of_dvd
      (Nat.sub_ne_zero_of_lt (one_lt_pow hnpd_pos.ne' ha)) hℓ_npd
    have hnd_eq : a ^ (n / d) = (a ^ (n / (p * d))) ^ p := by
      have hdp_n : d * p ∣ n := mul_comm p d ▸ hpd_n
      have hp_nd : p ∣ n / d := (Nat.dvd_div_iff_mul_dvd (dvd_of_mul_right_dvd hdp_n)).mpr hdp_n
      rw [← pow_mul, mul_comm p d, ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel hp_nd]
    have hnot_dvd : ¬ ℓ ∣ p := fun h ↦ hpℓ ((prime_dvd_prime_iff_eq hℓ hp).mp h).symm
    rw [hnd_eq, padicValNat_pow_sub_one_of_not_dvd hℓ he_pos rfl hnot_dvd, sub_self]
  rw [sum_eq_zero fun d hd ↦ by rw [hzero d hd, mul_zero]] at hval
  have hpos := padicValNat_pos_of_dvd (cyclotomicEval_ne_zero ha) hℓ_cyc
  omega

/-- If a prime $\ell$ divides `Nat.cyclotomicEval n a` ($a > 1$) and $\ell \nmid n$, then $a$ has
multiplicative order $n$ in $\mathbb{Z}/\ell\mathbb{Z}$. -/
theorem orderOf_zmod_eq_of_prime_dvd_cyclotomicEval_of_not_dvd {ℓ n a : ℕ} (hℓ : ℓ.Prime)
    (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a) (hℓn : ¬ ℓ ∣ n) :
    orderOf (a : ZMod ℓ) = n := by
  have ha0 : 0 < a := by omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hℓn (h0 ▸ dvd_zero ℓ)
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hkdvd := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  set k := orderOf (a : ZMod ℓ)
  have hs1 : UniqueFactorizationMonoid.radical (n / k) = 1 := by
    by_contra hs_ne1
    have hp := minFac_prime hs_ne1
    have hp_dvd : (UniqueFactorizationMonoid.radical (n / k)).minFac ∣ n / k :=
      (minFac_dvd _).trans UniqueFactorizationMonoid.radical_dvd_self
    have hp_eq := eq_of_prime_dvd_div_orderOf_of_dvd_cyclotomicEval hℓ hp hn ha hℓ_cyc hp_dvd
    exact hℓn ((hp_eq ▸ hp_dvd).trans (div_dvd_of_dvd hkdvd))
  have hnk1 : n / k = 1 :=
    le_antisymm (Nat.radical_eq_one_iff.mp hs1) (Nat.one_le_iff_ne_zero.mpr hnk0)
  simpa [hnk1] using Nat.div_mul_cancel hkdvd

/-- If a prime $\ell$ divides both `Nat.cyclotomicEval n a` and $n$ ($n > 0, a > 1$), then
$\mathrm{rad}(n / \mathrm{ord}_{\mathbb{Z}/\ell\mathbb{Z}}(a)) = \ell$. -/
theorem radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval {ℓ n a : ℕ} (hℓ : ℓ.Prime)
    (hn : 0 < n) (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a) (hℓn : ℓ ∣ n) :
    UniqueFactorizationMonoid.radical (n / orderOf (a : ZMod ℓ)) = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha0 : 0 < a := by omega
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hna := not_dvd_of_dvd_pow_sub_one hℓ hn ha.le hdiv
  have hkdvd := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 n).mp hdiv
  have hnk0 := div_orderOf_zmod_ne_zero hn ha.le hdiv
  set k := orderOf (a : ZMod ℓ)
  have hℓ_nk : ℓ ∣ n / k :=
    (hℓ.coprime_iff_not_dvd.mpr (not_dvd_orderOf_zmod hna)).dvd_of_dvd_mul_right
      ((Nat.div_mul_cancel hkdvd).symm ▸ hℓn)
  have hpf : (n / k).primeFactors = {ℓ} := by
    ext p
    simp only [mem_primeFactors, ne_eq, hnk0, not_false_eq_true, and_true, mem_singleton]
    exact ⟨fun ⟨hp, hp_dvd⟩ ↦
      eq_of_prime_dvd_div_orderOf_of_dvd_cyclotomicEval hℓ hp hn ha hℓ_cyc hp_dvd,
      fun h ↦ h ▸ ⟨hℓ, hℓ_nk⟩⟩
  simp [Nat.radical_eq_prod_primeFactors, hpf]

/-- If an odd prime $\ell$ divides both `Nat.cyclotomicEval n a` and $n$ ($n > 0, a > 1$), then
$v_\ell(\lvert \Phi_n(a) \rvert) = 1$. -/
theorem padicValNat_cyclotomicEval_eq_one_of_odd_of_dvd {ℓ n a : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hn : 0 < n) (ha : 1 < a) (hℓ_cyc : ℓ ∣ cyclotomicEval n a) (hℓn : ℓ ∣ n) :
    padicValNat ℓ (cyclotomicEval n a) = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha0 : 0 < a := by omega
  have hdiv := dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le hℓ_cyc
  have hna := not_dvd_of_dvd_pow_sub_one hℓ hn ha.le hdiv
  set k := orderOf (a : ZMod ℓ)
  have hkdvd : k ∣ n := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 n).mp hdiv
  have hrad := radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval hℓ hn ha hℓ_cyc hℓn
  have hval := padicValNat_cyclotomicEval_eq_sum_radical_divisors hn ha hdiv
  rw [hrad, ← mul_one ℓ, sum_divisors_mul_prime_moebius_padicValNat hℓ hℓ.not_dvd_one] at hval
  simp only [mul_one, divisors_one, sum_singleton, ArithmeticFunction.moebius_apply_one,
    Nat.div_one, one_mul] at hval
  have hk_nℓ : k ∣ n / ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr (not_dvd_orderOf_zmod hna)).symm.dvd_of_dvd_mul_left
      ((Nat.mul_div_cancel' hℓn).symm ▸ hkdvd)
  have hℓ_anℓ := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha0 (n / ℓ)).mpr hk_nℓ
  have hanℓ_pos : 0 < n / ℓ := Nat.div_pos (le_of_dvd hn hℓn) hℓ.pos
  have he_pos := padicValNat_pos_of_dvd
    (Nat.sub_ne_zero_of_lt (one_lt_pow hanℓ_pos.ne' ha)) hℓ_anℓ
  have hself : padicValNat ℓ ℓ = 1 := by rw [padicValNat_def, Nat.multiplicity_self hℓ.one_lt]
  have hcong := padicValNat_pow_sub_one_of_odd hℓ hodd he_pos rfl hself
  rw [← pow_mul, Nat.div_mul_cancel hℓn] at hcong; omega

/-- Closed form at dyadic prime powers: for $t \ge 1$ and $a \ge 1$,
$\lvert \Phi_{2^{t+1}}(a) \rvert = (a^{2^{t-1}})^2 + 1$. -/
theorem cyclotomicEval_two_pow_succ {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) :
    cyclotomicEval (2 ^ (t + 1)) a = (a ^ (2 ^ (t - 1))) ^ 2 + 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [intCast_cyclotomicEval ha, cyclotomic_prime_pow_eq_geom_sum prime_two]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := Nat.exists_eq_add_of_le' ht
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    eval_add, eval_pow, eval_one, eval_X, Nat.add_sub_cancel]
  push_cast; ring

/-- For $n \ge 3$, $a > 1$, and $2 \mid n$, $v_2(\lvert \Phi_n(a) \rvert) \le 1$. -/
theorem padicValNat_two_cyclotomicEval_le_one_of_dvd {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a)
    (h2n : 2 ∣ n) : padicValNat 2 (cyclotomicEval n a) ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  by_cases h2_cyc : 2 ∣ cyclotomicEval n a
  · have hn0 : 0 < n := by omega
    have hna := not_dvd_of_dvd_pow_sub_one prime_two hn0 ha.le
      (dvd_pow_sub_one_of_dvd_cyclotomicEval ha.le h2_cyc)
    have hk1 : orderOf (a : ZMod 2) = 1 := Nat.dvd_one.mp (orderOf_zmod_dvd_sub_one hna)
    have hrad := radical_div_orderOf_eq_self_of_dvd_of_dvd_cyclotomicEval
      prime_two hn0 ha h2_cyc h2n
    rw [hk1, Nat.div_one] at hrad
    have hpf : n.primeFactors = {2} := by
      ext p
      simp only [mem_primeFactors, ne_eq, hn0.ne', not_false_eq_true, and_true, mem_singleton]
      exact ⟨fun ⟨hp, hpn⟩ ↦ (prime_dvd_prime_iff_eq hp prime_two).mp
        (hrad ▸ (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hn0.ne').mpr hpn),
        fun h ↦ h ▸ ⟨prime_two, h2n⟩⟩
    have hn_pow : n = 2 ^ n.factorization 2 := by
      have h := prod_primeFactors_pow_factorization hn0.ne'; rwa [hpf, prod_singleton] at h
    have hr2 : 2 ≤ n.factorization 2 := by
      by_contra! hr; interval_cases n.factorization 2 <;> omega
    obtain ⟨t, ht, ht1⟩ : ∃ t, n.factorization 2 = t + 1 ∧ 1 ≤ t :=
      ⟨n.factorization 2 - 1, by omega, by omega⟩
    rw [hn_pow, ht, cyclotomicEval_two_pow_succ ht1 ha.le]
    by_contra! hgt; rw [padicValNat_def] at hgt
    have h4 : 2 ^ 2 ∣ (a ^ 2 ^ (t - 1)) ^ 2 + 1 := (multiplicity_dvd_iff_le (by positivity)).mpr hgt
    obtain ⟨m, hm⟩ : Odd (a ^ 2 ^ (t - 1)) :=
      (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hna)).pow
    have hodd_b : Odd (a ^ 2 ^ (t - 1) : ℤ) := ⟨m, by exact_mod_cast hm⟩
    have hmod := Int.sq_emod_four_eq_one_of_odd hodd_b
    have h4_int : (4 : ℤ) ∣ (a ^ 2 ^ (t - 1) : ℤ) ^ 2 + 1 := by exact_mod_cast h4
    omega
  · rw [padicValNat_eq_zero_of_not_dvd h2_cyc]; omega

/-- For $n \ge 3$, $a > 1$, and any prime $\ell \mid n$, $v_\ell(\lvert \Phi_n(a) \rvert) \le 1$. -/
theorem padicValNat_cyclotomicEval_le_one_of_dvd {ℓ n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a)
    (hℓ : ℓ.Prime) (hℓn : ℓ ∣ n) : padicValNat ℓ (cyclotomicEval n a) ≤ 1 := by
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · exact padicValNat_two_cyclotomicEval_le_one_of_dvd hn ha hℓn
  · by_cases hℓ_cyc : ℓ ∣ cyclotomicEval n a
    · exact (padicValNat_cyclotomicEval_eq_one_of_odd_of_dvd hℓ hodd (by omega) ha hℓ_cyc hℓn).le
    · rw [padicValNat_eq_zero_of_not_dvd hℓ_cyc]; omega

/-- Sharpness of $3 \le n$ in `Nat.padicValNat_cyclotomicEval_le_one_of_dvd` at $(2, 3)$. -/
theorem padicValNat_two_cyclotomicEval_two_three :
    padicValNat 2 (cyclotomicEval 2 3) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  rw [cyclotomicEval_two, padicValNat_def, show (3 : ℕ) + 1 = 2 ^ 2 from rfl,
    Nat.multiplicity_prime_pow 2]

end RadicalValuation

section TotientBound

private lemma pow_le_totient_sq_of_prime {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hne : p ^ e ≠ 2) :
    p ^ e ≤ (p ^ e).totient ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := Nat.exists_eq_add_of_le' he
  rw [totient_prime_pow_succ hp k, mul_pow, ← pow_mul]
  rcases hp.eq_two_or_odd with rfl | _
  · rcases k with _ | k
    · exact (hne rfl).elim
    · calc
        2 ^ (k + 1 + 1) ≤ 2 ^ ((k + 1) * 2) * 1 := by
          rw [mul_one]; exact Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 ^ ((k + 1) * 2) * (2 - 1) ^ 2 := by norm_num
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp_sq : p ≤ (p - 1) ^ 2 := by nlinarith [Nat.sub_add_cancel hp.one_lt.le]
    exact (pow_succ p k).trans_le
      (Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) hp_sq)

/-- Quadratic lower bound on Euler's totient function for odd $m$: $m \le \varphi(m)^2$. -/
theorem le_totient_sq_of_odd {m : ℕ} (hm : Odd m) : m ≤ m.totient ^ 2 := by
  induction m using recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    exact pow_le_totient_sq_of_prime hp hk (fun h ↦ Nat.not_odd_iff_even.mpr even_two (h ▸ hm))
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨ha_odd, hb_odd⟩ := Nat.odd_mul.mp hm
    rw [totient_mul hab, mul_pow]; exact Nat.mul_le_mul (iha ha_odd) (ihb hb_odd)

/-- Universal quadratic lower bound on Euler's totient function: $n \le 2 \varphi(n)^2$. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  obtain ⟨k, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd hn0
  have hcop : (2 ^ k).Coprime m :=
    (prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat).pow_left k
  rw [totient_mul hcop, mul_pow, ← mul_assoc]
  refine Nat.mul_le_mul ?_ (le_totient_sq_of_odd hm_odd)
  rcases k with _ | k
  · simp
  · rw [totient_prime_pow_succ prime_two k]
    simp only [Nat.reduceSub, mul_one, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Sharpness witness for `Nat.le_two_mul_totient_sq`: equality holds at $n = 2 > 0$. -/
theorem exists_eq_two_mul_totient_sq : ∃ n : ℕ, 0 < n ∧ n = 2 * n.totient ^ 2 :=
  ⟨2, by decide, by decide⟩

/-- Real square-root form of the totient lower bound: $\sqrt{n / 2} \le \varphi(n)$. -/
theorem sqrt_half_le_totient (n : ℕ) : Real.sqrt ((n : ℝ) / 2) ≤ (n.totient : ℝ) := by
  rw [Real.sqrt_le_iff]; refine ⟨Nat.cast_nonneg _, ?_⟩
  have h : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq n
  linarith

end TotientBound

end Nat

section InfiniteProductLowerBound
open Finset Polynomial ArithmeticFunction

private lemma seventeen_div_sixty_four_add_le_prod_range (n : ℕ) :
    (17 : ℝ) / 64 + (3 / 4) * ((2 : ℝ)⁻¹) ^ (n + 1) ≤
      ∏ i ∈ range n, (1 - ((2 : ℝ)⁻¹) ^ (i + 1)) := by
  induction n with
  | zero => simp only [range_zero, prod_empty]; norm_num
  | succ n ih =>
    rw [prod_range_succ]
    rcases n with _ | _ | n
    · norm_num
    · norm_num [prod_range_succ]
    · have hx_pos : 0 ≤ ((2 : ℝ)⁻¹) ^ (n + 2 + 1) := by positivity
      have hx_le : ((2 : ℝ)⁻¹) ^ (n + 2 + 1) ≤ 1 / 8 :=
        (pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (n := n + 2 + 1) (m := 3)
          (by positivity) (by norm_num) (by omega)).trans_eq (by norm_num)
      have h1 : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (n + 2 + 1) := by linarith
      calc
        (17 : ℝ) / 64 + (3 / 4) * ((2 : ℝ)⁻¹) ^ (n + 2 + 1 + 1) =
            (17 / 64 + (3 / 4) * ((2 : ℝ)⁻¹) ^ (n + 2 + 1)) * (1 - ((2 : ℝ)⁻¹) ^ (n + 2 + 1)) -
              ((2 : ℝ)⁻¹) ^ (n + 2 + 1) * (7 / 64 - (3 / 4) * ((2 : ℝ)⁻¹) ^ (n + 2 + 1)) := by
          rw [pow_succ ((2 : ℝ)⁻¹) (n + 2 + 1)]; ring
        _ ≤ (17 / 64 + (3 / 4) * ((2 : ℝ)⁻¹) ^ (n + 2 + 1)) *
              (1 - ((2 : ℝ)⁻¹) ^ (n + 2 + 1)) := by nlinarith
        _ ≤ (∏ i ∈ range (n + 2), (1 - ((2 : ℝ)⁻¹) ^ (i + 1))) *
              (1 - ((2 : ℝ)⁻¹) ^ (n + 2 + 1)) := mul_le_mul_of_nonneg_right ih h1

/-- Any $[0, 1]$-valued real family has unconditional infinite product equal to the infimum of its
finite partial products. -/
theorem hasProd_ciInf_of_le_one {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : HasProd f (⨅ s : Finset ι, ∏ i ∈ s, f i) := by
  classical
  exact tendsto_atTop_ciInf
    (fun _ _ hst ↦ prod_mono_of_subset_of_le_one₀ hst (fun i _ ↦ h0 i)
      (fun _ _ ↦ le_rfl) (fun i _ _ ↦ h1 i))
    ⟨0, Set.forall_mem_range.2 fun _ ↦ prod_nonneg fun i _ ↦ h0 i⟩

/-- Any $[0, 1]$-valued real family is unconditionally multipliable. -/
theorem multipliable_of_nonneg_of_le_one {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : Multipliable f :=
  ⟨_, hasProd_ciInf_of_le_one h0 h1⟩

/-- The unconditional infinite product of any $[0, 1]$-valued real family equals the infimum of its
finite partial products. -/
theorem tprod_eq_ciInf_of_le_one {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : ∏' i, f i = ⨅ s : Finset ι, ∏ i ∈ s, f i :=
  (hasProd_ciInf_of_le_one h0 h1).tprod_eq

private lemma tprod_le_prod_of_le_one {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (s : Finset ι) : ∏' i, f i ≤ ∏ i ∈ s, f i := by
  rw [tprod_eq_ciInf_of_le_one h0 h1]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ prod_nonneg fun i _ ↦ h0 i⟩ s

private lemma one_sub_inv_pow_nonneg {a : ℕ} (ha : 1 ≤ a) (i : ℕ) :
    0 ≤ 1 - ((a : ℝ)⁻¹) ^ (i + 1) := by
  have hpow : ((a : ℝ)⁻¹) ^ (i + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast ha))
  linarith

private lemma one_sub_inv_pow_le_one (a i : ℕ) : 1 - ((a : ℝ)⁻¹) ^ (i + 1) ≤ 1 := by
  have hpow : 0 ≤ ((a : ℝ)⁻¹) ^ (i + 1) := by positivity
  linarith

/-- Finite dyadic partial-product lower bound:
$\frac{1}{4} + 2^{-(n+1)} \le \prod_{k=1}^n (1 - 2^{-k})$ for every $n \in \mathbb{N}$. -/
theorem quarter_add_two_inv_pow_le_prod_Icc (n : ℕ) :
    (1 : ℝ) / 4 + ((2 : ℝ)⁻¹) ^ (n + 1) ≤ ∏ k ∈ Icc 1 n, (1 - ((2 : ℝ)⁻¹) ^ k) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rcases n with _ | m
    · simp; norm_num
    · have hx0 : 0 ≤ ((2 : ℝ)⁻¹) ^ (m + 2) := by positivity
      have hx1 : ((2 : ℝ)⁻¹) ^ (m + 2) ≤ 1 / 4 :=
        (pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (n := m + 2) (m := 2)
          (by positivity) (by norm_num) (by omega)).trans_eq (by norm_num)
      calc
        (1 : ℝ) / 4 + ((2 : ℝ)⁻¹) ^ (m + 2 + 1)
          = (1 / 4 + ((2 : ℝ)⁻¹) ^ (m + 2)) * (1 - ((2 : ℝ)⁻¹) ^ (m + 2)) -
              ((2 : ℝ)⁻¹) ^ (m + 2) * (1 / 4 - ((2 : ℝ)⁻¹) ^ (m + 2)) := by
            rw [pow_succ ((2 : ℝ)⁻¹) (m + 2)]; ring
        _ ≤ (1 / 4 + ((2 : ℝ)⁻¹) ^ (m + 2)) * (1 - ((2 : ℝ)⁻¹) ^ (m + 2)) := by nlinarith
        _ ≤ (∏ k ∈ Icc 1 (m + 1), (1 - ((2 : ℝ)⁻¹) ^ k)) * (1 - ((2 : ℝ)⁻¹) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_right ih (by linarith)

/-- For every $n \in \mathbb{N}$, $\frac{1}{4} < \prod_{k=1}^n (1 - 2^{-k})$. -/
theorem quarter_lt_prod_Icc_one_sub_two_inv_pow (n : ℕ) :
    (1 : ℝ) / 4 < ∏ k ∈ Icc 1 n, (1 - ((2 : ℝ)⁻¹) ^ k) := by
  have hle := quarter_add_two_inv_pow_le_prod_Icc n
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (n + 1) := by positivity
  linarith

/-- For $a \ge 1$, the sequence $i \mapsto 1 - a^{-(i+1)}$ is multipliable in $\mathbb{R}$. -/
theorem multipliable_one_sub_inv_pow {a : ℕ} (ha : 1 ≤ a) :
    Multipliable (fun i : ℕ ↦ 1 - ((a : ℝ)⁻¹) ^ (i + 1)) :=
  multipliable_of_nonneg_of_le_one (one_sub_inv_pow_nonneg ha) (one_sub_inv_pow_le_one a)

/-- The dyadic Euler infinite product $\prod_{i=0}^\infty (1 - 2^{-(i+1)})$ exceeds $1 / 4$. -/
theorem quarter_lt_tprod_one_sub_two_inv_pow :
    (1 : ℝ) / 4 < ∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1)) := by
  have h0 : ∀ i : ℕ, (0 : ℝ) ≤ 1 - ((2 : ℝ)⁻¹) ^ (i + 1) :=
    fun i ↦ by simpa using one_sub_inv_pow_nonneg (a := 2) (by decide) i
  have h1 : ∀ i : ℕ, 1 - ((2 : ℝ)⁻¹) ^ (i + 1) ≤ 1 := fun _ ↦ by simp
  have hle : (17 : ℝ) / 64 ≤ ∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1)) := by
    rw [tprod_eq_ciInf_of_le_one h0 h1]; refine le_ciInf fun s ↦ ?_
    have hsub : s ⊆ range (s.sup id + 1) :=
      fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    have hprod := prod_mono_of_subset_of_le_one₀ hsub
      (fun i _ ↦ h0 i) (fun _ _ ↦ le_rfl) (fun i _ _ ↦ h1 i)
    have h17 := seventeen_div_sixty_four_add_le_prod_range (s.sup id + 1)
    have hpos : 0 ≤ (3 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ (s.sup id + 1 + 1) := by positivity
    linarith
  linarith

/-- Monotonicity of the Euler infinite product in the base: for $a > 1$,
$\prod_{i=0}^\infty (1 - 2^{-(i+1)}) \le \prod_{i=0}^\infty (1 - a^{-(i+1)})$. -/
theorem tprod_one_sub_two_inv_pow_le_tprod_one_sub_inv_pow {a : ℕ} (ha : 1 < a) :
    (∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1))) ≤ ∏' i : ℕ, (1 - ((a : ℝ)⁻¹) ^ (i + 1)) := by
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h0 : ∀ i : ℕ, (0 : ℝ) ≤ 1 - ((2 : ℝ)⁻¹) ^ (i + 1) :=
    fun i ↦ by simpa using one_sub_inv_pow_nonneg (a := 2) (by decide) i
  have h1 : ∀ i : ℕ, 1 - ((2 : ℝ)⁻¹) ^ (i + 1) ≤ 1 :=
    fun _ ↦ by simp
  rw [tprod_eq_ciInf_of_le_one (one_sub_inv_pow_nonneg ha.le) (one_sub_inv_pow_le_one a)]
  refine le_ciInf fun s ↦ (tprod_le_prod_of_le_one h0 h1 s).trans ?_
  refine prod_le_prod₀ (fun i _ ↦ h0 i) (fun i _ ↦ ?_)
  have hpow : ((a : ℝ)⁻¹) ^ (i + 1) ≤ ((2 : ℝ)⁻¹) ^ (i + 1) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) ha2) (i + 1)
  linarith

/-- For $a > 1$, the infinite product $\prod_{i=0}^\infty (1 - a^{-(i+1)})$ is positive. -/
theorem tprod_one_sub_inv_pow_pos {a : ℕ} (ha : 1 < a) :
    0 < ∏' i : ℕ, (1 - ((a : ℝ)⁻¹) ^ (i + 1)) :=
  lt_of_lt_of_le (by positivity)
    (quarter_lt_tprod_one_sub_two_inv_pow.le.trans
      (tprod_one_sub_two_inv_pow_le_tprod_one_sub_inv_pow ha))

/-- The constant infinite product $\prod_{i=0}^\infty (1 - 2^{-1})$ diverges to $0$. -/
theorem tprod_one_sub_two_inv_const_eq_zero : (∏' _ : ℕ, (1 - (2 : ℝ)⁻¹)) = 0 := by
  have h0 : ∀ _ : ℕ, (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ := fun _ ↦ by norm_num
  have h1 : ∀ _ : ℕ, 1 - (2 : ℝ)⁻¹ ≤ (1 : ℝ) := fun _ ↦ by norm_num
  have hI_nonneg : 0 ≤ ∏' _ : ℕ, (1 - (2 : ℝ)⁻¹) := by
    rw [tprod_eq_ciInf_of_le_one h0 h1]; exact le_ciInf fun s ↦ prod_nonneg fun i _ ↦ h0 i
  have hI_two : 2 * (∏' _ : ℕ, (1 - (2 : ℝ)⁻¹)) ≤ ∏' _ : ℕ, (1 - (2 : ℝ)⁻¹) := by
    rw [tprod_eq_ciInf_of_le_one h0 h1]; refine le_ciInf fun s ↦ ?_
    have hm : s.sup id + 1 ∉ s := fun h ↦ by
      have hle_sup : s.sup id + 1 ≤ s.sup id := le_sup (f := id) h
      omega
    have hle := tprod_le_prod_of_le_one h0 h1 (insert (s.sup id + 1) s)
    rw [prod_insert hm, tprod_eq_ciInf_of_le_one h0 h1] at hle; linarith
  linarith

namespace Nat

private lemma sum_divisors_moebius_mul_div {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, μ d * ((n / d : ℕ) : ℤ) = (n.totient : ℤ) := by
  have htot : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, (d.totient : ℤ) = (m : ℤ) :=
    fun m _ ↦ by exact_mod_cast sum_totient m
  rw [← (sum_eq_iff_sum_smul_moebius_eq (R := ℤ)).mp htot n hn,
    Nat.sum_divisorsAntidiagonal fun x y ↦ μ x • (y : ℤ)]
  simp

/-- For $a \ge 1$ and $n \in \mathbb{N}$,
$\prod_{i=0}^\infty (1 - a^{-(i+1)}) \le \prod_{k=1}^n (1 - a^{-k})$. -/
theorem tprod_one_sub_inv_pow_le_prod_Icc {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (∏' i : ℕ, (1 - ((a : ℝ)⁻¹) ^ (i + 1))) ≤ ∏ k ∈ Icc 1 n, (1 - ((a : ℝ)⁻¹) ^ k) := by
  have heq : ∏ i ∈ (Icc 1 n).image (· - 1), (1 - ((a : ℝ)⁻¹) ^ (i + 1)) =
      ∏ k ∈ Icc 1 n, (1 - ((a : ℝ)⁻¹) ^ k) := by
    rw [prod_image]
    · exact prod_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (mem_Icc.mp hk).1]
    · intro x hx y hy hxy
      dsimp at hxy
      have hx1 := (mem_Icc.mp hx).1; have hy1 := (mem_Icc.mp hy).1; omega
  exact heq ▸ tprod_le_prod_of_le_one (one_sub_inv_pow_nonneg ha) (one_sub_inv_pow_le_one a) _

private lemma self_le_zpow_moebius {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (d : ℕ) :
    x ≤ x ^ μ d := by
  rcases moebius_eq_or d with h | h | h <;> rw [h]
  · simpa using hx1
  · simp
  · rw [zpow_neg_one]; exact hx1.trans (one_le_inv₀ hx0 |>.mpr hx1)

private lemma prod_zpow_eq_zpow_sum {ι G₀ : Type*} [CommGroupWithZero G₀] {s : Finset ι} {x : G₀}
    (hx : x ≠ 0) (f : ι → ℤ) : ∏ d ∈ s, x ^ f d = x ^ (∑ d ∈ s, f d) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [prod_cons, sum_cons, zpow_add₀ hx, ih]

/-- Finite partial-product archimedean lower bound: for $n > 0$ and $a > 1$,
$a^{\varphi(n)} \prod_{k=1}^n (1 - a^{-k}) \le \lvert \Phi_n(a) \rvert$. -/
theorem pow_totient_mul_prod_le_cyclotomicEval {n a : ℕ} (hn : 0 < n) (ha : 1 < a) :
    (a : ℝ) ^ n.totient * ∏ k ∈ Icc 1 n, (1 - ((a : ℝ)⁻¹) ^ k) ≤ (cyclotomicEval n a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have ha_gt1 : (1 : ℝ) < a := by exact_mod_cast ha
  have hfactor : ∀ m : ℕ, ((a : ℝ) ^ m - 1) = (a : ℝ) ^ m * (1 - ((a : ℝ)⁻¹) ^ m) := fun m ↦ by
    rw [mul_sub, mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero m ha_pos.ne')]
  have h1_pos : ∀ m : ℕ, 0 < m → 0 < 1 - ((a : ℝ)⁻¹) ^ m := fun m hm ↦ by
    have hlt := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ha_gt1) hm.ne'; linarith
  have h1_le : ∀ m : ℕ, 1 - ((a : ℝ)⁻¹) ^ m ≤ 1 := fun m ↦ by
    have hnn : 0 ≤ ((a : ℝ)⁻¹) ^ m := by positivity
    linarith
  rw [cyclotomicEval_eq_prod_pow_sub_one_pow_moebius_real hn ha]
  simp_rw [hfactor, mul_zpow, prod_mul_distrib]
  have hpow_prod : ∏ d ∈ n.divisors, ((a : ℝ) ^ (n / d)) ^ μ d = (a : ℝ) ^ n.totient := by
    have hcongr : ∀ d ∈ n.divisors,
        ((a : ℝ) ^ (n / d)) ^ μ d = (a : ℝ) ^ (μ d * ((n / d : ℕ) : ℤ)) := fun d _ ↦ by
      rw [← zpow_natCast (a : ℝ) (n / d), ← zpow_mul, mul_comm]
    rw [prod_congr rfl hcongr, prod_zpow_eq_zpow_sum ha_pos.ne', sum_divisors_moebius_mul_div hn,
      zpow_natCast]
  rw [hpow_prod]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : n.divisors ⊆ Icc 1 n := fun d hd ↦
    mem_Icc.mpr ⟨pos_of_mem_divisors hd, divisor_le hd⟩
  calc
    ∏ k ∈ Icc 1 n, (1 - ((a : ℝ)⁻¹) ^ k) ≤ ∏ d ∈ n.divisors, (1 - ((a : ℝ)⁻¹) ^ d) :=
      prod_mono_of_subset_of_le_one₀ hsub
        (fun k hk ↦ (h1_pos k (mem_Icc.mp hk).1).le) (fun _ _ ↦ le_rfl) (fun k _ _ ↦ h1_le k)
    _ = ∏ d ∈ n.divisors, (1 - ((a : ℝ)⁻¹) ^ (n / d)) :=
        (Nat.prod_div_divisors n fun d ↦ 1 - ((a : ℝ)⁻¹) ^ d).symm
    _ ≤ ∏ d ∈ n.divisors, (1 - ((a : ℝ)⁻¹) ^ (n / d)) ^ μ d :=
        prod_le_prod₀
          (fun d hd ↦ (h1_pos _ (Nat.div_pos (divisor_le hd) (pos_of_mem_divisors hd))).le)
          (fun d hd ↦ self_le_zpow_moebius
            (h1_pos _ (Nat.div_pos (divisor_le hd) (pos_of_mem_divisors hd))) (h1_le _) d)

/-- Infinite-product archimedean lower bound: for $n > 0$ and $a > 1$,
$a^{\deg \Phi_n} \prod_{i=0}^\infty (1 - a^{-(i+1)}) \le \lvert \Phi_n(a) \rvert$. -/
theorem pow_natDegree_cyclotomic_mul_tprod_le_cyclotomicEval {n a : ℕ} (hn : 0 < n) (ha : 1 < a) :
    (a : ℝ) ^ (cyclotomic n ℚ).natDegree * (∏' i : ℕ, (1 - ((a : ℝ)⁻¹) ^ (i + 1))) ≤
      (cyclotomicEval n a : ℝ) := by
  rw [natDegree_cyclotomic n ℚ]
  exact (mul_le_mul_of_nonneg_left (tprod_one_sub_inv_pow_le_prod_Icc ha.le n)
    (by positivity)).trans (pow_totient_mul_prod_le_cyclotomicEval hn ha)

/-- Contrast with the constant-exponent infinite product $\prod_{i=0}^\infty (1 - 2^{-1}) = 0$. -/
theorem not_two_pow_totient_div_four_le_pow_natDegree_mul_tprod_const (n a : ℕ) :
    ¬ (2 : ℝ) ^ n.totient / 4 ≤
      (a : ℝ) ^ (cyclotomic n ℚ).natDegree * (∏' _ : ℕ, (1 - (2 : ℝ)⁻¹)) := by
  rw [tprod_one_sub_two_inv_const_eq_zero, mul_zero, not_le]; positivity

/-- Strict exponential lower bound for cyclotomic evaluations: for $n > 0$ and $a > 1$,
$2^{\varphi(n)} / 4 < \lvert \Phi_n(a) \rvert$. -/
theorem two_pow_totient_div_four_lt_cyclotomicEval {n a : ℕ} (hn : 0 < n) (ha : 1 < a) :
    (2 : ℝ) ^ n.totient / 4 < (cyclotomicEval n a : ℝ) := by
  have hpow : (2 : ℝ) ^ n.totient ≤ (a : ℝ) ^ n.totient :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) _
  have hlt1 : (2 : ℝ) ^ n.totient / 4 <
      (a : ℝ) ^ n.totient * (∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1))) :=
    calc
      (2 : ℝ) ^ n.totient / 4 = (2 : ℝ) ^ n.totient * (1 / 4) := by ring
      _ < (2 : ℝ) ^ n.totient * (∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1))) :=
          mul_lt_mul_of_pos_left quarter_lt_tprod_one_sub_two_inv_pow (by positivity)
      _ ≤ (a : ℝ) ^ n.totient * (∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1))) :=
          mul_le_mul_of_nonneg_right hpow
            (quarter_lt_tprod_one_sub_two_inv_pow.le.trans' (by norm_num))
  have hle2 : (a : ℝ) ^ n.totient * (∏' i : ℕ, (1 - ((2 : ℝ)⁻¹) ^ (i + 1))) ≤
      (a : ℝ) ^ (cyclotomic n ℚ).natDegree * (∏' i : ℕ, (1 - ((a : ℝ)⁻¹) ^ (i + 1))) := by
    rw [natDegree_cyclotomic n ℚ]
    exact mul_le_mul_of_nonneg_left (tprod_one_sub_two_inv_pow_le_tprod_one_sub_inv_pow ha)
      (by positivity)
  exact hlt1.trans_le (hle2.trans (pow_natDegree_cyclotomic_mul_tprod_le_cyclotomicEval hn ha))

/-- Non-strict exponential lower bound for cyclotomic evaluations: for $n > 0$ and $a > 1$,
$2^{\varphi(n)} / 4 \le \lvert \Phi_n(a) \rvert$. -/
theorem two_pow_totient_div_four_le_cyclotomicEval {n a : ℕ} (hn : 0 < n) (ha : 1 < a) :
    (2 : ℝ) ^ n.totient / 4 ≤ (cyclotomicEval n a : ℝ) :=
  (two_pow_totient_div_four_lt_cyclotomicEval hn ha).le

/-- Elementary archimedean lower bound: for $n > 1$ and $a > 1$,
$(a - 1)^{\varphi(n)} < \lvert \Phi_n(a) \rvert$. -/
theorem sub_one_pow_totient_lt_cyclotomicEval {n a : ℕ} (hn : 1 < n) (ha : 1 < a) :
    (a - 1) ^ n.totient < cyclotomicEval n a := by
  have h1 : ((a : ℝ) - 1) ^ n.totient < (Polynomial.cyclotomic n ℝ).eval (a : ℝ) :=
    Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hn (by exact_mod_cast ha)
  have hsub : (((a - 1) ^ n.totient : ℕ) : ℝ) = ((a : ℝ) - 1) ^ n.totient := by
    rw [Nat.cast_pow, Nat.cast_sub ha.le, Nat.cast_one]
  rw [← realCast_cyclotomicEval ha.le, ← hsub] at h1
  exact_mod_cast h1

end Nat

end InfiniteProductLowerBound

end
