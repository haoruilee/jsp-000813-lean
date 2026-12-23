module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Hardy Z Function and Rational-Weight Mellin Kernel

This module builds the foundational analytic identities underlying the rational-weight smoothed
approximate functional equation for `ζ(s)` and Hardy's `Z(t)`:

1. **Complex trigonometric/hyperbolic lower bounds and rectangle simple-pole residue theorem**
   (`integral_boundary_rect_inv_sub`, `integral_boundary_rect_eq_of_simple_pole`), derived from
   TauCeti's `windingNumber_rectBoundary_eq_one` and `integral_rectBoundary`.
2. **Hardy's Z function** `hardyZ t = Re(e^{i θ(t)} ζ(1/2 + i t))`: continuity, realness of
   `e^{i θ(t)} ζ(1/2 + i t)`, and `hardyZ t = 0 ↔ ζ(1/2 + i t) = 0`.
3. **Sech Fourier transform** `∫_{-∞}^∞ e^{i x v} / cosh(π v) dv = 1 / cosh(x / 2)` and the
   shifted Mellin transforms for the rational-weight kernel `K_A(w) = (π/A) / sin(π w / A)`
   giving `f_A(y) = 1 / (1 + e^{-A y})` together with its first and second derivatives.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Hyperbolic, integrability, and rectangle simple-pole helpers -/

/-- Exact norm-squared formula `‖sin(a + b i)‖^2 = sin(a)^2 + sinh(b)^2`. -/
theorem sq_norm_sin_add_mul_I (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  have hsin : Complex.sin ((a : ℂ) + (b : ℂ) * I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]
    ring
  rw [hsin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 : Real.cosh b ^ 2 = 1 + Real.sinh b ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq b]
  have h2 : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  nlinarith

/-- Lower bound `|sin a| ≤ ‖sin(a + b i)‖`. -/
theorem abs_sin_le_norm_sin_add_mul_I (a b : ℝ) :
    |Real.sin a| ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsq : |Real.sin a| ^ 2 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, sq_norm_sin_add_mul_I]
    nlinarith [sq_nonneg (Real.sinh b)]
  nlinarith [abs_nonneg (Real.sin a), norm_nonneg (Complex.sin ((a : ℂ) + (b : ℂ) * I))]

/-- Lower bound `|sinh b| ≤ ‖sin(a + b i)‖`. -/
theorem abs_sinh_le_norm_sin_add_mul_I (a b : ℝ) :
    |Real.sinh b| ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsq : |Real.sinh b| ^ 2 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, sq_norm_sin_add_mul_I]
    nlinarith [sq_nonneg (Real.sin a)]
  nlinarith [abs_nonneg (Real.sinh b), norm_nonneg (Complex.sin ((a : ℂ) + (b : ℂ) * I))]

/-- Exact norm-squared formula `‖cosh(a + b i)‖^2 = sinh(a)^2 + cos(b)^2`. -/
theorem sq_norm_cosh_add_mul_I (a b : ℝ) :
    ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  have hcosh : Complex.cosh ((a : ℂ) + (b : ℂ) * I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp only [Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_sin, Complex.ofReal_cos,
      Complex.ofReal_mul]
    ring
  rw [hcosh, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 : Real.cosh a ^ 2 = 1 + Real.sinh a ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq a]
  have h2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq b]
  nlinarith

/-- Lower bound `|sinh a| ≤ ‖cosh(a + b i)‖`. -/
theorem abs_sinh_le_norm_cosh_add_mul_I (a b : ℝ) :
    |Real.sinh a| ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsq : |Real.sinh a| ^ 2 ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, sq_norm_cosh_add_mul_I]
    nlinarith [sq_nonneg (Real.cos b)]
  nlinarith [abs_nonneg (Real.sinh a), norm_nonneg (Complex.cosh ((a : ℂ) + (b : ℂ) * I))]

/-- Identity `|sinh x| = sinh |x|` for real `x`. -/
theorem abs_sinh_eq_sinh_abs (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · exact (Real.sinh_pos_iff.mpr hlt).le
  · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos]
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · exact (Real.sinh_neg_iff.mpr hlt).le

/-- `Real.sinh` tends to `+∞` at `+∞`. -/
theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have hlin : Tendsto (fun x : ℝ ↦ Real.exp x / 2 - 1) atTop atTop :=
    (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.sinh_eq]
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- Elementary global bound `(sinh u)⁻¹ ≤ (u⁻¹ + 2) * exp (-u)` for all `0 < u`. -/
theorem inv_sinh_le_of_pos {u : ℝ} (hu : 0 < u) :
    (Real.sinh u)⁻¹ ≤ (u⁻¹ + 2) * Real.exp (-u) := by
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  rw [inv_le_iff_one_le_mul₀' hsh]
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hexp_neg : (1 + 2 * u) * Real.exp (-(2 * u)) ≤ 1 := by
    have hpos : 0 < Real.exp (2 * u) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
    exact hexp
  have hprod : Real.sinh u * ((u⁻¹ + 2) * Real.exp (-u)) =
      (1 - Real.exp (-(2 * u))) * (1 + 2 * u) / (2 * u) := by
    rw [Real.sinh_eq]
    have he1 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-(2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2' : Real.exp (-u) * Real.exp (-u) = Real.exp (-(u * 2)) := by
      simpa [mul_comm] using he2
    field_simp [hu.ne']
    nlinarith [he1, he2']
  rw [hprod, one_le_div (by positivity)]
  nlinarith [hexp_neg]

/-- For `1 ≤ u`, `(sinh u)⁻¹ ≤ 3 * exp (-u)`. -/
theorem inv_sinh_le_three_exp_neg {u : ℝ} (hu : 1 ≤ u) :
    (Real.sinh u)⁻¹ ≤ 3 * Real.exp (-u) := by
  have hu0 : 0 < u := by linarith
  have h1 := inv_sinh_le_of_pos hu0
  have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have h3 : u⁻¹ + 2 ≤ 3 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)

/-- `v ↦ exp (-c * |v|)` is integrable on `ℝ` for every `0 < c`. -/
theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ ↦ Real.exp (-c * |v|)) volume := by
  have h1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-c * |v|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun v hv ↦ by rw [abs_of_pos hv]) measurableSet_Ioi
  have h2 : IntegrableOn (fun v : ℝ ↦ Real.exp (-c * |v|)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun v hv ↦ by simp only [abs_of_nonpos hv, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-- `v ↦ (|v| + b) ^ k * exp (-c * |v|)` is integrable on `ℝ` for `0 < c`, `0 ≤ b`, `k : ℕ`. -/
theorem integrable_add_abs_pow_mul_exp_neg {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (k : ℕ) :
    Integrable (fun v : ℝ ↦ (|v| + b) ^ k * Real.exp (-c * |v|)) volume := by
  have hrate : 0 < c / 2 := half_pos hc
  set K : ℝ := (k.factorial : ℝ) * (2 / c) ^ k * Real.exp ((c / 2) * b)
  refine Integrable.mono' (g := fun v : ℝ ↦ K * Real.exp (-(c / 2) * |v|))
    ((integrable_exp_neg_mul_abs hrate).const_mul K)
    ((((continuous_abs.add continuous_const).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow := Real.pow_div_factorial_le_exp ((c / 2) * (|v| + b)) (by positivity) k
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (|v| + b) ^ k ≤
      (k.factorial : ℝ) * (2 / c) ^ k * Real.exp ((c / 2) * (|v| + b)) := by
    have hm := mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ (k.factorial : ℝ) * (2 / c) ^ k)
    have hcancel : (k.factorial : ℝ) * (2 / c) ^ k *
        (((c / 2) * (|v| + b)) ^ k / (k.factorial : ℝ)) = (|v| + b) ^ k := by
      rw [mul_pow]
      have hmul : (2 / c) ^ k * (c / 2) ^ k = 1 := by
        rw [← mul_pow]; field_simp [hc.ne']; simp
      field_simp [hfac]
      linear_combination (|v| + b) ^ k * hmul
    linarith
  have heq : Real.exp ((c / 2) * (|v| + b)) * Real.exp (-c * |v|) =
      Real.exp ((c / 2) * b) * Real.exp (-(c / 2) * |v|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (|v| + b) ^ k * Real.exp (-c * |v|)
      ≤ ((k.factorial : ℝ) * (2 / c) ^ k * Real.exp ((c / 2) * (|v| + b))) *
          Real.exp (-c * |v|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = K * Real.exp (-(c / 2) * |v|) := by
        simp only [K]; linear_combination ((k.factorial : ℝ) * (2 / c) ^ k) * heq

/-- The rectangle boundary integral of `(w - p)⁻¹` around any point `p` strictly inside the
rectangle equals `2 * π * I`. -/
theorem integral_boundary_rect_inv_sub {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * I - p)⁻¹) -
      (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * I - p)⁻¹) +
      I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * I - p)⁻¹) -
      I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * I - p)⁻¹) =
      2 * (π : ℂ) * I := by
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle hre_le him_le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have hcont : ContinuousOn (Complex.rectBoundary z w) (Set.uIcc 0 4) := hpc1.continuousOn
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ p := fun t _ h ↦
    hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
    hpc1.intervalIntegrable_deriv
  have hwind := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hf_int] at hwind
  have h2pi_ne : (2 * (π : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t =
      2 * (π : ℂ) * I := by
    have hmul := congrArg (fun c : ℂ ↦ (2 * (π : ℂ) * I) * c) hwind
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, mul_one] at hmul
    exact hmul
  have hcont_f : ContinuousOn (fun u : ℂ ↦ (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by rwa [sub_eq_zero.mp (show u - p = 0 from h0)] at hu)
  have hrect := Complex.integral_rectBoundary hcont_f
  have hcomm : (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • (Complex.rectBoundary z w t - p)⁻¹) =
      ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t := by
    congr 1; ext t; simp [smul_eq_mul, mul_comm]
  rw [hcomm, hint_eq] at hrect
  simpa [smul_eq_mul] using hrect.symm

/-- Rectangle residue theorem for a single simple pole `p` strictly inside the rectangle: if
`f` is holomorphic on the rectangle except at `p`, and `f(u) - r / (u - p)` has a finite limit as
`u → p`, then the boundary integral of `f` equals `2 * π * I * r`. -/
theorem integral_boundary_rect_eq_of_simple_pole {f : ℂ → ℂ} {z w p r L : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u)
    (htend : Tendsto (fun u ↦ f u - r * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * I)) +
      I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * I)) =
      2 * (π : ℂ) * I * r := by
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle hre_le him_le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  set g : ℂ → ℂ := fun u ↦ if u = p then L else f u - r * (u - p)⁻¹
  have hg_cont : ContinuousOn g (Complex.Rectangle z w) := by
    intro u hu
    by_cases hup : u = p
    · subst hup
      have hcont_at : ContinuousAt g u := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show g u = L by simp [g]]
        exact htend.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
          have hne : v ≠ u := Set.mem_compl_singleton_iff.mp hv
          simp [g, hne])
      exact hcont_at.continuousWithinAt
    · have hne_ev : ∀ᶠ v in 𝓝 u, v ≠ p := isOpen_ne.mem_nhds hup
      have hdiff_u : DifferentiableAt ℂ (fun v ↦ f v - r * (v - p)⁻¹) u :=
        (hdiff u hu hup).sub
          (differentiableAt_const r |>.mul
            ((differentiableAt_id.sub (differentiableAt_const p)).inv (sub_ne_zero.mpr hup)))
      have hg_at : ContinuousAt g u :=
        hdiff_u.continuousAt.congr (hne_ev.mono fun v hv ↦ by simp [g, hv])
      exact hg_at.continuousWithinAt
  have hg_diff : ∀ u ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im \ {p}, DifferentiableAt ℂ g u := by
    intro u ⟨hu_in, hup⟩
    have hu_rect : u ∈ Complex.Rectangle z w := by
      rw [← Complex.interior_rectangle hre_le him_le] at hu_in
      exact interior_subset hu_in
    have hup' : u ≠ p := hup
    have hne_ev : ∀ᶠ v in 𝓝 u, v ≠ p := isOpen_ne.mem_nhds hup'
    have hdiff_u : DifferentiableAt ℂ (fun v ↦ f v - r * (v - p)⁻¹) u :=
      (hdiff u hu_rect hup').sub
        (differentiableAt_const r |>.mul
          ((differentiableAt_id.sub (differentiableAt_const p)).inv (sub_ne_zero.mpr hup')))
    exact hdiff_u.congr_of_eventuallyEq (hne_ev.mono fun v hv ↦ by simp [g, hv])
  have hrect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g z w ({p} : Set ℂ) (Set.countable_singleton p)
    (by simpa [Complex.Rectangle, Set.uIcc_of_le hre_le, Set.uIcc_of_le him_le] using hg_cont)
    (by
      intro u hu
      apply hg_diff
      simpa [Set.uIoo, min_eq_left hre_le, max_eq_right hre_le,
        min_eq_left him_le, max_eq_right him_le] using hu)
  have hmem_fr_bot : ∀ x ∈ uIcc z.re w.re, (x : ℂ) + (z.im : ℂ) * I ≠ p := fun x hx h ↦ by
    rw [uIcc_of_le hre_le] at hx
    have : p.im = z.im := by simpa using congrArg Complex.im h.symm
    linarith [hp.2.1]
  have hmem_fr_top : ∀ x ∈ uIcc z.re w.re, (x : ℂ) + (w.im : ℂ) * I ≠ p := fun x hx h ↦ by
    rw [uIcc_of_le hre_le] at hx
    have : p.im = w.im := by simpa using congrArg Complex.im h.symm
    linarith [hp.2.2]
  have hmem_fr_right : ∀ y ∈ uIcc z.im w.im, (w.re : ℂ) + (y : ℂ) * I ≠ p := fun y hy h ↦ by
    rw [uIcc_of_le him_le] at hy
    have : p.re = w.re := by simpa using congrArg Complex.re h.symm
    linarith [hp.1.2]
  have hmem_fr_left : ∀ y ∈ uIcc z.im w.im, (z.re : ℂ) + (y : ℂ) * I ≠ p := fun y hy h ↦ by
    rw [uIcc_of_le him_le] at hy
    have : p.re = z.re := by simpa using congrArg Complex.re h.symm
    linarith [hp.1.1]
  have hcont_f_edge : ContinuousOn f (frontier (Complex.Rectangle z w)) := fun u hu ↦
    (hdiff u (frontier_subset_closure.trans (Complex.isClosed_rectangle z w).closure_eq.subset hu)
      (fun h ↦ hfr (h ▸ hu))).continuousAt.continuousWithinAt
  have hcont_inv_edge :
      ContinuousOn (fun u : ℂ ↦ r * (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by rwa [sub_eq_zero.mp (show u - p = 0 from h0)] at hu))
  have hsplit_h : ∀ (y₀ : ℝ) (hy : y₀ = z.im ∨ y₀ = w.im),
      (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (y₀ : ℂ) * I)) =
        (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (y₀ : ℂ) * I)) -
        r * (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹) := by
    intro y₀ hy
    have hmap : MapsTo (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I) (uIcc z.re w.re)
        (frontier (Complex.Rectangle z w)) := by
      intro x hx
      rw [uIcc_of_le hre_le] at hx
      rw [Complex.frontier_rectangle]
      rcases hy with rfl | rfl
      · left; exact ⟨by simpa [uIcc_of_le hre_le] using hx, Or.inl (by simp)⟩
      · left; exact ⟨by simpa [uIcc_of_le hre_le] using hx, Or.inr (by simp)⟩
    have hf_int : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I)) volume z.re w.re :=
      (hcont_f_edge.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn hmap).intervalIntegrable
    have hp_int : IntervalIntegrable (fun x : ℝ ↦ r * ((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹)
        volume z.re w.re :=
      (hcont_inv_edge.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn hmap).intervalIntegrable
    have hcongr : EqOn (fun x : ℝ ↦ g ((x : ℂ) + (y₀ : ℂ) * I))
        (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I) - r * ((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹)
        (uIcc z.re w.re) := by
      intro x hx
      have hne : (x : ℂ) + (y₀ : ℂ) * I ≠ p := by
        rcases hy with rfl | rfl
        · exact hmem_fr_bot x hx
        · exact hmem_fr_top x hx
      simp [g, hne]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hf_int hp_int,
      intervalIntegral.integral_const_mul]
  have hsplit_v : ∀ (x₀ : ℝ) (hx : x₀ = z.re ∨ x₀ = w.re),
      (∫ y : ℝ in z.im..w.im, g ((x₀ : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in z.im..w.im, f ((x₀ : ℂ) + (y : ℂ) * I)) -
        r * (∫ y : ℝ in z.im..w.im, ((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹) := by
    intro x₀ hx
    have hmap : MapsTo (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I) (uIcc z.im w.im)
        (frontier (Complex.Rectangle z w)) := by
      intro y hy
      rw [uIcc_of_le him_le] at hy
      rw [Complex.frontier_rectangle]
      rcases hx with rfl | rfl
      · right; exact ⟨Or.inl (by simp), by simpa [uIcc_of_le him_le] using hy⟩
      · right; exact ⟨Or.inr (by simp), by simpa [uIcc_of_le him_le] using hy⟩
    have hf_int : IntervalIntegrable (fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * I)) volume z.im w.im :=
      (hcont_f_edge.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn hmap).intervalIntegrable
    have hp_int : IntervalIntegrable (fun y : ℝ ↦ r * ((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹)
        volume z.im w.im :=
      (hcont_inv_edge.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn hmap).intervalIntegrable
    have hcongr : EqOn (fun y : ℝ ↦ g ((x₀ : ℂ) + (y : ℂ) * I))
        (fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * I) - r * ((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹)
        (uIcc z.im w.im) := by
      intro y hy
      have hne : (x₀ : ℂ) + (y : ℂ) * I ≠ p := by
        rcases hx with rfl | rfl
        · exact hmem_fr_left y hy
        · exact hmem_fr_right y hy
      simp [g, hne]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hf_int hp_int,
      intervalIntegral.integral_const_mul]
  rw [hsplit_h z.im (Or.inl rfl), hsplit_h w.im (Or.inr rfl),
    hsplit_v w.re (Or.inr rfl), hsplit_v z.re (Or.inl rfl)] at hrect_zero
  have hinv := integral_boundary_rect_inv_sub hp
  simp only [smul_eq_mul] at hrect_zero
  linear_combination hrect_zero + r * hinv

/-! ### 2. Schwarz reflection for `completedRiemannZeta` and Hardy's Z function -/

/-- Schwarz reflection for `completedRiemannZeta` away from its poles `0` and `1`. -/
theorem completedRiemannZeta_conj {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hcs0 : conj s ≠ 0 := by simpa using hs0
  have hcs1 : conj s ≠ 1 := by intro h; apply hs1; simpa using congrArg conj h
  have h1 := TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1
  have h2 := TauCeti.LFunctions.zetaEntireCompletion_eq_mul hcs0 hcs1
  have h3 := zetaEntireCompletion_conj s
  rw [h2, h1, map_mul, map_mul, map_sub, map_one] at h3
  have hne : conj s * (conj s - 1) ≠ 0 := mul_ne_zero hcs0 (sub_ne_zero.mpr hcs1)
  exact mul_left_cancel₀ hne h3

/-- Hardy's Z function `Z(t) = Re(exp (i * θ(t)) * ζ(1/2 + i t))`. -/
noncomputable def hardyZ (t : ℝ) : ℝ :=
  (Complex.exp (I * (riemannSiegelTheta t : ℂ)) *
    riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re

/-- Defining formula for `hardyZ`. -/
theorem hardyZ_eq (t : ℝ) :
    hardyZ t =
      (Complex.exp (I * (riemannSiegelTheta t : ℂ)) *
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re := by
  rw [hardyZ]

/-- `hardyZ` is continuous on `ℝ`. -/
theorem continuous_hardyZ : Continuous hardyZ := by
  have h1 : Continuous (fun t : ℝ ↦ Complex.exp (I * (riemannSiegelTheta t : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_riemannSiegelTheta))
  have h2 : Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hmap : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne1 : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) hmap.continuousAt
  exact Complex.continuous_re.comp (h1.mul h2)

/-- Exact relation between `Gammaℝ (1/2 + i t)` and `riemannSiegelTheta t`:
`Gammaℝ (1/2 + i t) = (π ^ (-1/4) * ‖Γ(1/4 + i t / 2)‖) * exp (i * θ(t))`. -/
theorem Gammaℝ_half_add_im_eq (t : ℝ) :
    Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((π ^ (-(1 / 4 : ℝ)) *
          ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ : ℝ) : ℂ) *
        Complex.exp (I * (riemannSiegelTheta t : ℂ)) := by
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_slit : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z]))
  have hhalf : ((1 / 2 : ℂ) + (t : ℂ) * I) / 2 = z := by
    simp only [z, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hneg : -((1 / 2 : ℂ) + (t : ℂ) * I) / 2 =
      (-(1 / 4 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hpi : (π : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) / 2) =
      ((π ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(((t / 2) * Real.log π : ℝ) : ℂ) * I) := by
    rw [hneg, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le,
      Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hgam : Complex.Gamma z =
      (‖Complex.Gamma z‖ : ℂ) * Complex.exp (((TauCeti.logGamma z).im : ℂ) * I) := by
    have hexp := TauCeti.exp_logGamma hz_slit
    rw [← hexp, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im (TauCeti.logGamma z)).symm
  have hth : I * (riemannSiegelTheta t : ℂ) =
      -(((t / 2) * Real.log π : ℝ) : ℂ) * I + ((TauCeti.logGamma z).im : ℂ) * I := by
    rw [riemannSiegelTheta_eq]
    simp only [z]
    push_cast
    ring
  calc Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I)
      = (π : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) / 2) * Complex.Gamma z := by
        rw [Gammaℝ_def, hhalf]
    _ = (((π ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-(((t / 2) * Real.log π : ℝ) : ℂ) * I)) *
          ((‖Complex.Gamma z‖ : ℂ) * Complex.exp (((TauCeti.logGamma z).im : ℂ) * I)) := by
        conv_lhs => rw [hpi, hgam]
    _ = ((π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma z‖ : ℝ) : ℂ) *
          Complex.exp (I * (riemannSiegelTheta t : ℂ)) := by
        simp only [hth, Complex.exp_add, Complex.ofReal_mul]; ring

/-- `exp (i * θ(t)) * ζ(1/2 + i t)` is purely real and equals `(hardyZ t : ℂ)`. -/
theorem exp_riemannSiegelTheta_mul_zeta_eq_hardyZ (t : ℝ) :
    Complex.exp (I * (riemannSiegelTheta t : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) =
      (hardyZ t : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this
  have hconj_eq : conj s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
  have hΛ_real : (completedRiemannZeta s).im = 0 := by
    have h1 : conj (completedRiemannZeta s) = completedRiemannZeta s := by
      rw [← completedRiemannZeta_conj hs0 hs1, hconj_eq, completedRiemannZeta_one_sub]
    have h2 := congrArg Complex.im h1
    simp only [Complex.conj_im] at h2
    linarith
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  set c : ℝ := π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma z‖
  have hc_pos : 0 < c := by
    have hne : Complex.Gamma z ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [z])
    exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr hne)
  have hΓ := Gammaℝ_half_add_im_eq t
  have hζ := riemannZeta_def_of_ne_zero hs0
  have hΛ : completedRiemannZeta s =
      (c : ℂ) * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * riemannZeta s) := by
    have hΓne : Gammaℝ s ≠ 0 := by
      rw [hΓ]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') (Complex.exp_ne_zero _)
    rw [hζ, ← mul_assoc, ← hΓ, mul_div_cancel₀ _ hΓne]
  have him : (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * riemannZeta s).im = 0 := by
    have h1 := congrArg Complex.im hΛ
    rw [hΛ_real, Complex.im_ofReal_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc_pos.ne'
  exact Complex.ext (by simp [hardyZ, s]) (by simp [him])

/-- Exact identity relating `completedRiemannZeta (1/2 + i t)` and `hardyZ t`. -/
theorem completedRiemannZeta_half_add_im_eq_hardyZ (t : ℝ) :
    completedRiemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((π ^ (-(1 / 4 : ℝ)) *
          ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ : ℝ) : ℂ) *
        (hardyZ t : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hΓ := Gammaℝ_half_add_im_eq t
  have hΓne : Gammaℝ s ≠ 0 := by
    rw [hΓ]
    have hne : Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp)
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr
        (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr hne)).ne')
      (Complex.exp_ne_zero _)
  calc completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
        rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hΓne]
    _ = ((π ^ (-(1 / 4 : ℝ)) *
          ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ : ℝ) : ℂ) *
          (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * riemannZeta s) := by
        rw [hΓ, mul_assoc]
    _ = _ := by rw [exp_riemannSiegelTheta_mul_zeta_eq_hardyZ t]

/-- `hardyZ t = 0` if and only if `ζ(1/2 + i t) = 0`. -/
theorem hardyZ_eq_zero_iff (t : ℝ) :
    hardyZ t = 0 ↔ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
  constructor
  · intro h
    have heq := exp_riemannSiegelTheta_mul_zeta_eq_hardyZ t
    rw [h, Complex.ofReal_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left (Complex.exp_ne_zero _)
  · intro h
    rw [hardyZ, h, mul_zero, Complex.zero_re]

/-! ### 3. Sech Fourier transform and rational-weight Mellin transforms -/

/-- Exact Fourier transform of `1 / cosh(π v)`:
`∫_{-∞}^∞ e^{i x v} / cosh(π v) dv = 1 / cosh(x / 2)`. -/
theorem integral_sech_fourier (x : ℝ) :
    ∫ v : ℝ, Complex.exp (I * (x : ℂ) * (v : ℂ)) / Complex.cosh ((π : ℂ) * (v : ℂ)) =
      ((1 / Real.cosh (x / 2) : ℝ) : ℂ) := by
  set f : ℂ → ℂ := fun u ↦ Complex.exp (I * (x : ℂ) * u) / Complex.cosh ((π : ℂ) * u)
  set p : ℂ := (1 / 2 : ℂ) * I
  set r : ℂ := Complex.exp ((-(x / 2) : ℝ) : ℂ) / ((π : ℂ) * I)
  have hcosh_ne : ∀ u : ℂ, 0 ≤ u.im → u.im ≤ 1 → u ≠ p → Complex.cosh ((π : ℂ) * u) ≠ 0 := by
    intro u hu0 hu1 hup h0
    have hsplit : (π : ℂ) * u = ((π * u.re : ℝ) : ℂ) + ((π * u.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hnorm : ‖Complex.cosh ((π : ℂ) * u)‖ ^ 2 = 0 := by simp [h0]
    rw [hsplit, sq_norm_cosh_add_mul_I] at hnorm
    have hsh : Real.sinh (π * u.re) = 0 := by
      nlinarith [sq_nonneg (Real.sinh (π * u.re)), sq_nonneg (Real.cos (π * u.im))]
    have hcos : Real.cos (π * u.im) = 0 := by
      nlinarith [sq_nonneg (Real.sinh (π * u.re)), sq_nonneg (Real.cos (π * u.im))]
    have hre0 : u.re = 0 :=
      (mul_eq_zero.mp (Real.sinh_eq_zero.mp hsh)).resolve_left Real.pi_pos.ne'
    have him_half : u.im = 1 / 2 := by
      rw [Real.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      have hk_eq : u.im = (2 * (k : ℝ) + 1) / 2 := by
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi] at hk ⊢
        linarith
      have hk0 : k = 0 := by
        have h1 : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / 2 := hk_eq ▸ hu0
        have h2 : (2 * (k : ℝ) + 1) / 2 ≤ 1 := hk_eq ▸ hu1
        have hlt1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
        have hlt2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
        omega
      rw [hk_eq, hk0]; norm_num
    apply hup
    apply Complex.ext <;> simp [p, hre0, him_half]
  -- Simple-pole limit at `p = I / 2` via `deriv (cosh (π ·)) p = π * I`.
  have hderiv_cosh : HasDerivAt (fun u : ℂ ↦ Complex.cosh ((π : ℂ) * u)) ((π : ℂ) * I) p := by
    have h1 : HasDerivAt (fun u : ℂ ↦ Complex.cosh ((π : ℂ) * u))
        (Complex.sinh ((π : ℂ) * p) * ((π : ℂ) * 1)) p :=
      (Complex.hasDerivAt_cosh ((π : ℂ) * p)).comp p ((hasDerivAt_id p).const_mul (π : ℂ))
    have hval : Complex.sinh ((π : ℂ) * p) = I := by
      have hp' : (π : ℂ) * p = ((π / 2 : ℝ) : ℂ) * I := by simp [p]; ring
      rw [hp', Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]
      simp
    rw [hval, mul_one, mul_comm] at h1
    exact h1
  have htend : ∃ L : ℂ, Tendsto (fun u ↦ f u - r * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L) := by
    set num : ℂ → ℂ := fun u ↦ Complex.exp (I * (x : ℂ) * u)
    set den : ℂ → ℂ := fun u ↦ Complex.cosh ((π : ℂ) * u)
    have hden0 : den p = 0 := by
      have hp' : (π : ℂ) * p = ((π / 2 : ℝ) : ℂ) * I := by simp [p]; ring
      rw [show den p = Complex.cosh ((π : ℂ) * p) from rfl, hp', Complex.cosh_mul_I,
        ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hnum_p : num p = Complex.exp ((-(x / 2) : ℝ) : ℂ) := by
      simp only [num, p]
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hnum_diff : DifferentiableAt ℂ num p :=
      (differentiableAt_const (I * (x : ℂ)) |>.mul differentiableAt_id).cexp
    have hden_entire : DifferentiableOn ℂ den Set.univ := fun u _ ↦
      ((Complex.differentiable_cosh ((π : ℂ) * u)).comp u
        ((differentiableAt_const (π : ℂ)).mul differentiableAt_id)).differentiableWithinAt
    have hq_diff : DifferentiableAt ℂ (dslope den p) p :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hden_entire).differentiableAt
        Filter.univ_mem
    have hdslope_val : dslope den p p = (π : ℂ) * I := by
      rw [dslope_same, hderiv_cosh.deriv]
    have hdslope_ne : dslope den p p ≠ 0 := by
      rw [hdslope_val]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero
    have hnum_slope : Tendsto (fun u ↦ (u - p)⁻¹ * (num u - num p)) (𝓝[≠] p)
        (𝓝 (deriv num p)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hnum_diff.hasDerivAt).congr fun u ↦ ?_
      rw [slope_def_field, div_eq_inv_mul]
    have hden_slope : Tendsto (fun u ↦ (u - p)⁻¹ * (dslope den p u - (π : ℂ) * I)) (𝓝[≠] p)
        (𝓝 (deriv (dslope den p) p)) := by
      rw [← hdslope_val]
      refine (hasDerivAt_iff_tendsto_slope.mp hq_diff.hasDerivAt).congr fun u ↦ ?_
      rw [slope_def_field, div_eq_inv_mul]
    have hden_lim : Tendsto (dslope den p) (𝓝[≠] p) (𝓝 ((π : ℂ) * I)) :=
      hdslope_val ▸ hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨(deriv num p - r * deriv (dslope den p) p) / ((π : ℂ) * I), ?_⟩
    have hcomb : Tendsto (fun u ↦
        ((u - p)⁻¹ * (num u - num p) -
          r * ((u - p)⁻¹ * (dslope den p u - (π : ℂ) * I))) /
          dslope den p u)
        (𝓝[≠] p) (𝓝 ((deriv num p - r * deriv (dslope den p) p) / ((π : ℂ) * I))) :=
      (hnum_slope.sub (hden_slope.const_mul r)).div hden_lim
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero)
    refine hcomb.congr' ?_
    have hev_ne : ∀ᶠ u in 𝓝[≠] p, dslope den p u ≠ 0 :=
      (hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hdslope_ne
    filter_upwards [self_mem_nhdsWithin, hev_ne] with u hup hqne
    have hup' : u - p ≠ 0 := sub_ne_zero.mpr hup
    have hdu : den u = (u - p) * dslope den p u := by
      have := sub_smul_dslope den p u
      rw [hden0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hpi_ne : (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero
    simp only [f, r]
    change _ = num u / den u - Complex.exp ((-(x / 2) : ℝ) : ℂ) / ((π : ℂ) * I) * (u - p)⁻¹
    rw [hdu, ← hnum_p]
    field_simp [hup', hqne, hpi_ne]
    ring
  obtain ⟨L, hL⟩ := htend
  have hrect : ∀ R : ℝ, 1 ≤ R →
      ((1 : ℂ) + Complex.exp (-(x : ℂ))) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * r := by
    intro R hR
    set z : ℂ := (-R : ℂ) + (0 : ℂ) * I
    set w : ℂ := (R : ℂ) + (1 : ℂ) * I
    have hp_in : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w, p] <;> linarith
    have hdiff_rect : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u := by
      intro u hu hup
      have him : u.im ∈ Set.Icc (0 : ℝ) 1 := by
        have := hu.2; simpa [z, w, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using this
      exact ((differentiableAt_const (I * (x : ℂ)) |>.mul differentiableAt_id).cexp).div
        ((Complex.differentiable_cosh _).comp u
          (differentiableAt_const (π : ℂ) |>.mul differentiableAt_id))
        (hcosh_ne u him.1 him.2 hup)
    have hres := integral_boundary_rect_eq_of_simple_pole hp_in hdiff_rect hL
    have hzre : z.re = -R := by simp [z]
    have hzim : z.im = 0 := by simp [z]
    have hwre : w.re = R := by simp [w]
    have hwim : w.im = 1 := by simp [w]
    rw [hzre, hzim, hwre, hwim] at hres
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at hres
    have hbot : (∫ v : ℝ in (-R)..R, f ((v : ℂ) + (0 : ℂ) * I)) =
        ∫ v : ℝ in (-R)..R, f (v : ℂ) := by
      congr 1; ext v; simp
    have htop : (∫ v : ℝ in (-R)..R, f ((v : ℂ) + (1 : ℂ) * I)) =
        -Complex.exp (-(x : ℂ)) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext v
      simp only [f]
      have h1 : Complex.exp (I * (x : ℂ) * ((v : ℂ) + (1 : ℂ) * I)) =
          Complex.exp (-(x : ℂ)) * Complex.exp (I * (x : ℂ) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring_nf; simp [Complex.I_sq]; ring
      have h2 : Complex.cosh ((π : ℂ) * ((v : ℂ) + (1 : ℂ) * I)) =
          -Complex.cosh ((π : ℂ) * (v : ℂ)) := by
        have heq : (π : ℂ) * ((v : ℂ) + (1 : ℂ) * I) = (π : ℂ) * (v : ℂ) + (π : ℂ) * I := by ring
        rw [heq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
        simp
      rw [h1, h2]; ring
    rw [hbot, htop] at hres
    simpa [sub_neg_eq_add, add_mul, one_mul] using hres
  have hf_int : Integrable (fun v : ℝ ↦ f (v : ℂ)) volume := by
    have hcont : Continuous (fun v : ℝ ↦ f (v : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
        (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))
        (fun v ↦ by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
          exact (Real.cosh_pos _).ne')
    refine Integrable.mono' (g := fun v : ℝ ↦ 2 * Real.exp (-π * |v|))
      ((integrable_exp_neg_mul_abs Real.pi_pos).const_mul 2)
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    simp only [f, norm_div]
    have hnum : ‖Complex.exp (I * (x : ℂ) * (v : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hden : Real.exp (π * |v|) / 2 ≤ ‖Complex.cosh ((π : ℂ) * (v : ℂ))‖ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le, ← Real.cosh_abs, abs_mul,
        abs_of_pos Real.pi_pos, Real.cosh_eq]
      linarith [Real.exp_pos (-(π * |v|))]
    rw [hnum, div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
    have he : Real.exp (-π * |v|) * Real.exp (π * |v|) = 1 := by
      rw [← Real.exp_add, show -π * |v| + π * |v| = 0 by ring, Real.exp_zero]
    calc (1 : ℝ) = 2 * Real.exp (-π * |v|) * (Real.exp (π * |v|) / 2) := by nlinarith [he]
      _ ≤ 2 * Real.exp (-π * |v|) * ‖Complex.cosh ((π : ℂ) * (v : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hvert_tend : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f (((σ * R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    intro σ hσ
    refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ ↦ Real.exp |x| / Real.sinh (π * R))
        atTop (𝓝 0) by
      exact tendsto_const_nhds.div_atTop
        (tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hbd : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
        ‖f (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp |x| / Real.sinh (π * R) := by
      intro y hy
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
      simp only [f, norm_div]
      have hnum : ‖Complex.exp (I * (x : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
          Real.exp |x| := by
        rw [Complex.norm_exp]
        have hre : (I * (x : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)).re = -x * y := by
          simp
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -x * y ≤ |x| * y :=
          mul_le_mul_of_nonneg_right (neg_le_abs x) hy.1.le
        nlinarith [abs_nonneg x, hy.2]
      have hden : Real.sinh (π * R) ≤
          ‖Complex.cosh ((π : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
        have hsplit : (π : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I) =
            ((π * (σ * R) : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsplit]
        have h1 := abs_sinh_le_norm_cosh_add_mul_I (π * (σ * R)) (π * y)
        have h2 : |Real.sinh (π * (σ * R))| = Real.sinh (π * R) := by
          rw [abs_sinh_eq_sinh_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, hσ, one_mul,
            abs_of_pos (by linarith : (0 : ℝ) < R)]
        rwa [h2] at h1
      exact div_le_div₀ (Real.exp_pos _).le hnum (Real.sinh_pos_iff.mpr (by positivity)) hden
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1)] using hnorm
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (-(x : ℂ))) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (((1 : ℂ) + Complex.exp (-(x : ℂ))) * (∫ v : ℝ, f (v : ℂ)))) := by
    have hmain : Tendsto (fun R : ℝ ↦ ∫ v : ℝ in (-R)..R, f (v : ℂ)) atTop
        (𝓝 (∫ v : ℝ, f (v : ℂ))) :=
      intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    have hr1 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      simpa using hvert_tend 1 (by norm_num)
    have hr2 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      simpa using hvert_tend (-1) (by norm_num)
    simpa using ((hmain.const_mul _).add (hr1.const_mul I)).sub (hr2.const_mul I)
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (-(x : ℂ))) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (2 * (π : ℂ) * I * r)) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR ↦ (hrect R hR).symm)
  have heq := tendsto_nhds_unique hlim_rhs hlim_const
  have h2pi_r : 2 * (π : ℂ) * I * r = 2 * Complex.exp ((-(x / 2) : ℝ) : ℂ) := by
    simp only [r]
    have hpi_ne : (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero
    field_simp [hpi_ne]
  have h1e_ne : (1 : ℂ) + Complex.exp (-(x : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_ne_zero]
    linarith [Real.exp_pos (-x)]
  rw [h2pi_r] at heq
  apply mul_left_cancel₀ h1e_ne
  rw [heq]
  have hrhs_real : ((1 : ℂ) + Complex.exp (-(x : ℂ))) * ((1 / Real.cosh (x / 2) : ℝ) : ℂ) =
      2 * Complex.exp ((-(x / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    rw [Real.cosh_eq]
    have he1 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 < (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 := by positivity
    field_simp [hpos.ne']
    nlinarith [he1, he2]
  exact hrhs_real.symm

/-- The rational-weight Mellin kernel `(π / A) / sin(π w / A)`. -/
noncomputable def ratKernel (A : ℝ) (w : ℂ) : ℂ :=
  ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * w)

/-- Defining formula for `ratKernel`. -/
theorem ratKernel_eq (A : ℝ) (w : ℂ) :
    ratKernel A w = ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * w) := by
  rw [ratKernel]

/-- The rotated Mellin kernel `K_A(w) = ((π / A) / sin(π w / A)) * exp(-i (π / 4) w)`. -/
noncomputable def expRatKernel (A : ℝ) (w : ℂ) : ℂ :=
  ratKernel A w * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)

/-- Defining formula for `expRatKernel`. -/
theorem expRatKernel_eq (A : ℝ) (w : ℂ) :
    expRatKernel A w = ratKernel A w * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) := by
  rw [expRatKernel]

/-- Zeroth-order rational weight `f_A(y) = 1 / (1 + e^{-A y})`. -/
noncomputable def ratWeight0 (A y : ℝ) : ℝ :=
  1 / (1 + Real.exp (-A * y))

/-- Defining formula for `ratWeight0`. -/
theorem ratWeight0_eq (A y : ℝ) : ratWeight0 A y = 1 / (1 + Real.exp (-A * y)) := by
  rw [ratWeight0]

/-- First derivative `f_A'(y) = A e^{-A y} / (1 + e^{-A y})^2`. -/
noncomputable def ratWeight1 (A y : ℝ) : ℝ :=
  A * Real.exp (-A * y) / (1 + Real.exp (-A * y)) ^ 2

/-- Defining formula for `ratWeight1`. -/
theorem ratWeight1_eq (A y : ℝ) :
    ratWeight1 A y = A * Real.exp (-A * y) / (1 + Real.exp (-A * y)) ^ 2 := by
  rw [ratWeight1]

/-- Second derivative `f_A''(y) = A^2 e^{-A y} (e^{-A y} - 1) / (1 + e^{-A y})^3`. -/
noncomputable def ratWeight2 (A y : ℝ) : ℝ :=
  A ^ 2 * Real.exp (-A * y) * (Real.exp (-A * y) - 1) / (1 + Real.exp (-A * y)) ^ 3

/-- Defining formula for `ratWeight2`. -/
theorem ratWeight2_eq (A y : ℝ) :
    ratWeight2 A y =
      A ^ 2 * Real.exp (-A * y) * (Real.exp (-A * y) - 1) / (1 + Real.exp (-A * y)) ^ 3 := by
  rw [ratWeight2]

@[simp]
theorem ratWeight0_zero (A : ℝ) : ratWeight0 A 0 = 1 / 2 := by
  simp [ratWeight0]; norm_num

@[simp]
theorem ratKernel_neg_conj (A : ℝ) (w : ℂ) :
    ratKernel A (-conj w) = -conj (ratKernel A w) := by
  simp only [ratKernel, map_div₀, Complex.conj_ofReal]
  rw [mul_neg, Complex.sin_neg, div_neg, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]

@[simp]
theorem expRatKernel_neg_conj (A : ℝ) (w : ℂ) :
    expRatKernel A (-conj w) = -conj (expRatKernel A w) := by
  simp only [expRatKernel, ratKernel_neg_conj, map_mul, ← Complex.exp_conj, neg_mul]
  have hexp : Complex.exp (-(I * ((π / 4 : ℝ) : ℂ) * -conj w)) =
      Complex.exp (conj (-(I * ((π / 4 : ℝ) : ℂ) * w))) := by
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hexp]

theorem hasDerivAt_ratWeight0 (A y : ℝ) :
    HasDerivAt (ratWeight0 A) (ratWeight1 A y) y := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-A * t)) (-A * Real.exp (-A * y)) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-A * t)) (Real.exp (-A * y) * (-A * 1)) y :=
      (Real.hasDerivAt_exp (-A * y)).comp y ((hasDerivAt_id y).const_mul (-A))
    rwa [mul_one, mul_comm] at h1
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-A * t)) (-A * Real.exp (-A * y)) y := by
    simpa using he.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-A * y) ≠ 0 := by positivity
  have h2 := h1.inv hne
  have hfun : ratWeight0 A = fun t : ℝ ↦ (1 + Real.exp (-A * t))⁻¹ := by
    ext t; simp [ratWeight0, one_div]
  rw [hfun]
  convert h2 using 1
  simp only [ratWeight1]; ring

theorem hasDerivAt_ratWeight1 (A y : ℝ) :
    HasDerivAt (ratWeight1 A) (ratWeight2 A y) y := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-A * t)) (-A * Real.exp (-A * y)) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-A * t)) (Real.exp (-A * y) * (-A * 1)) y :=
      (Real.hasDerivAt_exp (-A * y)).comp y ((hasDerivAt_id y).const_mul (-A))
    rwa [mul_one, mul_comm] at h1
  have hnum : HasDerivAt (fun t : ℝ ↦ A * Real.exp (-A * t))
      (A * (-A * Real.exp (-A * y))) y := he.const_mul A
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-A * t)) ^ 2)
      (2 * (1 + Real.exp (-A * y)) ^ 1 * (-A * Real.exp (-A * y))) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-A * t)) (-A * Real.exp (-A * y)) y := by
      simpa using he.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-A * t)) ^ 2)
        ((2 : ℕ) * (1 + Real.exp (-A * y)) ^ (2 - 1) * (-A * Real.exp (-A * y))) y := h1.pow 2
    simpa using h2
  have hne : (1 + Real.exp (-A * y)) ^ 2 ≠ 0 := by positivity
  have hq := hnum.div hden hne
  have hfun : ratWeight1 A = fun t : ℝ ↦ A * Real.exp (-A * t) / (1 + Real.exp (-A * t)) ^ 2 := by
    ext t; rfl
  rw [hfun]
  convert hq using 1
  have hp : 1 + Real.exp (-A * y) ≠ 0 := by positivity
  rw [ratWeight2]
  field_simp [hp]
  ring

/-- `sin(π w / A) ≠ 0` on the open strip `0 < Re w < A`. -/
theorem ratKernel_sin_ne_zero {A : ℝ} (hA : 0 < A) {w : ℂ}
    (hre0 : 0 < w.re) (hreA : w.re < A) :
    Complex.sin (((π / A : ℝ) : ℂ) * w) ≠ 0 := by
  intro h0
  have hsplit : ((π / A : ℝ) : ℂ) * w =
      (((π / A) * w.re : ℝ) : ℂ) + (((π / A) * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have h1 := abs_sin_le_norm_sin_add_mul_I ((π / A) * w.re) ((π / A) * w.im)
  rw [← hsplit, h0, norm_zero] at h1
  have hsin_pos : 0 < Real.sin ((π / A) * w.re) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hA]
      exact mul_lt_mul_of_pos_left hreA Real.pi_pos)
  linarith [abs_of_pos hsin_pos]

/-- Exponential decay bound for `ratKernel A (σ + i v)` on `0 < σ < A`. -/
theorem norm_ratKernel_le_decay {A σ : ℝ} (hA : 0 < A) (hσ0 : 0 < σ) (hσA : σ < A) (v : ℝ) :
    ‖ratKernel A ((σ : ℂ) + (v : ℂ) * I)‖ ≤
      (π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3) * Real.exp (-(π / A) * |v|) := by
  have hsin_pos : 0 < Real.sin (π * σ / A) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hA]; exact mul_lt_mul_of_pos_left hσA Real.pi_pos)
  have hsplit : ((π / A : ℝ) : ℂ) * ((σ : ℂ) + (v : ℂ) * I) =
      ((π * σ / A : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp; ring
  simp only [ratKernel, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ π / A)]
  rw [hsplit, div_eq_mul_inv]
  have hgoal : ‖Complex.sin (((π * σ / A : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I)‖⁻¹ ≤
      (Real.exp 1 / Real.sin (π * σ / A) + 3) * Real.exp (-(π / A) * |v|) := by
    rcases le_or_gt 1 ((π / A) * |v|) with hv | hv
    · have hsh : Real.sinh ((π / A) * |v|) ≤
          ‖Complex.sin (((π * σ / A : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I)‖ := by
        have h1 := abs_sinh_le_norm_sin_add_mul_I (π * σ / A) ((π / A) * v)
        rwa [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos (by positivity : 0 < π / A)] at h1
      have hsh_pos : 0 < Real.sinh ((π / A) * |v|) := Real.sinh_pos_iff.mpr (by linarith)
      have hinv := (inv_anti₀ hsh_pos hsh).trans (inv_sinh_le_three_exp_neg hv)
      rw [← neg_mul] at hinv
      have hpos : 0 ≤ Real.exp 1 / Real.sin (π * σ / A) := by positivity
      nlinarith [Real.exp_pos (-(π / A) * |v|)]
    · have h1 := abs_sin_le_norm_sin_add_mul_I (π * σ / A) ((π / A) * v)
      rw [abs_of_pos hsin_pos] at h1
      have hinv := inv_anti₀ hsin_pos h1
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(π / A) * |v|) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h2 : (Real.sin (π * σ / A))⁻¹ ≤
          (Real.exp 1 / Real.sin (π * σ / A)) * Real.exp (-(π / A) * |v|) := by
        calc (Real.sin (π * σ / A))⁻¹ = (Real.sin (π * σ / A))⁻¹ * 1 := (mul_one _).symm
          _ ≤ (Real.sin (π * σ / A))⁻¹ * (Real.exp 1 * Real.exp (-(π / A) * |v|)) :=
              mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr hsin_pos.le)
          _ = (Real.exp 1 / Real.sin (π * σ / A)) * Real.exp (-(π / A) * |v|) := by ring
      nlinarith [Real.exp_pos (-(π / A) * |v|)]
  calc (π / A) * ‖Complex.sin (((π * σ / A : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I)‖⁻¹
      ≤ (π / A) * ((Real.exp 1 / Real.sin (π * σ / A) + 3) * Real.exp (-(π / A) * |v|)) :=
        mul_le_mul_of_nonneg_left hgoal (by positivity)
    _ = _ := by ring

/-- Exact Mellin inversion identity for `ratKernel A`: for `0 < σ₀ < A` and all `y ∈ ℝ`,
`(2π)⁻¹ ∫_{-∞}^∞ e^{y(σ₀ + i v)} (π/A) / sin(π(σ₀ + i v)/A) dv = 1 / (1 + e^{-A y})`. -/
theorem integral_ratKernel_exp {A σ₀ : ℝ} (hA : 0 < A) (hσ₀ : 0 < σ₀) (hσ₀A : σ₀ < A) (y : ℝ) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, Complex.exp ((y : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
      (ratWeight0 A y : ℂ) := by
  have hmid : ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, Complex.exp ((y : ℂ) * (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I)) *
        ratKernel A (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I) =
      (ratWeight0 A y : ℂ) := by
    have hfun : ∀ v : ℝ,
        Complex.exp ((y : ℂ) * (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I)) *
          ratKernel A (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I) =
        (((π / A) * Real.exp (A * y / 2) : ℝ) : ℂ) *
          (Complex.exp (I * ((A * y : ℝ) : ℂ) * ((v / A : ℝ) : ℂ)) /
            Complex.cosh ((π : ℂ) * ((v / A : ℝ) : ℂ))) := by
      intro v
      have hsin : Complex.sin (((π / A : ℝ) : ℂ) * (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I)) =
          Complex.cosh ((π : ℂ) * ((v / A : ℝ) : ℂ)) := by
        have harg : ((π / A : ℝ) : ℂ) * (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I) =
            ((π : ℂ) * ((v / A : ℝ) : ℂ)) * I + (π : ℂ) / 2 := by
          push_cast; field_simp [hA.ne']; ring
        rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I]
      have hexp : Complex.exp ((y : ℂ) * (((A / 2 : ℝ) : ℂ) + (v : ℂ) * I)) =
          ((Real.exp (A * y / 2) : ℝ) : ℂ) *
            Complex.exp (I * ((A * y : ℝ) : ℂ) * ((v / A : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hA.ne']
      simp only [ratKernel, hsin, hexp, Complex.ofReal_mul]
      ring
    simp_rw [hfun]
    rw [MeasureTheory.integral_const_mul]
    have hchg : ∫ v : ℝ, Complex.exp (I * ((A * y : ℝ) : ℂ) * ((v / A : ℝ) : ℂ)) /
        Complex.cosh ((π : ℂ) * ((v / A : ℝ) : ℂ)) =
        A * ∫ u : ℝ, Complex.exp (I * ((A * y : ℝ) : ℂ) * (u : ℂ)) /
          Complex.cosh ((π : ℂ) * (u : ℂ)) := by
      have h := Measure.integral_comp_div
        (fun u : ℝ ↦ Complex.exp (I * ((A * y : ℝ) : ℂ) * (u : ℂ)) /
          Complex.cosh ((π : ℂ) * (u : ℂ))) A
      simpa [abs_of_pos hA, Complex.real_smul] using h
    rw [hchg, integral_sech_fourier (A * y)]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [ratWeight0, Real.cosh_eq]
    have hpos : 0 < (Real.exp (A * y / 2) + Real.exp (-(A * y / 2))) / 2 := by positivity
    have he3 : Real.exp (A * y / 2) * Real.exp (-(A * y)) = Real.exp (-(A * y / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : 1 + Real.exp (-A * y) ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hA.ne', hpos.ne', hne]
    linarith [he3]
  rw [← hmid]
  congr 1
  set a : ℝ := min σ₀ (A / 2)
  set b : ℝ := max σ₀ (A / 2)
  have ha0 : 0 < a := lt_min hσ₀ (half_pos hA)
  have hbA : b < A := max_lt hσ₀A (half_lt_self hA)
  have hab : a ≤ b := min_le_max
  set g : ℂ → ℂ := fun w ↦ Complex.exp ((y : ℂ) * w) * ratKernel A w
  have hg_int : ∀ σ : ℝ, 0 < σ → σ < A →
      Integrable (fun v : ℝ ↦ g ((σ : ℂ) + (v : ℂ) * I)) volume := by
    intro σ hσ1 hσ2
    have hmap : Continuous (fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous (fun v : ℝ ↦ g ((σ : ℂ) + (v : ℂ) * I)) :=
      (Complex.continuous_exp.comp (continuous_const.mul hmap)).mul
        (continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
          (fun v ↦ ratKernel_sin_ne_zero hA (by simpa using hσ1) (by simpa using hσ2)))
    set C : ℝ := Real.exp (y * σ) * ((π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3))
    refine Integrable.mono' (g := fun v : ℝ ↦ C * Real.exp (-(π / A) * |v|))
      ((integrable_exp_neg_mul_abs (by positivity : 0 < π / A)).const_mul C)
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    simp only [g, norm_mul, Complex.norm_exp]
    have hre : ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)).re = y * σ := by simp
    rw [hre]
    calc Real.exp (y * σ) * ‖ratKernel A ((σ : ℂ) + (v : ℂ) * I)‖
        ≤ Real.exp (y * σ) * ((π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3) *
            Real.exp (-(π / A) * |v|)) :=
          mul_le_mul_of_nonneg_left (norm_ratKernel_le_decay hA hσ1 hσ2 v) (Real.exp_pos _).le
      _ = C * Real.exp (-(π / A) * |v|) := by ring
  have hshift : ∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I) = ∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I) := by
    have hrect : ∀ V : ℝ, 1 ≤ V →
        (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
          (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
          I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
          I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)) = 0 := by
      intro V hV
      set z : ℂ := (a : ℂ) + (-V : ℂ) * I
      set w : ℂ := (b : ℂ) + (V : ℂ) * I
      have hdiff : DifferentiableOn ℂ g (Complex.Rectangle z w) := fun u hu ↦ by
        have hre : u.re ∈ Set.Icc a b := by
          have := hu.1; simpa [z, w, Set.uIcc_of_le hab] using this
        refine (((differentiableAt_const (y : ℂ) |>.mul differentiableAt_id).cexp).mul
          ((differentiableAt_const _).div
            ((Complex.differentiable_sin _).comp u
              (differentiableAt_const _ |>.mul differentiableAt_id))
            (ratKernel_sin_ne_zero hA (lt_of_lt_of_le ha0 hre.1)
              (lt_of_le_of_lt hre.2 hbA)))).differentiableWithinAt
      have hz0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
        (by simpa [Complex.Rectangle, z, w, Set.uIcc_of_le hab,
          Set.uIcc_of_le (by linarith : -V ≤ V)] using hdiff)
      simpa [z, w, smul_eq_mul] using hz0
    have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      set M : ℝ := Real.exp (|y| * A) * (π / A) * (b - a)
      refine squeeze_zero_norm' ?_ (show Tendsto (fun V : ℝ ↦ M / Real.sinh ((π / A) * V))
          atTop (𝓝 0) by
        exact tendsto_const_nhds.div_atTop
          (tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < π / A))))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
      have hbd : ∀ x ∈ Set.uIoc a b,
          ‖g ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
            Real.exp (|y| * A) * (π / A) / Real.sinh ((π / A) * V) := by
        intro x hx
        rw [Set.uIoc_of_le hab] at hx
        have hx0 : 0 ≤ x := le_trans ha0.le hx.1.le
        have hxA : x ≤ A := le_trans hx.2 hbA.le
        simp only [g, ratKernel, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ π / A)]
        have hre : ((y : ℂ) * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).re = y * x := by simp
        rw [hre]
        have hexp : Real.exp (y * x) ≤ Real.exp (|y| * A) := by
          refine Real.exp_le_exp.mpr ?_
          calc y * x ≤ |y| * x := mul_le_mul_of_nonneg_right (le_abs_self y) hx0
            _ ≤ |y| * A := mul_le_mul_of_nonneg_left hxA (abs_nonneg y)
        have hsin : Real.sinh ((π / A) * V) ≤
            ‖Complex.sin (((π / A : ℝ) : ℂ) * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))‖ := by
          have hsplit : ((π / A : ℝ) : ℂ) * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I) =
              (((π / A) * x : ℝ) : ℂ) + (((π / A) * (sgn * V) : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp
          rw [hsplit]
          have h1 := abs_sinh_le_norm_sin_add_mul_I ((π / A) * x) ((π / A) * (sgn * V))
          have h2 : |Real.sinh ((π / A) * (sgn * V))| = Real.sinh ((π / A) * V) := by
            rw [abs_sinh_eq_sinh_abs, abs_mul, abs_mul,
              abs_of_pos (by positivity : 0 < π / A),
              hsgn, one_mul, abs_of_pos (by linarith : (0 : ℝ) < V)]
          rwa [h2] at h1
        rw [mul_div_assoc]
        exact mul_le_mul hexp
          (div_le_div_of_nonneg_left (by positivity)
            (Real.sinh_pos_iff.mpr (by positivity)) hsin)
          (by positivity) (Real.exp_pos _).le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
      calc _ ≤ _ := hnorm
        _ = M / Real.sinh ((π / A) * V) := by simp only [M]; ring
    have hlim : Tendsto (fun V : ℝ ↦
        (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
          (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
          I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
          I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)))
        atTop (𝓝 (I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) -
          I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)))) := by
      have ha_lim := intervalIntegral_tendsto_integral (hg_int a ha0 (lt_of_le_of_lt hab hbA))
        tendsto_neg_atTop_atBot tendsto_id
      have hb_lim := intervalIntegral_tendsto_integral (hg_int b (lt_of_lt_of_le ha0 hab) hbA)
        tendsto_neg_atTop_atBot tendsto_id
      have h1 : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I))
          atTop (𝓝 0) := by simpa using hhoriz (-1) (by norm_num)
      have h2 : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I))
          atTop (𝓝 0) := by simpa using hhoriz 1 (by norm_num)
      simpa using ((h1.sub h2).add (hb_lim.const_mul I)).sub (ha_lim.const_mul I)
    have hzero : Tendsto (fun V : ℝ ↦
        (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
          (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
          I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
          I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun V hV ↦ (hrect V hV).symm)
    have heq := tendsto_nhds_unique hlim hzero
    exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp heq)).symm
  rcases le_total σ₀ (A / 2) with hle | hle
  · simpa [a, b, min_eq_left hle, max_eq_right hle] using hshift
  · simpa [a, b, min_eq_right hle, max_eq_left hle] using hshift.symm

/-- First derivative under the integral sign for `ratKernel`:
`(2π)⁻¹ ∫_{-∞}^∞ (σ₀ + i v) e^{y(σ₀ + i v)} K_A(σ₀ + i v) dv = f_A'(y)`. -/
theorem integral_ratKernel_mul_exp {A σ₀ : ℝ} (hA : 0 < A) (hσ₀ : 0 < σ₀) (hσ₀A : σ₀ < A)
    (y : ℝ) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, ((σ₀ : ℂ) + (v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
      (ratWeight1 A y : ℂ) := by
  set F : ℝ → ℝ → ℂ := fun t v ↦
    Complex.exp ((t : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) * ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set F' : ℝ → ℝ → ℂ := fun t v ↦
    ((σ₀ : ℂ) + (v : ℂ) * I) *
      Complex.exp ((t : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) * ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set C₀ : ℝ := Real.exp ((|y| + 1) * σ₀) *
    ((π / A) * (Real.exp 1 / Real.sin (π * σ₀ / A) + 3))
  set bound : ℝ → ℝ := fun v ↦ (|v| + σ₀) * C₀ * Real.exp (-(π / A) * |v|)
  have hbound_int : Integrable bound volume := by
    have h1 := (integrable_add_abs_pow_mul_exp_neg (by positivity : 0 < π / A) hσ₀.le 1).const_mul
      C₀
    exact h1.congr (Eventually.of_forall fun v ↦ by simp only [bound, pow_one]; ring)
  have hmap : Continuous (fun v : ℝ ↦ (σ₀ : ℂ) + (v : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hK_cont : Continuous (fun v : ℝ ↦ ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) :=
    continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
      (fun v ↦ ratKernel_sin_ne_zero hA (by simpa using hσ₀) (by simpa using hσ₀A))
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) volume := Eventually.of_forall fun t ↦
    ((Complex.continuous_exp.comp (continuous_const.mul hmap)).mul hK_cont).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    refine Integrable.mono' (g := fun v : ℝ ↦ C₀ * Real.exp (-(π / A) * |v|))
      ((integrable_exp_neg_mul_abs (by positivity : 0 < π / A)).const_mul C₀)
      hF_meas.self_of_nhds (Eventually.of_forall fun v ↦ ?_)
    simp only [F, norm_mul, Complex.norm_exp]
    have hre : ((y : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)).re = y * σ₀ := by simp
    rw [hre]
    have hexp : Real.exp (y * σ₀) ≤ Real.exp ((|y| + 1) * σ₀) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self y, hσ₀])
    calc Real.exp (y * σ₀) * ‖ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)‖
        ≤ Real.exp ((|y| + 1) * σ₀) * ((π / A) * (Real.exp 1 / Real.sin (π * σ₀ / A) + 3) *
            Real.exp (-(π / A) * |v|)) :=
          mul_le_mul hexp (norm_ratKernel_le_decay hA hσ₀ hσ₀A v) (norm_nonneg _)
            (Real.exp_pos _).le
      _ = C₀ * Real.exp (-(π / A) * |v|) := by simp only [C₀]; ring
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    ((hmap.mul (Complex.continuous_exp.comp (continuous_const.mul hmap))).mul
      hK_cont).aestronglyMeasurable
  have hF_deriv : ∀ᵐ v ∂volume, ∀ t ∈ Metric.ball y 1, HasDerivAt (fun s ↦ F s v) (F' t v) t :=
    Eventually.of_forall fun v t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))
          ((σ₀ : ℂ) + (v : ℂ) * I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((σ₀ : ℂ) + (v : ℂ) * I)
      have h2 := (h1.cexp).mul_const (ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I))
      simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h2
  have hF'_bound : ∀ᵐ v ∂volume, ∀ t ∈ Metric.ball y 1, ‖F' t v‖ ≤ bound v :=
    Eventually.of_forall fun v t ht ↦ by
      have ht_le : t ≤ |y| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [(abs_sub_le_iff.mp ht.le).1, le_abs_self y]
      simp only [F', bound, norm_mul, Complex.norm_exp]
      have hre : ((t : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)).re = t * σ₀ := by simp
      rw [hre]
      have hnw : ‖(σ₀ : ℂ) + (v : ℂ) * I‖ ≤ |v| + σ₀ := by
        have h1 := norm_add_le (σ₀ : ℂ) ((v : ℂ) * I)
        simp only [Complex.norm_real, Real.norm_of_nonneg hσ₀.le, norm_mul, Complex.norm_I,
          mul_one, Real.norm_eq_abs] at h1
        linarith
      have hexp : Real.exp (t * σ₀) ≤ Real.exp ((|y| + 1) * σ₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_le hσ₀.le)
      calc ‖(σ₀ : ℂ) + (v : ℂ) * I‖ * Real.exp (t * σ₀) *
              ‖ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)‖
          ≤ (|v| + σ₀) * Real.exp ((|y| + 1) * σ₀) *
              ((π / A) * (Real.exp 1 / Real.sin (π * σ₀ / A) + 3) *
                Real.exp (-(π / A) * |v|)) :=
            mul_le_mul
              (mul_le_mul hnw hexp (Real.exp_pos _).le (by positivity))
              (norm_ratKernel_le_decay hA hσ₀ hσ₀A v) (norm_nonneg _) (by positivity)
        _ = (|v| + σ₀) * C₀ * Real.exp (-(π / A) * |v|) := by simp only [C₀]; ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds y zero_lt_one) hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
  have hderiv_lhs := hderiv.const_mul ((2 * π : ℝ) : ℂ)⁻¹
  have hfun_eq : (fun t : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F t v) =
      fun t : ℝ ↦ (ratWeight0 A t : ℂ) := by
    ext t; exact integral_ratKernel_exp hA hσ₀ hσ₀A t
  rw [hfun_eq] at hderiv_lhs
  have hderiv_rhs : HasDerivAt (fun t : ℝ ↦ (ratWeight0 A t : ℂ)) (ratWeight1 A y : ℂ) y :=
    (hasDerivAt_ratWeight0 A y).ofReal_comp
  exact hderiv_lhs.unique hderiv_rhs

/-- Second derivative under the integral sign for `ratKernel`:
`(2π)⁻¹ ∫_{-∞}^∞ (σ₀ + i v)^2 e^{y(σ₀ + i v)} K_A(σ₀ + i v) dv = f_A''(y)`. -/
theorem integral_ratKernel_mul_sq_exp {A σ₀ : ℝ} (hA : 0 < A) (hσ₀ : 0 < σ₀) (hσ₀A : σ₀ < A)
    (y : ℝ) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, ((σ₀ : ℂ) + (v : ℂ) * I) ^ 2 *
        Complex.exp ((y : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
      (ratWeight2 A y : ℂ) := by
  set F : ℝ → ℝ → ℂ := fun t v ↦
    ((σ₀ : ℂ) + (v : ℂ) * I) *
      Complex.exp ((t : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) * ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set F' : ℝ → ℝ → ℂ := fun t v ↦
    ((σ₀ : ℂ) + (v : ℂ) * I) ^ 2 *
      Complex.exp ((t : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) * ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set C₀ : ℝ := Real.exp ((|y| + 1) * σ₀) *
    ((π / A) * (Real.exp 1 / Real.sin (π * σ₀ / A) + 3))
  set bound : ℝ → ℝ := fun v ↦ (|v| + σ₀) ^ 2 * C₀ * Real.exp (-(π / A) * |v|)
  have hbound_int : Integrable bound volume := by
    have h2 := (integrable_add_abs_pow_mul_exp_neg (by positivity : 0 < π / A) hσ₀.le 2).const_mul
      C₀
    exact h2.congr (Eventually.of_forall fun v ↦ by simp only [bound]; ring)
  have hmap : Continuous (fun v : ℝ ↦ (σ₀ : ℂ) + (v : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hK_cont : Continuous (fun v : ℝ ↦ ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) :=
    continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
      (fun v ↦ ratKernel_sin_ne_zero hA (by simpa using hσ₀) (by simpa using hσ₀A))
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) volume := Eventually.of_forall fun t ↦
    ((hmap.mul (Complex.continuous_exp.comp (continuous_const.mul hmap))).mul
      hK_cont).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    have hdom : Integrable (fun v : ℝ ↦ (|v| + σ₀) * C₀ * Real.exp (-(π / A) * |v|)) volume :=
      ((integrable_add_abs_pow_mul_exp_neg (by positivity : 0 < π / A) hσ₀.le 1).const_mul
        C₀).congr (Eventually.of_forall fun v ↦ by simp only [pow_one]; ring)
    refine Integrable.mono' hdom hF_meas.self_of_nhds (Eventually.of_forall fun v ↦ ?_)
    simp only [F, norm_mul, Complex.norm_exp]
    have hre : ((y : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)).re = y * σ₀ := by simp
    rw [hre]
    have hnw : ‖(σ₀ : ℂ) + (v : ℂ) * I‖ ≤ |v| + σ₀ := by
      have h1 := norm_add_le (σ₀ : ℂ) ((v : ℂ) * I)
      simp only [Complex.norm_real, Real.norm_of_nonneg hσ₀.le, norm_mul, Complex.norm_I,
        mul_one, Real.norm_eq_abs] at h1
      linarith
    have hexp : Real.exp (y * σ₀) ≤ Real.exp ((|y| + 1) * σ₀) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self y, hσ₀])
    calc _ ≤ (|v| + σ₀) * Real.exp ((|y| + 1) * σ₀) *
            ((π / A) * (Real.exp 1 / Real.sin (π * σ₀ / A) + 3) *
              Real.exp (-(π / A) * |v|)) :=
          mul_le_mul (mul_le_mul hnw hexp (Real.exp_pos _).le (by positivity))
            (norm_ratKernel_le_decay hA hσ₀ hσ₀A v) (norm_nonneg _) (by positivity)
      _ = (|v| + σ₀) * C₀ * Real.exp (-(π / A) * |v|) := by simp only [C₀]; ring
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    (((hmap.pow 2).mul (Complex.continuous_exp.comp (continuous_const.mul hmap))).mul
      hK_cont).aestronglyMeasurable
  have hF_deriv : ∀ᵐ v ∂volume, ∀ t ∈ Metric.ball y 1, HasDerivAt (fun s ↦ F s v) (F' t v) t :=
    Eventually.of_forall fun v t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I))
          ((σ₀ : ℂ) + (v : ℂ) * I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((σ₀ : ℂ) + (v : ℂ) * I)
      have h2 := ((h1.cexp).const_mul ((σ₀ : ℂ) + (v : ℂ) * I)).mul_const
        (ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I))
      simpa [F, F', sq, mul_comm, mul_left_comm, mul_assoc] using h2
  have hF'_bound : ∀ᵐ v ∂volume, ∀ t ∈ Metric.ball y 1, ‖F' t v‖ ≤ bound v :=
    Eventually.of_forall fun v t ht ↦ by
      have ht_le : t ≤ |y| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [(abs_sub_le_iff.mp ht.le).1, le_abs_self y]
      simp only [F', bound, norm_mul, norm_pow, Complex.norm_exp]
      have hre : ((t : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)).re = t * σ₀ := by simp
      rw [hre]
      have hnw : ‖(σ₀ : ℂ) + (v : ℂ) * I‖ ≤ |v| + σ₀ := by
        have h1 := norm_add_le (σ₀ : ℂ) ((v : ℂ) * I)
        simp only [Complex.norm_real, Real.norm_of_nonneg hσ₀.le, norm_mul, Complex.norm_I,
          mul_one, Real.norm_eq_abs] at h1
        linarith
      have hnw2 : ‖(σ₀ : ℂ) + (v : ℂ) * I‖ ^ 2 ≤ (|v| + σ₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnw 2
      have hexp : Real.exp (t * σ₀) ≤ Real.exp ((|y| + 1) * σ₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_le hσ₀.le)
      calc _ ≤ (|v| + σ₀) ^ 2 * Real.exp ((|y| + 1) * σ₀) *
              ((π / A) * (Real.exp 1 / Real.sin (π * σ₀ / A) + 3) *
                Real.exp (-(π / A) * |v|)) :=
            mul_le_mul (mul_le_mul hnw2 hexp (Real.exp_pos _).le (by positivity))
              (norm_ratKernel_le_decay hA hσ₀ hσ₀A v) (norm_nonneg _) (by positivity)
        _ = (|v| + σ₀) ^ 2 * C₀ * Real.exp (-(π / A) * |v|) := by simp only [C₀]; ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds y zero_lt_one) hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
  have hderiv_lhs := hderiv.const_mul ((2 * π : ℝ) : ℂ)⁻¹
  have hfun_eq : (fun t : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F t v) =
      fun t : ℝ ↦ (ratWeight1 A t : ℂ) := by
    ext t; exact integral_ratKernel_mul_exp hA hσ₀ hσ₀A t
  rw [hfun_eq] at hderiv_lhs
  have hderiv_rhs : HasDerivAt (fun t : ℝ ↦ (ratWeight1 A t : ℂ)) (ratWeight2 A y : ℂ) y :=
    (hasDerivAt_ratWeight1 A y).ofReal_comp
  exact hderiv_lhs.unique hderiv_rhs

end

end ExplicitPrimeAbundancy
