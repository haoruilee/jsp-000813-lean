module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Vertical-Line Bromwich Integrals and the Laplace–Riesz Kernel

This module develops the normalized vertical-line Bromwich contour integral and the damped
Laplace–Riesz kernel used in analytic number theory:

1. **Vertical-line contour integrals and Mellin inversion bridge**: the normalized contour integral
   $\mathcal{I}_{(a)}(f) = \frac{1}{2\pi}\int_{\mathbb{R}} f(a + y i)\,dy$ along
   $\mathrm{Re}(z) = a$ (`verticalLineIntegral`), its bridge to `mellinInv`
   (`mellinInv_eq_verticalLineIntegral`), its linearity and congruence properties under
   `Complex.VerticalIntegrable`, positive argument scaling (`verticalIntegrable_scale`,
   `verticalLineIntegral_scale`), and term-by-term series integration under a summable $L^1$ norm
   bound (`hasSum_verticalLineIntegral`, `verticalLineIntegral_tsum`).
2. **Damped Laplace–Riesz kernel**: the truncated power kernel
   $f_{a, s}(x) = \mathbf{1}_{(0, \infty)}(x)\frac{x^{s-1}}{\Gamma(s)}e^{-a x}$
   (`laplaceRieszKernel`), its vanishing at the non-positive integer poles of $\Gamma(s)$
   (`laplaceRieszKernel_of_Gamma_eq_zero`, `laplaceRieszKernel_neg_nat`), its indicator,
   $\max(x, 0)$, and exponential damping representations, its continuity on $\mathbb{R}$ for
   $\mathrm{Re}(s) > 1$ (`continuous_laplaceRieszKernel`), and its Bochner integrability and
   Laplace and Mellin integral evaluations (`integrable_laplaceRieszKernel`,
   `integral_laplaceRieszKernel`, `integrable_laplaceRieszKernel_mul_exp_neg_mul`,
   `integral_laplaceRieszKernel_mul_exp_neg_mul`, `mellinConvergent_laplaceRieszKernel`,
   `mellin_laplaceRieszKernel`).

## Main declarations

- `verticalLineIntegral`, `mellinInv_eq_verticalLineIntegral`, `verticalIntegrable_scale`,
  `verticalLineIntegral_scale`, `hasSum_verticalLineIntegral`, `verticalLineIntegral_tsum`
- `laplaceRieszKernel`, `laplaceRieszKernel_of_pos`, `laplaceRieszKernel_of_nonpos`,
  `laplaceRieszKernel_neg_nat`, `continuous_laplaceRieszKernel`
- `integrable_laplaceRieszKernel`, `integral_laplaceRieszKernel`
- `integrable_laplaceRieszKernel_mul_exp_neg_mul`, `integral_laplaceRieszKernel_mul_exp_neg_mul`
- `mellinConvergent_laplaceRieszKernel`, `mellin_laplaceRieszKernel`
-/

@[expose] public section

section VerticalLineAndLaplaceRieszKernel

open MeasureTheory Set

/-- The normalized contour integral $\frac{1}{2\pi i} \int_{(a)} f(z)\,dz$ along the vertical line
$\mathrm{Re}(z) = a$, parameterized by $z = a + y i$ with $dz = i\,dy$ so that
$\frac{i}{2\pi i} = \frac{1}{2\pi}$. -/
noncomputable def verticalLineIntegral (a : ℝ) (f : ℂ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, f (a + y * Complex.I)

/-- Unfolding lemma for `verticalLineIntegral`. -/
lemma verticalLineIntegral_def (a : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegral a f = (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, f (a + y * Complex.I) :=
  (rfl)

/-- Bridge expressing the inverse Mellin transform `mellinInv` along $\mathrm{Re}(s) = \sigma$ as
the `verticalLineIntegral` of $s \mapsto x^{-s} f(s)$. -/
lemma mellinInv_eq_verticalLineIntegral (σ : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    mellinInv σ f x = verticalLineIntegral σ (fun s : ℂ ↦ (Complex.ofReal x) ^ (-s) * f s) := by
  simp [mellinInv, verticalLineIntegral_def, Complex.real_smul]

/-- The vertical line integral of the zero function is zero. -/
@[simp, grind =]
lemma verticalLineIntegral_zero (a : ℝ) : verticalLineIntegral a (fun _ ↦ 0) = 0 := by
  simp [verticalLineIntegral_def]

/-- The vertical line integral commutes with negation. -/
@[simp]
lemma verticalLineIntegral_neg (a : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegral a (fun z ↦ -f z) = -verticalLineIntegral a f := by
  simp [verticalLineIntegral_def, integral_neg]

/-- Left scalar multiplication factors out of `verticalLineIntegral`. -/
@[simp]
lemma verticalLineIntegral_const_mul (a : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalLineIntegral a (fun z ↦ c * f z) = c * verticalLineIntegral a f := by
  simp only [verticalLineIntegral_def, integral_const_mul]
  ring

/-- Right scalar multiplication factors out of `verticalLineIntegral`. -/
@[simp]
lemma verticalLineIntegral_mul_const (a : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalLineIntegral a (fun z ↦ f z * c) = verticalLineIntegral a f * c := by
  simp only [verticalLineIntegral_def, integral_mul_const]
  ring

/-- Division by a constant factors out of `verticalLineIntegral`. -/
@[simp]
lemma verticalLineIntegral_div_const (a : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalLineIntegral a (fun z ↦ f z / c) = verticalLineIntegral a f / c := by
  simp only [verticalLineIntegral_def, integral_div, mul_div_assoc]

/-- The vertical line integral is additive on functions satisfying `Complex.VerticalIntegrable`
along $\mathrm{Re}(z) = a$. -/
lemma verticalLineIntegral_add {a : ℝ} {f g : ℂ → ℂ}
    (hf : Complex.VerticalIntegrable f a) (hg : Complex.VerticalIntegrable g a) :
    verticalLineIntegral a (fun z ↦ f z + g z) =
      verticalLineIntegral a f + verticalLineIntegral a g := by
  simp only [verticalLineIntegral_def, integral_add hf hg, mul_add]

/-- The vertical line integral respects subtraction of functions satisfying
`Complex.VerticalIntegrable` along $\mathrm{Re}(z) = a$. -/
lemma verticalLineIntegral_sub {a : ℝ} {f g : ℂ → ℂ}
    (hf : Complex.VerticalIntegrable f a) (hg : Complex.VerticalIntegrable g a) :
    verticalLineIntegral a (fun z ↦ f z - g z) =
      verticalLineIntegral a f - verticalLineIntegral a g := by
  simp only [verticalLineIntegral_def, integral_sub hf hg, mul_sub]

/-- Congruence lemma for `verticalLineIntegral` when two functions agree on the vertical line
$\mathrm{Re}(z) = a$. -/
lemma verticalLineIntegral_congr {a : ℝ} {f g : ℂ → ℂ}
    (h : ∀ y : ℝ, f (a + y * Complex.I) = g (a + y * Complex.I)) :
    verticalLineIntegral a f = verticalLineIntegral a g := by
  simp only [verticalLineIntegral_def, h]

/-- Scaling invariance of `Complex.VerticalIntegrable` for $N > 0$: $z \mapsto f(N z)$ is
vertically integrable along $\mathrm{Re}(z) = a$ if and only if $f$ is vertically integrable along
$\mathrm{Re}(s) = N a$. -/
lemma verticalIntegrable_scale {a N : ℝ} (hN : 0 < N) (f : ℂ → ℂ) :
    Complex.VerticalIntegrable (fun z ↦ f (N * z)) a ↔
      Complex.VerticalIntegrable f (N * a) := by
  change Integrable (fun y : ℝ ↦ f (↑N * (↑a + ↑y * Complex.I))) ↔
    Integrable (fun y : ℝ ↦ f (↑(N * a) + ↑y * Complex.I))
  have h_eq : (fun y : ℝ ↦ f (↑N * (↑a + ↑y * Complex.I))) =
      fun y : ℝ ↦ f (↑(N * a) + ↑(N * y) * Complex.I) := by
    ext y
    push_cast
    ring_nf
  rw [h_eq]
  exact integrable_comp_mul_left_iff (fun y : ℝ ↦ f (↑(N * a) + ↑y * Complex.I)) hN.ne'

/-- Change of variables $s = N z$ in a vertical line integral for $N > 0$:
$$\frac{1}{2\pi i} \int_{(a)} f(N z)\,dz =
  \frac{1}{N} \frac{1}{2\pi i} \int_{(N a)} f(s)\,ds.$$ -/
theorem verticalLineIntegral_scale {a N : ℝ} (hN : 0 < N) (f : ℂ → ℂ) :
    verticalLineIntegral a (fun z ↦ f (N * z)) =
      (N : ℂ)⁻¹ * verticalLineIntegral (N * a) f := by
  simp only [verticalLineIntegral_def]
  have h_eq : (fun y : ℝ ↦ f (↑N * (↑a + ↑y * Complex.I))) =
      fun y : ℝ ↦ f (↑(N * a) + ↑(N * y) * Complex.I) := by
    ext y
    push_cast
    ring_nf
  rw [h_eq, Measure.integral_comp_mul_left (fun y : ℝ ↦ f (↑(N * a) + ↑y * Complex.I)) N,
    abs_of_pos (inv_pos.mpr hN), Complex.real_smul, Complex.ofReal_inv]
  ring

/-- Term-by-term integration of an infinite series along a vertical line $\mathrm{Re}(z) = a$
under `Complex.VerticalIntegrable` and a summable $L^1$ norm bound. -/
theorem hasSum_verticalLineIntegral {ι : Type*} [Countable ι] {a : ℝ} {F : ι → ℂ → ℂ}
    (h_int : ∀ m : ι, Complex.VerticalIntegrable (F m) a)
    (h_sum : Summable fun m : ι ↦ ∫ y : ℝ, ‖F m (a + y * Complex.I)‖) :
    HasSum (fun m : ι ↦ verticalLineIntegral a (F m))
      (verticalLineIntegral a (fun z ↦ ∑' m : ι, F m z)) := by
  simpa only [verticalLineIntegral_def] using
    (hasSum_integral_of_summable_integral_norm h_int h_sum).mul_left (1 / (2 * (Real.pi : ℂ)))

/-- Exchange of `verticalLineIntegral` and `tsum` under `Complex.VerticalIntegrable` and a
summable $L^1$ norm bound. -/
theorem verticalLineIntegral_tsum {ι : Type*} [Countable ι] {a : ℝ} {F : ι → ℂ → ℂ}
    (h_int : ∀ m : ι, Complex.VerticalIntegrable (F m) a)
    (h_sum : Summable fun m : ι ↦ ∫ y : ℝ, ‖F m (a + y * Complex.I)‖) :
    verticalLineIntegral a (fun z ↦ ∑' m : ι, F m z) =
      ∑' m : ι, verticalLineIntegral a (F m) :=
  (hasSum_verticalLineIntegral h_int h_sum).tsum_eq.symm

/-- The damped Laplace–Riesz kernel
$$f_{a, s}(x) = \mathbf{1}_{(0, \infty)}(x) \frac{x^{s - 1}}{\Gamma(s)} e^{-a x}$$
on $\mathbb{R}$. At non-positive integers $s = -n$ ($n \in \mathbb{N}$), where
`Complex.Gamma` vanishes at its simple poles, division by zero makes $f_{a, s}$ vanish
identically, matching the entire reciprocal factor $1 / \Gamma(s)$. -/
noncomputable def laplaceRieszKernel (a : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x)) else 0

/-- Unfolding lemma for `laplaceRieszKernel`. -/
lemma laplaceRieszKernel_def (a : ℝ) (s : ℂ) (x : ℝ) :
    laplaceRieszKernel a s x =
      if 0 < x then (x : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x)) else 0 :=
  rfl

/-- For $x > 0$, the damped Laplace–Riesz kernel evaluates to
$\frac{x^{s - 1}}{\Gamma(s)} e^{-a x}$. -/
@[simp, grind =]
lemma laplaceRieszKernel_of_pos (a : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    laplaceRieszKernel a s x =
      (Complex.ofReal x) ^ (s - 1) / Complex.Gamma s * Complex.exp (-(Complex.ofReal a * x)) := by
  simp [laplaceRieszKernel_def, hx]

/-- For $x \le 0$, the damped Laplace–Riesz kernel vanishes: $f_{a, s}(x) = 0$. -/
@[simp, grind =]
lemma laplaceRieszKernel_of_nonpos (a : ℝ) (s : ℂ) {x : ℝ} (hx : x ≤ 0) :
    laplaceRieszKernel a s x = 0 := by
  simp [laplaceRieszKernel_def, not_lt.mpr hx]

/-- Representation of `laplaceRieszKernel` as a `Set.indicator` on $(0, \infty)$. -/
lemma laplaceRieszKernel_eq_indicator (a : ℝ) (s : ℂ) :
    laplaceRieszKernel a s =
      Set.indicator (Ioi 0)
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x))) := by
  ext x
  by_cases hx : 0 < x
  · rw [laplaceRieszKernel_of_pos a s hx, Set.indicator_of_mem (mem_Ioi.mpr hx)]
  · rw [laplaceRieszKernel_of_nonpos a s (not_lt.mp hx), Set.indicator_of_notMem (mt mem_Ioi.mp hx)]

/-- Whenever `Complex.Gamma` vanishes at $s$, `laplaceRieszKernel` vanishes identically. -/
lemma laplaceRieszKernel_of_Gamma_eq_zero (a : ℝ) {s : ℂ} (hs : Complex.Gamma s = 0) (x : ℝ) :
    laplaceRieszKernel a s x = 0 := by
  by_cases hx : 0 < x
  · rw [laplaceRieszKernel_of_pos a s hx, hs, div_zero, zero_mul]
  · exact laplaceRieszKernel_of_nonpos a s (not_lt.mp hx)

/-- At every non-positive integer $s = -n$ ($n \in \mathbb{N}$), `laplaceRieszKernel` vanishes
identically. -/
@[simp, grind =]
lemma laplaceRieszKernel_neg_nat (a : ℝ) (n : ℕ) (x : ℝ) :
    laplaceRieszKernel a (-(n : ℂ)) x = 0 :=
  laplaceRieszKernel_of_Gamma_eq_zero a (Complex.Gamma_neg_nat_eq_zero n) x

/-- For $s \ne 1$, `laplaceRieszKernel` at $(a, s, x)$ equals
$(\max(x, 0))^{s - 1} / \Gamma(s) \cdot e^{-a x}$ for all $x \in \mathbb{R}$. -/
lemma laplaceRieszKernel_eq_max {a : ℝ} {s : ℂ} (hs : s ≠ 1) (x : ℝ) :
    laplaceRieszKernel a s x =
      ((max x 0 : ℝ) : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x)) := by
  by_cases hx : 0 < x
  · rw [laplaceRieszKernel_of_pos a s hx, max_eq_left hx.le]
  · rw [laplaceRieszKernel_of_nonpos a s (not_lt.mp hx), max_eq_right (not_lt.mp hx),
      Complex.ofReal_zero, Complex.zero_cpow (sub_ne_zero.mpr hs), zero_div, zero_mul]

/-- For $\mathrm{Re}(s) > 1$, `laplaceRieszKernel` is continuous on all of $\mathbb{R}$. -/
theorem continuous_laplaceRieszKernel {a : ℝ} {s : ℂ} (hs : 1 < s.re) :
    Continuous (laplaceRieszKernel a s) := by
  have hs1 : 0 < (s - 1).re := by
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    exact hs
  have hs_ne : s ≠ 1 := fun h ↦ by
    rw [h, Complex.one_re] at hs
    exact lt_irrefl 1 hs
  rw [funext (laplaceRieszKernel_eq_max hs_ne)]
  refine Continuous.mul ?_ (by fun_prop)
  refine Continuous.div_const ?_ _
  exact (Complex.continuous_ofReal_cpow_const hs1).comp (continuous_id.max continuous_const)

/-- Multiplying `laplaceRieszKernel` by $e^{-b x}$ shifts the real damping parameter from $a$ to
$a + b$. -/
lemma laplaceRieszKernel_mul_exp_neg_mul (a b : ℝ) (s : ℂ) (x : ℝ) :
    laplaceRieszKernel a s x * Complex.exp (-(Complex.ofReal b * x)) =
      laplaceRieszKernel (a + b) s x := by
  by_cases hx : 0 < x
  · rw [laplaceRieszKernel_of_pos a s hx, laplaceRieszKernel_of_pos (a + b) s hx,
      mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [laplaceRieszKernel_of_nonpos a s (not_lt.mp hx),
      laplaceRieszKernel_of_nonpos (a + b) s (not_lt.mp hx), zero_mul]

/-- For $a > 0$ and $\mathrm{Re}(s) > 0$, `laplaceRieszKernel` is Bochner-integrable on
$\mathbb{R}$. -/
theorem integrable_laplaceRieszKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    Integrable (laplaceRieszKernel a s) := by
  rw [laplaceRieszKernel_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  have h := Complex.GammaIntegral_convergent hs
  rw [← mul_zero a, ← integrableOn_Ioi_comp_mul_left_iff _ _ ha] at h
  refine IntegrableOn.congr_fun
    (h.const_mul (1 / ((a : ℂ) ^ (s - 1) * Complex.Gamma s)))
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have ha_ne : (a : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le hx.le]
  calc
    1 / ((a : ℂ) ^ (s - 1) * Complex.Gamma s) *
        (Complex.exp (-((a : ℂ) * x)) * ((a : ℂ) ^ (s - 1) * (x : ℂ) ^ (s - 1))) =
      ((a : ℂ) ^ (s - 1) / (a : ℂ) ^ (s - 1)) *
        ((x : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x))) := by ring
    _ = (x : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x)) := by
      rw [div_self ha_ne, one_mul]

/-- For $a > 0$ and $\mathrm{Re}(s) > 0$, the integral of `laplaceRieszKernel` over $\mathbb{R}$
equals $1 / a^s$. -/
theorem integral_laplaceRieszKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, laplaceRieszKernel a s x) = 1 / (a : ℂ) ^ s := by
  rw [laplaceRieszKernel_eq_indicator, integral_indicator measurableSet_Ioi]
  have hcongr : (fun x : ℝ ↦
      (x : ℂ) ^ (s - 1) / Complex.Gamma s * Complex.exp (-((a : ℂ) * x))) =
      fun x : ℝ ↦ (1 / Complex.Gamma s) * ((x : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * x))) := by
    ext x
    ring
  rw [hcongr, integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs ha]
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have harg : (a : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le]
    exact Real.pi_pos.ne
  rw [one_div (a : ℂ), Complex.inv_cpow _ _ harg, ← one_div]
  field_simp

/-- For $a + b > 0$ and $\mathrm{Re}(s) > 0$, the Laplace integrand
$x \mapsto f_{a, s}(x) e^{-b x}$ is Bochner-integrable on $\mathbb{R}$. -/
theorem integrable_laplaceRieszKernel_mul_exp_neg_mul {a b : ℝ} (hab : 0 < a + b)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ ↦ laplaceRieszKernel a s x * Complex.exp (-(Complex.ofReal b * x))) := by
  simpa only [laplaceRieszKernel_mul_exp_neg_mul] using integrable_laplaceRieszKernel hab hs

/-- Real Laplace transform evaluation of `laplaceRieszKernel`: for $a + b > 0$ and
$\mathrm{Re}(s) > 0$, $\int_{\mathbb{R}} f_{a, s}(x) e^{-b x}\,dx = 1 / (a + b)^s$. -/
theorem integral_laplaceRieszKernel_mul_exp_neg_mul {a b : ℝ} (hab : 0 < a + b)
    {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, laplaceRieszKernel a s x * Complex.exp (-(Complex.ofReal b * x))) =
      1 / ((a + b : ℝ) : ℂ) ^ s := by
  simpa only [laplaceRieszKernel_mul_exp_neg_mul] using integral_laplaceRieszKernel hab hs

/-- Scalar multiplication identity connecting `laplaceRieszKernel` at shifted arguments:
for $x > 0$ and $\Gamma(s) \neq 0, \Gamma(s + z - 1) \neq 0$,
$\Gamma(s) (x^{z - 1} f_{a, s}(x)) = \Gamma(s + z - 1) f_{a, s + z - 1}(x)$. -/
lemma gamma_mul_cpow_smul_laplaceRieszKernel_on_Ioi (a : ℝ) {s : ℂ}
    (hs_gamma : Complex.Gamma s ≠ 0) (z : ℂ) {x : ℝ} (hx : 0 < x)
    (hG : Complex.Gamma (s + z - 1) ≠ 0) :
    Complex.Gamma s * ((x : ℂ) ^ (z - 1) • laplaceRieszKernel a s x) =
      Complex.Gamma (s + z - 1) * laplaceRieszKernel a (s + z - 1) x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [laplaceRieszKernel_of_pos a s hx, laplaceRieszKernel_of_pos a (s + z - 1) hx, smul_eq_mul]
  have hpow : (x : ℂ) ^ (z - 1) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ ((s + z - 1) - 1) := by
    rw [← Complex.cpow_add _ _ hx0]
    congr 1
    ring
  calc
    Complex.Gamma s *
        ((x : ℂ) ^ (z - 1) * ((x : ℂ) ^ (s - 1) / Complex.Gamma s *
          Complex.exp (-((a : ℂ) * x)))) =
      ((x : ℂ) ^ (z - 1) * (x : ℂ) ^ (s - 1)) * (Complex.Gamma s / Complex.Gamma s) *
        Complex.exp (-((a : ℂ) * x)) := by ring
    _ = (x : ℂ) ^ ((s + z - 1) - 1) * Complex.exp (-((a : ℂ) * x)) := by
        rw [hpow, div_self hs_gamma, mul_one]
    _ = Complex.Gamma (s + z - 1) *
        ((x : ℂ) ^ ((s + z - 1) - 1) / Complex.Gamma (s + z - 1) *
          Complex.exp (-((a : ℂ) * x))) := by
        field_simp

/-- For $a > 0$ and $\mathrm{Re}(s + z) > 1$, the Mellin transform of `laplaceRieszKernel`
converges (`MellinConvergent`) at $z$. -/
theorem mellinConvergent_laplaceRieszKernel {a : ℝ} (ha : 0 < a) {s z : ℂ}
    (hsz : 1 < (s + z).re) :
    MellinConvergent (laplaceRieszKernel a s) z := by
  by_cases hs_gamma : Complex.Gamma s = 0
  · simp [MellinConvergent, laplaceRieszKernel_of_Gamma_eq_zero a hs_gamma]
  · have hre : 0 < (s + z - 1).re := by
      rw [Complex.sub_re, Complex.one_re, sub_pos]
      exact hsz
    have hG : Complex.Gamma (s + z - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
    have hint := ((integrable_laplaceRieszKernel ha hre).integrableOn (s := Ioi 0)).const_mul
      ((Complex.Gamma s)⁻¹ * Complex.Gamma (s + z - 1))
    refine IntegrableOn.congr_fun hint (fun x hx ↦ ?_) measurableSet_Ioi
    rw [mul_assoc, ← gamma_mul_cpow_smul_laplaceRieszKernel_on_Ioi a hs_gamma z hx hG,
      inv_mul_cancel_left₀ hs_gamma]

/-- Mellin transform evaluation of `laplaceRieszKernel`: for $a > 0$, $\Gamma(s) \neq 0$, and
$\mathrm{Re}(s + z) > 1$,
$\mathcal{M}(f_{a, s})(z) = \frac{\Gamma(s + z - 1)}{\Gamma(s)\,a^{s + z - 1}}$. -/
theorem mellin_laplaceRieszKernel {a : ℝ} (ha : 0 < a) {s z : ℂ}
    (hs_gamma : Complex.Gamma s ≠ 0) (hsz : 1 < (s + z).re) :
    mellin (laplaceRieszKernel a s) z =
      (Complex.Gamma (s + z - 1) / Complex.Gamma s) / (a : ℂ) ^ (s + z - 1) := by
  have hre : 0 < (s + z - 1).re := by
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    exact hsz
  have hG : Complex.Gamma (s + z - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  apply mul_left_cancel₀ hs_gamma
  change Complex.Gamma s * ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (z - 1) • laplaceRieszKernel a s x = _
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi
    (fun x hx ↦ gamma_mul_cpow_smul_laplaceRieszKernel_on_Ioi a hs_gamma z hx hG),
    integral_const_mul]
  have hsupp : (∫ x : ℝ in Ioi 0, laplaceRieszKernel a (s + z - 1) x) =
      ∫ x : ℝ, laplaceRieszKernel a (s + z - 1) x := by
    conv_rhs =>
      rw [laplaceRieszKernel_eq_indicator, integral_indicator measurableSet_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      laplaceRieszKernel_of_pos a (s + z - 1) hx
  rw [hsupp, integral_laplaceRieszKernel ha hre]
  field_simp

example : laplaceRieszKernel 1 1 1 ≠ 0 := by
  rw [laplaceRieszKernel_of_pos 1 1 one_pos]
  simp [Complex.Gamma_one, Complex.exp_ne_zero]

example : (∫ x : ℝ, laplaceRieszKernel 2 2 x) = (1 / 4 : ℂ) := by
  rw [integral_laplaceRieszKernel two_pos (by norm_num : (0 : ℝ) < (2 : ℂ).re)]
  norm_num

example : verticalLineIntegral 0
    (fun z : ℂ ↦ if z.im ∈ Ioc (0 : ℝ) 1 then (1 : ℂ) else 0) =
      1 / (2 * (Real.pi : ℂ)) := by
  rw [verticalLineIntegral_def]
  have h : (fun y : ℝ ↦
      if (↑(0 : ℝ) + (y : ℂ) * Complex.I).im ∈ Ioc (0 : ℝ) 1 then (1 : ℂ) else 0) =
        Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
    ext y
    simp [Set.indicator_apply]
  rw [h, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc_of_le zero_le_one]
  simp

end VerticalLineAndLaplaceRieszKernel
