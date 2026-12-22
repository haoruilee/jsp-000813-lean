module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Advertised Statements for JSP-000813 (Erdős Problem #980)

Pure-Mathlib statement surface for Palomar / Comparator verification of:
1. `JSP000813Palomar.fc_leastNonresidue_two_three` — small-value non-vacuity check `n_2(3) = 2`.
2. `JSP000813Palomar.fc_erdos_980` — Elliott (1967) general theorem for all `k ≥ 2` (`p < x`, `p ≡ 1 (mod k)`),
   matching `FormalConjectures/ErdosProblems/980.lean`.
3. `JSP000813Palomar.fc_erdos_980_two` — Erdős (1961) explicit constant for `k = 2` (`p < x` odd primes).
4. `JSP000813Palomar.elliott_classical_primes_le` — classical `p ≤ x` form for all `k ≥ 2`.
5. `JSP000813Palomar.erdos_two_classical_odd_primes_le` — classical `p ≤ x` form for `k = 2`.
6. `JSP000813Palomar.elliott_average_over_prime_moduli` — mean-value form over primes `p ≤ x`, `p ≡ 1 (mod k)`.
7. `JSP000813Palomar.erdos_two_average_over_odd_primes` — explicit `k = 2` mean-value form.
-/

@[expose] public section

open Asymptotics Finset Filter Real
open scoped Topology

namespace JSP000813Palomar

theorem fc_leastNonresidue_two_three :
    sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} = 2 := by
  sorry

theorem fc_erdos_980 :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ c > (0 : ℝ),
        (fun x : ℝ ↦
          ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1),
            ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ))
          ~[atTop] fun x ↦ c * x / Real.log x := by
  sorry

theorem fc_erdos_980_two :
    (fun x : ℝ ↦
      ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ))
      ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x := by
  sorry

theorem elliott_classical_primes_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ))
        ~[atTop] fun x ↦ c * x / Real.log x := by
  sorry

theorem erdos_two_classical_odd_primes_le :
    (fun x : ℝ ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ))
      ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x := by
  sorry

theorem elliott_average_over_prime_moduli (k : ℕ) (hk : 2 ≤ k) :
    ∃ μ > (0 : ℝ),
      Tendsto (fun x : ℝ ↦
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ)) /
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)).card : ℝ))
        atTop (𝓝 μ) := by
  sorry

theorem erdos_two_average_over_odd_primes :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ)) /
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1)).card : ℝ))
      atTop (𝓝 (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1))) := by
  sorry

end JSP000813Palomar
