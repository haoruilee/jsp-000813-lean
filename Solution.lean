module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import verification.SemanticBridge

/-!
# Proved Solution for JSP-000813 (Erdős Problem #980)

Delegates directly to the verified pure-Mathlib semantic bridge in `verification/SemanticBridge.lean`.
-/

@[expose] public section

open Asymptotics Finset Filter Real
open scoped Topology

namespace JSP000813Palomar

theorem fc_leastNonresidue_two_three :
    sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} = 2 :=
  JSP000813Audit.fc_leastNonresidue_two_three_defeq

theorem fc_erdos_980 :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ c > (0 : ℝ),
        (fun x : ℝ ↦
          ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1),
            ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ))
          ~[atTop] fun x ↦ c * x / Real.log x :=
  JSP000813Audit.fc_erdos_980_defeq

theorem fc_erdos_980_two :
    (fun x : ℝ ↦
      ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ))
      ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x :=
  JSP000813Audit.fc_erdos_980_two_defeq

theorem elliott_classical_primes_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ))
        ~[atTop] fun x ↦ c * x / Real.log x :=
  JSP000813Audit.elliott_classical_primes_le k hk

theorem erdos_two_classical_odd_primes_le :
    (fun x : ℝ ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ))
      ~[atTop]
      fun x ↦ (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1)) * x / Real.log x :=
  JSP000813Audit.erdos_two_classical_odd_primes_le

theorem elliott_average_over_prime_moduli (k : ℕ) (hk : 2 ≤ k) :
    ∃ μ > (0 : ℝ),
      Tendsto (fun x : ℝ ↦
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1),
          ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ k = (n : ZMod p)} : ℕ) : ℝ)) /
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % k = 1)).card : ℝ))
        atTop (𝓝 μ) :=
  JSP000813Audit.elliott_average_over_prime_moduli k hk

theorem erdos_two_average_over_odd_primes :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1),
        ((sInf {n : ℕ | 0 < n ∧ ¬ ∃ z : ZMod p, z ^ 2 = (n : ZMod p)} : ℕ) : ℝ)) /
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 2 = 1)).card : ℝ))
      atTop (𝓝 (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ (i + 1))) :=
  JSP000813Audit.erdos_two_average_over_odd_primes

end JSP000813Palomar
