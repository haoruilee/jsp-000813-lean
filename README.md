# JSP-000813 · Average Least Prescribed Power Nonresidue Over Prime Moduli (Erdős Problem #980)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **JSP-000813**
([Erdős Problem #980](https://www.erdosproblems.com/980)), proving **both** Elliott's general
$k \ge 2$ theorem (`[El67b]`) and Erdős's explicit $k = 2$ theorem (`[Er61e]`, `[MaPo11]`):

1. **General $k \ge 2$ theorem (`Erdos980.erdos_980`)**:
   For every integer $k \ge 2$, there exists a constant $c_k > 0$ (with $c_k \ge 2 / \varphi(k)$)
   such that
   $$\sum_{\substack{p < x \\ p \equiv 1 \pmod k}} n_k(p) \sim c_k \frac{x}{\log x} \qquad (x \to \infty),$$
   where $n_k(p)$ is the least positive integer that is not a $k$-th power residue modulo $p$.

2. **Explicit $k = 2$ evaluation (`Erdos980.erdos_980.variants.erdos_two`)**:
   $$\sum_{\substack{p < x \\ p \equiv 1 \pmod 2}} n_2(p) \sim \left(\sum_{i=0}^\infty \frac{p_i}{2^{i+1}}\right) \frac{x}{\log x} \qquad (x \to \infty),$$
   where $p_0 = 2, p_1 = 3, p_2 = 5, \dots$ (`Nat.nth Nat.Prime i`) enumerates the prime numbers.

3. **Classical $p \le x$ and prime-modulus mean-value bridge (`verification/SemanticBridge.lean`)**:
   Establishes definitional equality (`rfl`) with `FormalConjectures/ErdosProblems/980.lean` using
   pure `Mathlib` constants only, and derives the classical $p \le x$ sum asymptotics as well as the
   prime-modulus mean-value limit
   $$\frac{1}{\pi(x; k, 1)} \sum_{\substack{p \le x \\ p \equiv 1 \pmod k}} n_k(p) \xrightarrow{x \to \infty} \varphi(k) c_k \qquad \left(\text{and } \xrightarrow{x \to \infty} \sum_{i=0}^\infty \frac{p_i}{2^{i+1}} \text{ for } k = 2\right).$$

All target and bridge theorems depend exclusively on the three standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero custom `axiom`
declarations, zero `@[megatheorem]` axioms, and zero `native_decide`.

## Proof Architecture

| Module | Role |
| --- | --- |
| `JSP000813/Defs.lean` | Problem specification (`Erdos980.leastNonresidue`, `Erdos980.residueSum`, `Erdos980.leastNonresidue_two_three`), primality of $n_k(p)$, divisor monotonicity $n_k(p) \le n_\ell(p)$ for $\ell \mid k$, and primitive order-$\ell$ Dirichlet characters modulo $p \equiv 1 \pmod \ell$. |
| `JSP000813/LargeTail.lean` | Large-nonresidue regime $n_\ell(p) > (\log x)^4$: combines Burgess's sub-quarter prime character bound $n_\ell(p) \le p^{26/100} + 1$, an elementary smooth-number count $\Psi(\lceil x \rceil^2, \lfloor(\log x)^4\rfloor) \ge x^{7/5}$, and the Montgomery–Vaughan multiplicative large sieve to show $\sum_{n_\ell(p) > (\log x)^4} n_\ell(p) = o(x / \log x)$. |
| `JSP000813/MediumTailCore.lean` | Core medium-window infrastructure: dyadic shell reduction, Siegel–Walfisz fourth-moment bound for $\ell = 2$, Kummer extension setup on $X^\ell - u$ over $\mathbb{Q}(\zeta_\ell)$, Phragmén–Lindelöf strip convexity, Stark real-zero exclusion, and Blaschke disk bounds. |
| `JSP000813/MediumTail.lean` | Medium-window regime $Y < n_\ell(p) \le (\log x)^4$: classical 3-4-1 zero-free region, Cesàro Perron contour shift, effective Kummer Siegel–Walfisz cancellation, and odd-prime fourth-moment amplification proving $\#\{p < x : p \equiv 1 \pmod \ell,\, n_\ell(p) > y\} \ll_\ell (\log y)^2 y^{-2} (x / \log x)$. |
| `JSP000813/TruncatedMain.lean` | Truncated main term $\sum_{p < x,\, p \equiv 1 \pmod k} \min(n_k(p), p_R) \sim c_{k, R} x / \log x$ ($c_{k, R} \ge 2 / \varphi(k)$) via Frobenius's polynomial complete-splitting density theorem on $(X^k - 1)\prod_{i < j}(X^k - p_i)$, plus explicit $c_{2, R} \to \sum_{i=0}^\infty p_i / 2^{i+1}$ via quadratic-character equidistribution. |
| `JSP000813/Main.lean` | Cauchy convergence $c_k = \lim_{R \to \infty} c_{k, R} \ge 2 / \varphi(k) > 0$ and synthesis proving `Erdos980.erdos_980` and `Erdos980.erdos_980.variants.erdos_two`. |
| `verification/SemanticBridge.lean` | Pure-`Mathlib` statement equivalence check against `FormalConjectures/ErdosProblems/980.lean`, classical $p \le x$ formulation, prime-modulus average formulation, and `#guard_msgs in #print axioms` verification. |

## Build & Verification

`lake exe cache get` invokes `FormalPapers`'s unified cache fetcher, hydrating prebuilt `.olean` caches for `mathlib`, `TauCeti`, and `FormalPapers` before compiling `JSP000813` from source:

```bash
lake exe cache get
lake build
lake build +verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000813/Defs.lean
lake env lean --trust=0 -DwarningAsError=true JSP000813/LargeTail.lean
lake env lean --trust=0 -DwarningAsError=true JSP000813/MediumTailCore.lean
lake env lean --trust=0 -DwarningAsError=true JSP000813/MediumTail.lean
lake env lean --trust=0 -DwarningAsError=true JSP000813/TruncatedMain.lean
lake env lean --trust=0 -DwarningAsError=true JSP000813/Main.lean
lake env lean --trust=0 -DwarningAsError=true JSP000813.lean
lake env lean --trust=0 -DwarningAsError=true verification/SemanticBridge.lean
lake exe axioms --root JSP000813
```

## Attribution & License

- **Formalization author**: `@haoruilee` ([`haoruilee/jsp-000813-lean`](https://github.com/haoruilee/jsp-000813-lean)), created with AI coding-agent assistance under human direction and verification.
- **Mathematical credit**: P. Erdős (`[Er61e]`, *Mat. Lapok* 12 (1961), 10–17; `[Er65b]`, 1965) and
  P. D. T. A. Elliott (`[El67b]`, *Acta Arith.* 13 (1967/68), 131–149); see also G. Martin and
  P. Pollack (`[MaPo11]`, *arXiv:1112.1175*).
- **Upstream library dependencies**: `google-deepmind/formal-papers`, `TauCetiProject/TauCeti`, and
  `leanprover-community/mathlib4` (all Apache-2.0); see `THIRD_PARTY.md`.
- **Formalization license**: Apache License 2.0 (`LICENSE`).
