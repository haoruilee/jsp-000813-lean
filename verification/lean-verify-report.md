# Pre-Submission `lean-verify` Report — JSP-000813 (Erdős Problem #980)

## Verdict

**Verification passed.**

At proof commit **`9723f98e8e60507174d9ca48965a80a00018b601`** (`https://github.com/haoruilee/jsp-000813-lean`, branch `main`), the Lean 4 (`v4.36.0`) formalization unconditionally proves **both** the general $k \ge 2$ theorem and the explicit $k = 2$ evaluation for **JSP-000813** ([Erdős Problem #980](https://www.erdosproblems.com/980)):
1. **General $k \ge 2$ theorem** (`Erdos980.erdos_980` / `JSP000813.exists_tendsto_residueSum_mul_log_div`, P. D. T. A. Elliott 1967/68, *Acta Arith.* 13, 131–149, `[El67b]`): for every integer $k \ge 2$, there exists $c_k \ge 2 / \varphi(k) > 0$ such that $\sum_{p < x,\, p \equiv 1 \pmod k} n_k(p) \sim c_k \frac{x}{\log x}$.
2. **Explicit $k = 2$ theorem** (`Erdos980.erdos_980.variants.erdos_two` / `JSP000813.tendsto_residueSum_two_mul_log_div`, P. Erdős 1961, *Mat. Lapok* 12, 10–17, `[Er61e]`; G. Martin and P. Pollack 2013, *J. London Math. Soc.* (2) 87, 22–42 / `arXiv:1112.1175`, Eq. (1.1), `[MaPo11]`): $\sum_{p < x,\, p \equiv 1 \pmod 2} n_2(p) \sim \left(\sum_{i=0}^\infty \frac{p_i}{2^{i+1}}\right) \frac{x}{\log x}$, where $p_0 = 2, p_1 = 3, p_2 = 5, \dots$ (`Nat.nth Nat.Prime i`).

All modules build cleanly from source (`lake exe cache get && lake build && lake build +verification.SemanticBridge`), pass `lake env lean --trust=0 -DwarningAsError=true` on all 8 `.lean` files, pass sequential `lake env leanchecker` kernel replay on all 7 declaration-bearing modules, pass `lake exe axioms --root JSP000813` (529 local declarations and 9,159 dependency modules audited with 0 duplicate declarations and 0 megatheorems), pass `lake exe module-system JSP000813` and `lake exe runLinter` across all 19 linters with 0 warnings, pass the official `skills/lean-verify/scripts/audit.py` preflight and target-scoped run from `TheJustinSunPrize/awards` (`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`) across all 12 primary and pure-`Mathlib` bridge targets, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: this report file is added in the documentation commit immediately following `9723f98e8e60507174d9ca48965a80a00018b601`; every proof and bridge file `JSP000813.lean`, `JSP000813/*.lean`, `verification/SemanticBridge.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remains bit-for-bit identical to proof commit `9723f98e8e60507174d9ca48965a80a00018b601`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000813` asks: *"What is the average least prescribed power nonresidue over prime moduli?"* and cites `[Er61e]` and `[El67b]`.
   - `Erdos980.leastNonresidue`, `Erdos980.residueSum`, `Erdos980.leastNonresidue_two_three`, `Erdos980.erdos_980`, and `Erdos980.erdos_980.variants.erdos_two` in `JSP000813/Defs.lean` and `JSP000813/Main.lean` match `FormalConjectures/ErdosProblems/980.lean` (`google-deepmind/formal-conjectures`) definitionally (`rfl`), machine-checked in `verification/SemanticBridge.lean` (`fc_leastNonresidue_two_three_defeq`, `fc_erdos_980_defeq`, `fc_erdos_980_two_defeq`) using pure `Mathlib` primitives only.
   - `verification/SemanticBridge.lean` further proves with pure `Mathlib` signatures that `Erdos980.erdos_980` and `Erdos980.erdos_980.variants.erdos_two` imply—with the exact same positive constants—the classical $p \le x$ sum asymptotics (`elliott_classical_primes_le`, `erdos_two_classical_odd_primes_le`) and the prime-modulus mean-value limits $\frac{1}{\pi(x; k, 1)} \sum_{p \le x,\, p \equiv 1 \pmod k} n_k(p) \to \mu_k = \varphi(k) c_k > 0$ (`elliott_average_over_prime_moduli`) and $\to \sum_{i=0}^\infty p_i / 2^{i+1}$ for $k = 2$ (`erdos_two_average_over_odd_primes`).
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `9723f98e8e60507174d9ca48965a80a00018b601`.
   - Clean build (`lake build && lake build +verification.SemanticBridge`) succeeded across all 14,903 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 8 `.lean` files (`JSP000813/Defs.lean`, `JSP000813/LargeTail.lean`, `JSP000813/MediumTailCore.lean`, `JSP000813/MediumTail.lean`, `JSP000813/TruncatedMain.lean`, `JSP000813/Main.lean`, `JSP000813.lean`, `verification/SemanticBridge.lean`).
   - Sequential `lake env leanchecker` kernel replay exited with code 0 on all 7 declaration-bearing modules (`JSP000813.Defs`, `JSP000813.LargeTail`, `JSP000813.MediumTailCore`, `JSP000813.MediumTail`, `JSP000813.TruncatedMain`, `JSP000813.Main`, `verification.SemanticBridge`).
   - `lake exe axioms --root JSP000813` audited all 7 local modules (529 declarations) and 9,159 dependency modules with 0 duplicate declarations, 0 megatheorems, and `axioms-used: ["propext","Classical.choice","Quot.sound"]`.
   - `lake exe module-system JSP000813` and `lake exe runLinter --no-build JSP000813.Defs JSP000813.LargeTail JSP000813.MediumTailCore JSP000813.MediumTail JSP000813.TruncatedMain JSP000813.Main` exited with code 0.
   - `skills/lean-verify/scripts/audit.py` (`TheJustinSunPrize/awards` commit `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`, `script_sha256 = 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256 = 50518f01e024b492dad16c3c338c1ec1ee6c36ead742cd0fffebc08d70321144`) passed `preflight` (`ready_for_target_checks = true`, `exit_code = 0`) and `run` across all 12 targets (`mechanical_status = "standard_axioms_only"`, `inputs_stable = true`, `exit_code = 0`).
3. **Does it fully solve the original problem?** **Yes.**
   - Covers every integer exponent $k \ge 2$ (`Erdos980.erdos_980`) with strict positivity $c_k \ge 2 / \varphi(k) > 0$, as well as Erdős's exact dyadic prime series for $k = 2$ (`Erdos980.erdos_980.variants.erdos_two`).
   - Non-emptiness of $\{n : \mathbb{N} \mid 0 < n \wedge \neg \exists x : \mathrm{ZMod}\ p,\, x^k = n\}$ and $2 \le n_k(p) < p$ are proved unconditionally for every prime $p \equiv 1 \pmod k$ ($k \ge 2$), ensuring `sInf ∅ = 0` never occurs on any summand.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Operational Notes

- **Static & statement review**: Completed against `JSP-000813` (`problems/catalog-0801-0900.md`), `[Er61e]`, `[Er65b]`, `[El67b]`, `[MaPo11]` (`arXiv:1112.1175`), and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/980.lean`).
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), clean `lake build`, `#guard_msgs in #print axioms`, `lake exe axioms --root JSP000813`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero & `leanchecker` kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed on all 8 `.lean` files, and sequential per-module `lake env leanchecker <Module>` passed on all 7 declaration-bearing modules. (Run `leanchecker` per module rather than prefix `leanchecker JSP000813`, which spawns 7 concurrent ~6.5 GiB processes; `JSP000813.lean` is a pure 6-line `public import` umbrella containing zero declarations.)
- **Cache provenance**: Upstream `.olean` caches for `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) come from Google DeepMind's official `FormalPapers` release cache, and all `JSP000813.*` and `verification.*` modules were compiled from clean source.

## Target & File Hashes (Commit `9723f98e8e60507174d9ca48965a80a00018b601`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `fcad01b9ddcac36d0b926770b2298be4e15cc10902cb9f91d3af391b5d535f90`
- `lake-manifest.json`: `b0015ef02f6c583f2ce4c380e13facc994af7ccd5ba140031ad9514012e8a624`
- `JSP000813.lean`: `e255f3803a0c5fd093b59280823a7b878440312bf48656eb34f7196b484575b1`
- `JSP000813/Defs.lean`: `37637a38aeb3c7b5c40bd1c7ec63adf0bfa2fbc4f72e030055560ca0575457f2`
- `JSP000813/LargeTail.lean`: `4ee9a1a7e84128953adb4e94601d1ff36a6e32edfc2751faf372ffd4aff5497a`
- `JSP000813/MediumTailCore.lean`: `d465466450482ba94eb8f94df1c0eaefc8a2eb7317ea6c87b0d14898a34583ca`
- `JSP000813/MediumTail.lean`: `701103b02490e4c2beb83225906d7d7b38df8d6f929a01adb40bf09230815d8b`
- `JSP000813/TruncatedMain.lean`: `11c70cba47e8b6757573c6bbbbdf1ce2f1c54f4d7157f13ca45174e2c5909207`
- `JSP000813/Main.lean`: `ec91f3b3d81670be73a1a1ccd73db6e4b9cc3a8f7caf0ba236d86f2c6fce698f`
- `verification/SemanticBridge.lean`: `c0292f2cc4c5e520e24988235eaa638064303007006c1838905a23061cda5438`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos980.erdos_980` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos980.erdos_980.variants.erdos_two` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos980.leastNonresidue_two_three` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813.exists_tendsto_residueSum_mul_log_div` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813.tendsto_residueSum_two_mul_log_div` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.fc_leastNonresidue_two_three_defeq` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.fc_erdos_980_defeq` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.fc_erdos_980_two_defeq` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.elliott_classical_primes_le` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.erdos_two_classical_odd_primes_le` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.elliott_average_over_prime_moduli` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000813Audit.erdos_two_average_over_odd_primes` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
