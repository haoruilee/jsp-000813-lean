# Independent Multi-Kernel Verification Report — JSP-000813

## Summary

At immutable Proof Commit A **`9723f98e8e60507174d9ca48965a80a00018b601`** (`https://github.com/haoruilee/jsp-000813-lean`, release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000813-lean/releases/tag/v1.0.0-proof)), the exported transitive proof cone for `JSP000813.Main` was independently typechecked and accepted by **three distinct Lean 4 kernels** under the three standard Lean axioms `["propext", "Classical.choice", "Quot.sound"]` only:

1. **Lean 4 kernel (`leanprover/lean4:v4.36.0`)**: clean-source build + `lake env lean --trust=0 -DwarningAsError=true` + `lake exe axioms` + `skills/lean-verify/scripts/audit.py` (`exit 0`, `standard_axioms_only`).
2. **`con-ron --verified`** (independent formally verified Rust kernel bundled with Lean `v4.36.0` and used as Palomar Registry's mandatory second kernel): **`con-ron: accepted 133127 declarations (--verified)`** (`exit 0`, `83.5s`).
3. **`nanoda_bin 0.4.17`** (independent Rust kernel with `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`): **`Checked 136513 declarations with no typechecker errors, 1 pretty printer errors: [`** (`exit 0`, `520.5s`).

*(Note: this report is committed on `main` after Proof Commit A `9723f98e8e60507174d9ca48965a80a00018b601`; zero proof, manifest, or build files have changed since `9723f98e8e60507174d9ca48965a80a00018b601`.)*

## Audited Target Declarations

- `Erdos980.erdos_980`
- `Erdos980.erdos_980.variants.erdos_two`
- `Erdos980.leastNonresidue_two_three`
- `JSP000813.exists_tendsto_residueSum_mul_log_div`
- `JSP000813.tendsto_residueSum_two_mul_log_div`

## Export Provenance & Reproduction Commands

- **Proof Commit A**: `9723f98e8e60507174d9ca48965a80a00018b601`
- **Export command**: `lake env leanexport JSP000813.Main -- Erdos980.erdos_980 Erdos980.erdos_980.variants.erdos_two Erdos980.leastNonresidue_two_three JSP000813.exists_tendsto_residueSum_mul_log_div JSP000813.tendsto_residueSum_two_mul_log_div > /tmp/JSP-000813.ndjson`
- **Export size**: `1467.4 MiB`
- **Export SHA-256**: `78e242fd984eb6317f3b1cb436d7bb42f78378c1a8b702f8833b9cc68be962a2`
- **Verification date**: `2026-12-18` (UTC)

### `con-ron --verified`
```bash
con-ron --verified --jobs=8 /tmp/JSP-000813.ndjson
```
Output (`exit 0`, `83.5s`):
```text
con-ron: accepted 133127 declarations (--verified)

con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
```

### `nanoda_bin 0.4.17`
```bash
nanoda_bin nanoda_config.json
```
(`permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`)

Output (`exit 0`, `520.5s`):
```text
Checked 136513 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```
