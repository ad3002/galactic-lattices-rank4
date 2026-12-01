# galactic-lattices-rank4

An Intuitive Guide, Formal Complexity Audit, and `rank⁴` Upper-Bound Compression for Galactic Quantum Module-Lattice Algorithms

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24704226.svg)](https://doi.org/10.5281/zenodo.24704226)

- Author: Aleksey Komissarov (Neapolis University, Pafos, Cyprus — `a.komissarov@nup.ac.cy`)
- Zenodo Record & DOI: [`10.5281/zenodo.24704226`](https://doi.org/10.5281/zenodo.24704226)
- Paper (PDF, 9 pages): [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) ([LaTeX source](paper/galactic_lattices_rank4.tex))
- Upstream Base: [`anthropics/formal-math/tree/main/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices) (commit `487d559`, `leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)

---

## Overview

Passing a proof assistant's kernel guarantees that a formal derivation follows logically from its foundational axioms, yet at the scale of hundred-thousand-line machine-generated proofs, logical verification and mathematical audit separate into distinct problems: exported formal types can carry implicit asymptotic filters, intermediate wrapper lemmas can introduce large polynomial slack into headline complexity exponents, and hundreds of thousands of tactic lines can obscure the underlying geometric argument.

This repository accompanies a 9-page paper carrying out both a structural distillation and a formal complexity audit of the 540-page, 160,666-line Lean 4 monograph *Galactic quasi-polynomial quantum algorithms for integral and module lattices*.

In Section 2 of the paper, we give a self-contained five-stage exposition of the quantum reduction—coherent real–dyadic norm halving, multi-copy subgroup state conversion across normal dyadic layers of the non-abelian sign-extended group `Γ`, reversible ancilla uncomputation via recursive bounded-distance decoding, canonical Harder–Narasimhan filtration coupled with rank-2 metric deformation (Lemma 22.9) and cyclotomic tower descent, and Schur–Weyl tensor amplification—alongside a comparison against standardized NIST FIPS 203 (`ML-KEM-512` `(η₁, η₂) = (3, 2)`) and `ML-DSA` parameters (`n = 256` vs. the `2²⁴⁰` general and `2²⁹` specialized degree thresholds).

In Sections 3–5 of the paper and the Lean 4.34.1 modules below, we audit the formal dependency graph of `anthropics/formal-math/lattices` without modifying the underlying quantum programs (`14` upstream theorems, `0` custom axioms):

1. End-to-end `rank⁸ → rank⁴` running-time upper-bound compression (`overlay/proof/QL/Minimal/Rank4Compression.lean`, `5` theorems). Eliminating the monomial relaxation `s² a + s⁴ ≤ 2 s⁴ a` in `proof/QL/Minimal/ToldDegree.lean:50` (`levelAll_shape_le`) prior to squaring in `levelAll_pow_le` establishes `QL.Minimal.moduleLWE_rank4` (identical character-for-character to `ModuleLWETheorem` in `Cases.lean:495`, with `rank⁸` replaced verbatim by `rank⁴`), `QL.Minimal.moduleLWE_from_threshold` (eliminating the eventual filter `∀ᶠ n` above the explicit closed-form degree threshold `n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14))` under the identical noise, modulus, and matrix-fraction quantifiers), `QL.Minimal.moduleLWE_separated`, `QL.Minimal.moduleSIS_separated` (uniform step upper bound `2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))` for all `1 ≤ rows < columns` and powers of two `n ≥ 32`), and `QL.Minimal.moduleSIS_rank4` (lowering the proven growing-rank upper bound at `k(n) = ⌊√log₂ n⌋` from `2^{O(log⁶ n)}` to `2^{O(log⁴ n)}`).
2. Upstream Schur–Weyl `dimV` envelope audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`, `3` theorems). Directly on Paper 1's `QL.dimV (ν : Shape δ)` (`Weyl/Dim.lean:691`), we verify `weyl_dimV_root_bound`, `weyl_dimV_rank2_fourth_power`, and `weyl_dimV_rank3_cube`, quantifying the `(2δ / (δ - 1))²` inflation introduced when downstream envelope lemmas (`Data/Flag.lean:143`, `Claims/Closing.lean:231`, `Messages.lean:81`) relax the positive-root exponent `δ(δ - 1)/2` to `δ²`.
3. Origin of `+O(rank⁸)` and coordinate Plücker audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`, `6` theorems). We locate the additive `+O(rank⁸)` term inside the current proof in the Cauchy–Binet partition bound of Lemma 16.7 (`Boot/Slack.lean:164`, `small_le`), and independently formalize in explicit Hodge/Plücker coordinates (`R × R × R` and `Blade4 R`) over arbitrary Mathlib `CommRing`, `IsDomain`, `Field`, and `Nontrivial` instances the `c₁₂`-scaled decomposition (`rank3_scaled_blade_and_kernel_span`), the `c₁₂ = 0` unscaled decomposition (`rank3_c12_zero_unscaled_blade`), domain saturation (`rank3_kernel_saturated_and_indep`), the `c₁₂ ≠ 0` field factorization (`rank3_field_unscaled_blade`), and the rank-4 Klein–Plücker obstruction (`rank4_pure_blade_plucker_zero`, `rank4_symplectic_not_decomposable`).

---

## Repository Layout and Verification Scope

| Path | Verified Scope |
| :--- | :--- |
| [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) | 9-page exposition and formal complexity audit ([LaTeX source](paper/galactic_lattices_rank4.tex)) |
| [`overlay/PaperDefs/P01/Rank4Compression.lean`](overlay/PaperDefs/P01/Rank4Compression.lean) | Trusted statement definitions of the `5` Tier-1 `rank⁴` theorems (importing `PaperDefs.P01.Cases` alone) |
| [`overlay/proof/QL/Minimal/Rank4Compression.lean`](overlay/proof/QL/Minimal/Rank4Compression.lean) | End-to-end word-RAM proofs of all `5` Tier-1 theorems (`Lean 4.34.1`) |
| [`overlay/proof/QL/Minimal/AlgebraicAudit.lean`](overlay/proof/QL/Minimal/AlgebraicAudit.lean) | `9` upstream Mathlib theorems: `3` on `QL.dimV` (Tier 2) + `6` coordinate Plücker theorems over `CommRing` / `IsDomain` / `Field` (Tier 3) |
| [`overlay/Challenge/Rank4Compression.lean`](overlay/Challenge/Rank4Compression.lean), [`overlay/Solution/Rank4Compression.lean`](overlay/Solution/Rank4Compression.lean) | `Comparator` pair ([`comparator-rank4.json`](overlay/comparator-rank4.json)) for the `5` Tier-1 `PaperDefs` theorems (dual-kernel replay in `Lean 4.34.1` and `nanoda 0.4.32`); `Solution` imports all `14` upstream theorems |
| [`logs/comparator_rank4.log`](logs/comparator_rank4.log), [`logs/print_axioms_rank4.log`](logs/print_axioms_rank4.log), [`logs/print_axioms_standalone.log`](logs/print_axioms_standalone.log) | Full `Comparator` + `nanoda` execution log (`Your solution is okay!`) and `#print axioms` logs for all `14` upstream theorems and `14` standalone integer lemmas |
| [`standalone/AlgebraicSupplement.lean`](standalone/AlgebraicSupplement.lean) | Zero-import integer companion (`14` discrete slope & proxy lemmas, `< 1s` check without Mathlib) |

### 1. Verification Over `anthropics/formal-math/lattices` (`Lean 4.34.1`)

```bash
git clone https://github.com/anthropics/formal-math.git
cd formal-math
git checkout 487d559
cp -r /path/to/galactic-lattices-rank4/overlay/* lattices/
cd lattices
lake exe cache get
lake build Challenge.Rank4Compression Solution.Rank4Compression
lake env lean scripts/PrintRank4Axioms.lean
```

`Comparator` (`comparator-rank4.json`) checks the 5 Tier-1 `PaperDefs` theorems, while `Solution.Rank4Compression` and `scripts/PrintRank4Axioms.lean` compile and axiom-check all 14 upstream theorems (`[propext, Classical.choice, Quot.sound]`).

### 2. Standalone Arithmetic Companion (`< 1` second, no Mathlib download)

```bash
lean standalone/AlgebraicSupplement.lean
```

## Disclosure and License

In accordance with COPE and IACR authorship policies, the author discloses that mathematical audit, Lean 4 formalization, and manuscript drafting were carried out in close collaboration with Gemini 4 Carbon, with all formal proofs independently verified by the Lean 4 kernel. Code is released under the [Apache-2.0 License](LICENSE).
