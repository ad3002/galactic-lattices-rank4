# `galactic-lattices-rank4`

**An Intuitive Guide, Formal Complexity Audit, and `rank⁴` Upper-Bound Compression for Galactic Quantum Module-Lattice Algorithms**

- **Author:** Aleksey Komissarov (Neapolis University, Pafos, Cyprus — `a.komissarov@nup.ac.cy`)
- **Paper (PDF, 9 pages):** [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) ([LaTeX source](paper/galactic_lattices_rank4.tex))
- **Upstream Base:** [`anthropics/formal-math/tree/main/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices) (commit `487d559`, `leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)

---

## Overview

Kernel verification guarantees that a formal proof establishes its stated theorem, but it makes neither a 540-page proof accessible to human readers nor the complexity bounds extracted along the proof automatically tight.

This repository accompanies our 9-page paper providing **both**:
1. **A Self-Contained Intuitive Guide to the 540-Page Proof (Section 2 of the paper):** Plain-English geometric and algorithmic explanations of all five stages of the quantum reduction—coherent real–dyadic norm halving, multi-copy subgroup state conversion across normal dyadic layers of the non-abelian sign-isometry group `Γ`, the recursive BDD–Gaussian uncomputation seesaw (`(m^{O(1)})^{O(log m)} = 2^{O(log² m)}`), canonical Harder–Narasimhan filtration coupled with rank-2 metric deformation (Lemma 22.9) and cyclotomic tower descent, and the Schur–Weyl tensor-power telescope (`signal ∝ η D` vs. `blur ∝ (log N + k² log D)²`)—together with a NIST FIPS 203 parameter comparison (`ML-KEM-512` `(η₁, η₂) = (3, 2)`, `2²⁴⁰` general threshold vs. `2²⁹` specialized threshold vs. `n = 256`, showing why standardized parameter sets lie many orders of magnitude outside the theorem hypotheses).
2. **A Machine-Checked Complexity Audit in `Lean 4.34.1` (`13` upstream theorems, `0` custom axioms):** Auditing the 160,666-line formal proof graph in `anthropics/formal-math/lattices`, we tighten the headline `2^{c · rank⁸ ⌊log₂ n⌋²}` running-time (step) upper bounds (`PaperDefs/P01/Cases.lean`, lines 461 & 495) on the **unchanged** quantum programs:
   - **Tier 1 — End-to-End `rank⁸ → rank⁴` Running-Time Upper-Bound Compression (`overlay/proof/QL/Minimal/Rank4Compression.lean`):**
     Eliminating the monomial relaxation `s² a + s⁴ ≤ 2 s⁴ a` in `proof/QL/Minimal/ToldDegree.lean:50` (`levelAll_shape_le`) prior to squaring in `levelAll_pow_le` proves five sharpened running-time (step) upper-bound theorems over `PaperDefs.P01.Cases`:
     - **`QL.Minimal.moduleLWE_rank4 : QL.Minimal.ModuleLWETheorem_rank4`** — identical character-for-character to `QL.Minimal.ModuleLWETheorem` (`Cases.lean:495`), with `time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2)` replaced verbatim by **`time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2)`**.
     - **`QL.Minimal.moduleLWE_from_threshold : QL.Minimal.ModuleLWETheorem_from_threshold`** — eliminates the eventual filter `∀ᶠ n` and proves uniform applicability for every `rank ≥ 1` and every power-of-two degree above the explicit closed-form threshold **`n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14))`** within **`2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`** steps.
     - **`QL.Minimal.moduleLWE_separated : QL.Minimal.ModuleLWETheorem_separated`** — filter form with step upper bound `2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`.
     - **`QL.Minimal.moduleSIS_separated : QL.Minimal.ModuleSISTheorem_separated`** — uniform step upper bound **`2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))`** for *all* shapes `1 ≤ rows < columns` and *all* powers of two `n ≥ 32`.
     - **`QL.Minimal.moduleSIS_rank4 : QL.Minimal.ModuleSISTheorem_rank4`** — pure `2 ^ (c * columns ^ 4 * n.log2 ^ 2)` step upper bound whenever `columns ^ 2 ≤ n.log2`. For growing rank `k(n) = ⌊√log₂ n⌋`, this lowers the proven upper bound from **`2^{O(log⁶ n)}` to `2^{O(log⁴ n)}`** (upper bounds `O`, as no matching lower bounds are claimed).
   - **Tier 2 — Upstream Schur–Weyl `dimV` Envelope Audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`):**
     Directly on Paper 1's `QL.dimV (ν : Shape δ)` (`Weyl/Dim.lean:691`), we verify `weyl_dimV_root_bound`, `weyl_dimV_rank2_fourth_power`, and `weyl_dimV_rank3_cube`, showing where downstream envelope lemmas (`Data/Flag.lean:143`, `Claims/Closing.lean:231`, `Messages.lean:81`) relax the upper-triangle root count `δ(δ - 1)/2` to `δ²` and inflate normalized `(log dimV)²` proxies by `(2δ / (δ - 1))²` (`16×` at `δ = 2`, `9×` at `δ = 3`, `64/9 ≈ 7.11×` at `δ = 4`).
   - **Tier 3 — Origin of `+O(rank⁸)` & Independent Polymorphic Plücker Audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`):**
     We locate the additive `+O(rank⁸)` term inside the current formalization in Lemma 16.7 (`Boot/Slack.lean:164`, `small_le`), and independently formalize over arbitrary Mathlib commutative rings and integral domains (`[CommRing R]`, `[IsDomain R]`, `[Nontrivial R]`):
     - `rank3_scaled_blade_and_kernel_span`, `rank3_c12_zero_unscaled_blade`, & `rank3_kernel_saturated_and_indep`: the `c₁₂`-scaled blade identity `u₁ ∧ u₂ = c₁₂ • ω`, the unscaled blade decomposition when `c₁₂ = 0`, `R`-saturation of `ker(· ∧ ω) ⊂ R³` over any integral domain, and `(c₁₂⁻¹ u₁) ∧ u₂` over `Frac(R)` when `c₁₂ ≠ 0`.
     - `rank4_pure_blade_plucker_zero` & `rank4_symplectic_not_decomposable`: vanishing of the Klein–Plücker quadric on every pure blade in `Λ²(R⁴)` vs. non-decomposability of `e₁ ∧ e₂ + e₃ ∧ e₄` over any nontrivial commutative ring (motivating Open Question 4).

---

## Repository Layout & Verification

| Path | Description |
| :--- | :--- |
| [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) | 9-page intuitive guide, complexity audit, and technical note ([LaTeX source](paper/galactic_lattices_rank4.tex)) |
| [`overlay/PaperDefs/P01/Rank4Compression.lean`](overlay/PaperDefs/P01/Rank4Compression.lean) | Trusted statement definitions of the five `rank⁴` theorems (including explicit closed-form threshold) |
| [`overlay/proof/QL/Minimal/Rank4Compression.lean`](overlay/proof/QL/Minimal/Rank4Compression.lean) | End-to-end proofs of all five Tier-1 word-RAM step upper-bound theorems (`Lean 4.34.1`) |
| [`overlay/proof/QL/Minimal/AlgebraicAudit.lean`](overlay/proof/QL/Minimal/AlgebraicAudit.lean) | Tier-2 proofs on upstream `QL.dimV` and Tier-3 Plücker theorems over arbitrary `[CommRing R]` / `[IsDomain R]` |
| [`overlay/Challenge/Rank4Compression.lean`](overlay/Challenge/Rank4Compression.lean), [`overlay/Solution/Rank4Compression.lean`](overlay/Solution/Rank4Compression.lean) | `Comparator` challenge–solution pair & [`comparator-rank4.json`](overlay/comparator-rank4.json) |
| [`standalone/AlgebraicSupplement.lean`](standalone/AlgebraicSupplement.lean) | Zero-import integer companion (discrete slope combinatorics & normalized proxy ratios, `< 1s` check) |
| [`logs/print_axioms_rank4.log`](logs/print_axioms_rank4.log) | Output of `lake env lean scripts/PrintRank4Axioms.lean` (`13` upstream theorems, standard axioms only) |

### 1. Full Verification Over `anthropics/formal-math/lattices` (`Lean 4.34.1`)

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

Every theorem depends solely on `[propext, Classical.choice, Quot.sound]`.

### 2. Optional Zero-Dependency Arithmetic Companion (`< 1` second, no Mathlib download)

```bash
lean standalone/AlgebraicSupplement.lean
```

## Disclosure & License

In accordance with COPE and IACR authorship policies, the author discloses that mathematical audit, Lean 4 formalization, and manuscript drafting were carried out in close collaboration with *Gemini 4 Carbon*, with all formal proofs independently verified by the Lean 4 kernel. Code is released under the [Apache-2.0 License](LICENSE).
