# `galactic-lattices-rank4`

**Formal Complexity Audit and `rank⁴` Upper-Bound Compression of Galactic Quantum Module-Lattice Algorithms**

- **Author:** Aleksey Komissarov (Neapolis University, Pafos, Cyprus — `a.komissarov@nup.ac.cy`)
- **Paper (PDF, 6 pages):** [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) ([LaTeX source](paper/galactic_lattices_rank4.tex))
- **Upstream Base:** [`anthropics/formal-math/tree/main/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices) (commit `487d559`, `leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)

---

## Overview

Kernel verification guarantees that a formal proof establishes its stated theorem, but it does not guarantee that the complexity bounds extracted along the proof are tight. In `PaperDefs/P01/Cases.lean` of `anthropics/formal-math/lattices`, the headline theorems `ModuleSISTheorem` (line 461) and `ModuleLWETheorem` (line 495) state quantum word-RAM running-time upper bounds of:

$$2^{c \cdot \mathrm{rank}^8 \lfloor \log_2 n \rfloor^2}.$$

This repository provides a concise 6-page complexity audit and architectural distillation of the 540-page, 160,666-line Lean 4 formalization together with 12 machine-checked theorems compiled directly in the upstream `lattices/` Mathlib workspace (`0` custom axioms):

1. **Tier 1 — End-to-End `rank⁸ → rank⁴` Upper-Bound Compression (`overlay/proof/QL/Minimal/Rank4Compression.lean`):**
   Without modifying the underlying quantum programs (`Machine.Source`), we trace the `rank⁸ · (lg n)²` coupling to a single monomial relaxation `s² a + s⁴ ≤ 2 s⁴ a` in `proof/QL/Minimal/ToldDegree.lean:50` (`levelAll_shape_le`) applied prior to squaring in `levelAll_pow_le`. Keeping `Y := s² a + s⁴` and applying Cauchy–Schwarz `(s² a + s⁴)² ≤ 2 (s⁴ a² + s⁸)` establishes five sharpened upper-bound theorems over `PaperDefs.P01.Cases`:
   - **`QL.Minimal.moduleLWE_rank4 : QL.Minimal.ModuleLWETheorem_rank4`** — identical character-for-character to `QL.Minimal.ModuleLWETheorem` (`Cases.lean:495`), with `time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2)` replaced verbatim by **`time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2)`**.
   - **`QL.Minimal.moduleLWE_from_threshold : QL.Minimal.ModuleLWETheorem_from_threshold`** — eliminates the eventual filter `∀ᶠ n` and proves uniform applicability for every `rank ≥ 1` and every power-of-two degree above the explicit closed-form threshold **`n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14))`** (`2^240` at `rank = 2`, distinct from the specialized `2^29` family threshold of Section 12.5) within **`2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`** steps.
   - **`QL.Minimal.moduleLWE_separated : QL.Minimal.ModuleLWETheorem_separated`** — eventual filter form with upper bound `2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`.
   - **`QL.Minimal.moduleSIS_separated : QL.Minimal.ModuleSISTheorem_separated`** — uniform upper bound **`2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))`** for *all* shapes `1 ≤ rows < columns` and *all* powers of two `n ≥ 32`.
   - **`QL.Minimal.moduleSIS_rank4 : QL.Minimal.ModuleSISTheorem_rank4`** — pure `2 ^ (c * columns ^ 4 * n.log2 ^ 2)` upper bound whenever `columns ^ 2 ≤ n.log2`. For growing rank `k(n) = ⌊√log₂ n⌋`, this tightens the proven upper bound from **`2^{O(log⁶ n)}` to `2^{O(log⁴ n)}`** (upper bounds `O`, as no matching lower bounds are claimed).

2. **Tier 2 — Upstream Schur–Weyl `dimV` Envelope Audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`):**
   Although `proof/QL/P01/Weyl/Dim.lean:691` already proves `dimV ν ≤ (1 + ν.cols) ^ (δ * (δ - 1) / 2)` on Paper 1's `Shape δ`, downstream envelope lemmas (`Data/Flag.lean:143`, `Claims/Closing.lean:231`, `Messages.lean:81`) relax the positive-root exponent `δ(δ - 1)/2` to `δ²`. Directly on upstream `QL.dimV`, we verify `weyl_dimV_root_bound`, `weyl_dimV_rank2_fourth_power` (`(dimV ν)⁴ ≤ (2D + 1)⁴` at `δ = 2`), and `weyl_dimV_rank3_cube` (`(dimV ν)³ ≤ (2D + 1)⁹` at `δ = 3`), quantifying a `(2δ / (δ - 1))²` inflation in the normalized squared-dimension proxy (`16×` at `δ = 2`, `9×` at `δ = 3`, `64/9 ≈ 7.11×` at `δ = 4`).

3. **Tier 3 — Origin of `+O(rank⁸)` & Polymorphic Plücker Audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`):**
   We locate the additive `+O(rank⁸)` term in Lemma 16.7 (`Boot/Slack.lean:164`, `small_le`) and formalize over arbitrary Mathlib commutative rings and integral domains (`[CommRing R]`, `[IsDomain R]`, `[Nontrivial R]`):
   - `rank3_scaled_blade_and_kernel_span` & `rank3_kernel_saturated_and_indep`: the `c₁₂`-scaled blade identity `u₁ ∧ u₂ = c₁₂ • ω`, scaled spanning `c₁₂ • x = x₁ • u₁ + x₂ • u₂`, and `R`-saturation of `ker(· ∧ ω) ⊂ R³` over any integral domain (distinguishing scaled ring decompositions over `𝒪` from unscaled blades over `Frac(𝒪)`).
   - `rank4_pure_blade_plucker_zero` & `rank4_symplectic_not_decomposable`: vanishing of the Klein–Plücker quadric on every pure blade in `Λ²(R⁴)` vs. non-decomposability of `e₁ ∧ e₂ + e₃ ∧ e₄` over any nontrivial commutative ring.

---

## Repository Layout & Verification

| Path | Description |
| :--- | :--- |
| [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) | 6-page complexity audit and structural guide ([LaTeX source](paper/galactic_lattices_rank4.tex)) |
| [`overlay/PaperDefs/P01/Rank4Compression.lean`](overlay/PaperDefs/P01/Rank4Compression.lean) | Trusted statement definitions of the five `rank⁴` theorems (including explicit closed-form threshold) |
| [`overlay/proof/QL/Minimal/Rank4Compression.lean`](overlay/proof/QL/Minimal/Rank4Compression.lean) | End-to-end proofs of all five Tier-1 word-RAM upper-bound theorems (`Lean 4.34.1`) |
| [`overlay/proof/QL/Minimal/AlgebraicAudit.lean`](overlay/proof/QL/Minimal/AlgebraicAudit.lean) | Tier-2 proofs on upstream `QL.dimV` and Tier-3 Plücker theorems over arbitrary `[CommRing R]` / `[IsDomain R]` |
| [`overlay/Challenge/Rank4Compression.lean`](overlay/Challenge/Rank4Compression.lean), [`overlay/Solution/Rank4Compression.lean`](overlay/Solution/Rank4Compression.lean) | `Comparator` challenge–solution pair & [`comparator-rank4.json`](overlay/comparator-rank4.json) |
| [`standalone/AlgebraicSupplement.lean`](standalone/AlgebraicSupplement.lean) | Zero-import integer companion (discrete slope combinatorics & normalized proxy ratios, `< 1s` check) |
| [`logs/print_axioms_rank4.log`](logs/print_axioms_rank4.log) | Output of `lake env lean scripts/PrintRank4Axioms.lean` (`12` upstream theorems, standard axioms only) |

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
