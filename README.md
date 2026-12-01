# `galactic-lattices-rank4`

**A Structural Guide and `rank⁴` Exponent Compression for Galactic Quantum Algorithms on Module Lattices**

- **Author:** Aleksey Komissarov (Neapolis University, Pafos, Cyprus — `a.komissarov@nup.ac.cy`)
- **Paper (PDF, 6 pages):** [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) ([LaTeX source](paper/galactic_lattices_rank4.tex))
- **Upstream Base:** [`anthropics/formal-math/tree/main/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices) (commit `487d559`, `leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)

---

## Summary of Results

In `PaperDefs/P01/Cases.lean` of `anthropics/formal-math/lattices`, the headline theorems `ModuleSISTheorem` (line 461) and `ModuleLWETheorem` (line 495) state quantum word-RAM running times of:

$$2^{c \cdot \mathrm{rank}^8 \lfloor \log_2 n \rfloor^2}.$$

This repository provides a concise 6-page mathematical guide to the 540-page proof together with machine-checked Lean 4 proofs establishing a three-tier compression of the $\mathrm{rank}^8$ exponent:

1. **Exact `rank⁴` Headline `Module-LWE` Theorem (`overlay/`, Lean 4.34.1 over upstream `CryptoDefs` & `PaperDefs`):**
   Tracing the proof to `proof/QL/Minimal/ToldDegree.lean:50` (`levelAll_shape_le`), the `rank^8 * (lg n)^2` coupling arises solely from applying `s^2 * a + s^4 ≤ 2 * s^4 * a` prior to squaring inside `levelAll_pow_le`. Keeping the Cauchy–Schwarz separation `(s^2 * a + s^4)^2 ≤ 2 * (s^4 * a^2 + s^8)` on the **identical** quantum program source proves:
   - **`QL.Minimal.moduleLWE_rank4 : QL.Minimal.ModuleLWETheorem_rank4`** — identical character-for-character to `QL.Minimal.ModuleLWETheorem` in `PaperDefs/P01/Cases.lean`, with `time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2)` replaced by **`time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2)`**.
   - **`QL.Minimal.moduleLWE_separated` & `QL.Minimal.moduleSIS_separated`** — uniform running time `2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))` (lowering growing-rank complexity at `rank = Θ(√log n)` from `2^Θ(log^6 n)` to `2^Θ(log^4 n)`).
   - **`QL.Minimal.moduleSIS_rank4`** — running time `2 ^ (c * columns ^ 4 * n.log2 ^ 2)` for all powers of two `n ≥ 32` with `columns ^ 2 ≤ n.log2`.

2. **Reduced `GL_k` Positive-Root Compression (`standalone/AlgebraicSupplement.lean`):**
   On reduced Young diagrams (`ν_δ = 0`, `Boot/Slack.lean:274`), Weyl's dimension formula multiplies over the `δ(δ - 1)/2` positive roots of `GL_δ` rather than the `δ^2` box bound `(2D + 1)^(δ^2)` (`Approx/Output.lean:110`), reducing the leading squared Schur–Weyl exponent factor by `(2δ / (δ - 1))^2` (**`16×` at `δ = 2`, `9×` at `δ = 3`, `64/9 ≈ 7.11×` at `δ = 4`, and `774.3×` combined at `δ = 4, L = 30`**).

3. **The `k = 3` vs. `k = 4` Grassmannian Plücker Boundary (`standalone/AlgebraicSupplement.lean`):**
   We isolate the residual additive `+ O(rank^8)` term in `QL/P01/Boot/Slack.lean:164` (`small_le`, Lemma 16.7), prove that the Plücker defect vanishes identically on `Λ²(R³)` (`u₁ ∧ u₂ = c₁₂ • ω`, so `rank = 3` has zero quadratic Plücker relations), and contrast it with the symplectic obstruction on `Λ²(ℤ⁴)`.

---

## Repository Layout & Verification

| Path | Description |
| :--- | :--- |
| [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) | 6-page structural guide and technical note (with LaTeX source) |
| [`overlay/PaperDefs/P01/Rank4Compression.lean`](overlay/PaperDefs/P01/Rank4Compression.lean) | Trusted statement definitions importing `PaperDefs.P01.Cases` alone |
| [`overlay/proof/QL/Minimal/Rank4Compression.lean`](overlay/proof/QL/Minimal/Rank4Compression.lean) | Proofs of the four compressed theorems in `Lean 4.34.1` |
| [`overlay/Challenge/Rank4Compression.lean`](overlay/Challenge/Rank4Compression.lean), [`overlay/Solution/Rank4Compression.lean`](overlay/Solution/Rank4Compression.lean) | `Comparator` challenge–solution pair & [`comparator-rank4.json`](overlay/comparator-rank4.json) |
| [`standalone/AlgebraicSupplement.lean`](standalone/AlgebraicSupplement.lean) | Zero-dependency Lean 4 file verifying HN uniqueness, Weyl root bounds, and Plücker theorems in `< 1s` |
| [`logs/print_axioms_rank4.log`](logs/print_axioms_rank4.log) | Output of `lake env lean scripts/PrintRank4Axioms.lean` (`[propext, Classical.choice, Quot.sound]`) |

### 1. Instant Standalone Check (`< 1` second, no Mathlib download required)

```bash
lean standalone/AlgebraicSupplement.lean
```

### 2. Full Check Over `anthropics/formal-math/lattices` (`Lean 4.34.1`)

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

## Disclosure & License

Mathematical exploration, Lean 4 formalization, and manuscript drafting were carried out by the author in collaboration with *Gemini 4 Carbon*, with all formal proofs verified by the Lean 4 kernel. Code is released under the [Apache-2.0 License](LICENSE).
