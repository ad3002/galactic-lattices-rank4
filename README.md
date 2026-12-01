# `galactic-lattices-rank4`

**An Intuitive Guide, Formal Complexity Audit, and `rank⁴` Upper-Bound Compression for Galactic Quantum Module-Lattice Algorithms**

- **Author:** Aleksey Komissarov (Neapolis University, Pafos, Cyprus — `a.komissarov@nup.ac.cy`)
- **Paper (PDF, 10 pages):** [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) ([LaTeX source](paper/galactic_lattices_rank4.tex))
- **Upstream Base:** [`anthropics/formal-math/tree/main/lattices`](https://github.com/anthropics/formal-math/tree/main/lattices) (commit `487d559`, `leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`)

---

## Methodology: Post-Verification Audit of Machine-Generated Proofs

Passing a proof assistant's kernel (`0` `sorry`, standard axioms) guarantees logical soundness (`Γ ⊢ φ`), yet at the scale of 100,000-line machine-generated proofs it leaves three post-verification gaps open: **specification drift** (exported types weaker than informal prose), **silent complexity slack** (coarse algebraic relaxations inside intermediate wrapper lemmas), and **structural opacity**.

This repository accompanies our 10-page paper applying a four-layer **post-verification audit** (Section 1, Table 1) to Anthropic's 540-page, 160,666-line `lattices` formalization:

1. **Human-Readable Five-Stage Structural Distillation (Section 2 of the paper):** Plain-English geometric and algorithmic explanations of all five stages of the quantum reduction—coherent real–dyadic norm halving, multi-copy subgroup state conversion across normal dyadic layers of the non-abelian sign-isometry group `Γ`, the recursive BDD–Gaussian uncomputation seesaw (`(m^{O(1)})^{O(log m)} = 2^{O(log² m)}`), canonical Harder–Narasimhan filtration coupled with rank-2 metric deformation (Lemma 22.9) and cyclotomic tower descent, and the Schur–Weyl tensor-power telescope (`signal ∝ η D` vs. `blur ∝ (log N + k² log D)²`)—together with a NIST FIPS 203 parameter comparison (`ML-KEM-512` `(η₁, η₂) = (3, 2)`, `2²⁴⁰` general threshold vs. `2²⁹` specialized threshold vs. `n = 256`, showing why standardized parameter sets lie many orders of magnitude outside the theorem hypotheses).
2. **Machine-Checked Complexity & Specification Audit in `Lean 4.34.1` (`14` upstream theorems, `0` custom axioms):** Auditing the formal proof DAG in `anthropics/formal-math/lattices`, we tighten the headline `2^{c · rank⁸ ⌊log₂ n⌋²}` running-time (step) upper bounds (`PaperDefs/P01/Cases.lean`, lines 461 & 495) on the **unchanged** quantum programs:
   - **Tier 1 — End-to-End `rank⁸ → rank⁴` Running-Time Upper-Bound Compression (`overlay/proof/QL/Minimal/Rank4Compression.lean`, `5` theorems):**
     Eliminating the monomial relaxation `s² a + s⁴ ≤ 2 s⁴ a` in `proof/QL/Minimal/ToldDegree.lean:50` (`levelAll_shape_le`) prior to squaring in `levelAll_pow_le` proves five sharpened running-time (step) upper-bound theorems over `PaperDefs.P01.Cases`:
     - **`QL.Minimal.moduleLWE_rank4 : QL.Minimal.ModuleLWETheorem_rank4`** — identical character-for-character to `QL.Minimal.ModuleLWETheorem` (`Cases.lean:495`), with `time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2)` replaced verbatim by **`time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2)`**.
     - **`QL.Minimal.moduleLWE_from_threshold : QL.Minimal.ModuleLWETheorem_from_threshold`** — eliminates the eventual filter `∀ᶠ n` under the identical noise (`noise ≥ 1`), modulus (`q ∈ [11 · rank · noise² · n, 2ⁿ]`), and matrix-fraction (`2^{-n/(240 · rank)}`) quantifiers, proving uniform applicability for every `rank ≥ 1` and every power-of-two degree **`n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14))`** within **`2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`** steps.
     - **`QL.Minimal.moduleLWE_separated : QL.Minimal.ModuleLWETheorem_separated`** — filter form with step upper bound `2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`.
     - **`QL.Minimal.moduleSIS_separated : QL.Minimal.ModuleSISTheorem_separated`** — uniform step upper bound **`2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))`** for *all* shapes `1 ≤ rows < columns` and *all* powers of two `n ≥ 32`.
     - **`QL.Minimal.moduleSIS_rank4 : QL.Minimal.ModuleSISTheorem_rank4`** — pure `2 ^ (c * columns ^ 4 * n.log2 ^ 2)` step upper bound whenever `columns ^ 2 ≤ n.log2`. For growing rank `k(n) = ⌊√log₂ n⌋`, this lowers the proven upper bound from **`2^{O(log⁶ n)}` to `2^{O(log⁴ n)}`** (upper bounds `O`, as no matching lower bounds are claimed).
   - **Tier 2 — Upstream Schur–Weyl `dimV` Envelope Audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`, `3` theorems):**
     Directly on Paper 1's `QL.dimV (ν : Shape δ)` (`Weyl/Dim.lean:691`), we verify `weyl_dimV_root_bound`, `weyl_dimV_rank2_fourth_power`, and `weyl_dimV_rank3_cube`, showing where downstream envelope lemmas (`Data/Flag.lean:143`, `Claims/Closing.lean:231`, `Messages.lean:81`) relax the upper-triangle root count `δ(δ - 1)/2` to `δ²` and inflate normalized `(log dimV)²` proxies by `(2δ / (δ - 1))²` (`16×` at `δ = 2`, `9×` at `δ = 3`, `64/9 ≈ 7.11×` at `δ = 4`).
   - **Tier 3 — Origin of `+O(rank⁸)` & Independent Coordinate Plücker Audit (`overlay/proof/QL/Minimal/AlgebraicAudit.lean`, `6` theorems):**
     We locate the additive `+O(rank⁸)` term inside the current formalization in Lemma 16.7 (`Boot/Slack.lean:164`, `small_le`), and independently formalize in explicit Hodge/Plücker coordinates (`R × R × R` and `Blade4 R`) over arbitrary Mathlib `[CommRing R]`, `[IsDomain R]`, `[Field K]`, and `[Nontrivial R]`:
     - `rank3_scaled_blade_and_kernel_span`, `rank3_c12_zero_unscaled_blade`, `rank3_kernel_saturated_and_indep`, & `rank3_field_unscaled_blade`: the `c₁₂`-scaled blade identity `u₁ ∧ u₂ = c₁₂ • ω`, the unscaled blade decomposition when `c₁₂ = 0`, `R`-saturation of `ker(· ∧ ω) ⊂ R³` over any integral domain, and the unscaled blade `(c₁₂⁻¹ • u₁) ∧ u₂ = ω` over any field `K` (such as `Frac(R)`) when `c₁₂ ≠ 0`.
     - `rank4_pure_blade_plucker_zero` & `rank4_symplectic_not_decomposable`: vanishing of the Klein–Plücker quadric on every pure blade in `Blade4 R` vs. non-decomposability of `e₁ ∧ e₂ + e₃ ∧ e₄` over any nontrivial commutative ring (motivating Open Question 4).

---

## Repository Layout & Verification Scope

| Path | Verified Scope |
| :--- | :--- |
| [`paper/galactic_lattices_rank4.pdf`](paper/galactic_lattices_rank4.pdf) | 10-page methodology, intuitive five-stage guide, and complexity audit ([LaTeX source](paper/galactic_lattices_rank4.tex)) |
| [`overlay/PaperDefs/P01/Rank4Compression.lean`](overlay/PaperDefs/P01/Rank4Compression.lean) | Trusted statement definitions of the `5` Tier-1 `rank⁴` theorems (importing `PaperDefs.P01.Cases` alone) |
| [`overlay/proof/QL/Minimal/Rank4Compression.lean`](overlay/proof/QL/Minimal/Rank4Compression.lean) | End-to-end word-RAM proofs of all `5` Tier-1 theorems (`Lean 4.34.1`) |
| [`overlay/proof/QL/Minimal/AlgebraicAudit.lean`](overlay/proof/QL/Minimal/AlgebraicAudit.lean) | `9` upstream Mathlib theorems: `3` on `QL.dimV` (Tier 2) + `6` coordinate Plücker theorems over `CommRing` / `IsDomain` / `Field` (Tier 3) |
| [`overlay/Challenge/Rank4Compression.lean`](overlay/Challenge/Rank4Compression.lean), [`overlay/Solution/Rank4Compression.lean`](overlay/Solution/Rank4Compression.lean) | `Comparator` pair ([`comparator-rank4.json`](overlay/comparator-rank4.json)) for the `5` Tier-1 `PaperDefs` theorems; `Solution` imports all `14` upstream theorems |
| [`logs/print_axioms_rank4.log`](logs/print_axioms_rank4.log), [`logs/print_axioms_standalone.log`](logs/print_axioms_standalone.log) | `#print axioms` logs for all `14` upstream theorems and all `14` standalone integer lemmas (standard axioms only) |
| [`standalone/AlgebraicSupplement.lean`](standalone/AlgebraicSupplement.lean) | Zero-import integer companion (`14` discrete slope & proxy lemmas, `< 1s` check without Mathlib) |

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

`Comparator` (`comparator-rank4.json`) checks the 5 Tier-1 `PaperDefs` theorems, while `Solution.Rank4Compression` + `scripts/PrintRank4Axioms.lean` compile and axiom-check all 14 upstream theorems (`[propext, Classical.choice, Quot.sound]`).

### 2. Optional Zero-Dependency Arithmetic Companion (`< 1` second, no Mathlib download)

```bash
lean standalone/AlgebraicSupplement.lean
```

## Disclosure & License

In accordance with COPE and IACR authorship policies, the author discloses that mathematical audit, Lean 4 formalization, and manuscript drafting were carried out in close collaboration with *Gemini 4 Carbon*, with all formal proofs independently verified by the Lean 4 kernel. Code is released under the [Apache-2.0 License](LICENSE).
