/-
Copyright (c) 2026 Aleksey Komissarov. Released under Apache 2.0 license.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases

/-! # Paper 1 (`Cases.lean`): `rank⁴` Upper-Bound Compression for `Module-LWE` and `Module-SIS`

Trusted statement module (imports `PaperDefs.P01.Cases` alone, zero proof internals).
States five sharpened upper-bound theorems in the upstream quantum word-RAM model:

1. `ModuleLWETheorem_rank4`: identical character-for-character to `QL.Minimal.ModuleLWETheorem` (`Cases.lean:495`),
   with `time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2)` replaced by `time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2)`.
2. `ModuleLWETheorem_separated`: filter form with `time := 2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`.
3. `ModuleLWETheorem_from_threshold`: explicit closed-form quantitative threshold
   `n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14))` (without an abstract `∀ᶠ n` filter or existential threshold).
4. `ModuleSISTheorem_separated`: uniform separated form `time := 2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))`
   for ALL shapes `1 ≤ rows < columns` and ALL powers of two `n ≥ 32`.
5. `ModuleSISTheorem_rank4`: pure `time := 2 ^ (c * columns ^ 4 * n.log2 ^ 2)` form for all powers of two `n ≥ 32`
   satisfying `columns ^ 2 ≤ n.log2`.
-/

@[expose] public section

namespace QL.Minimal

open Crypto

/-- Exact `rank⁴` upper-bound compression of `QL.Minimal.ModuleLWETheorem` (`PaperDefs/P01/Cases.lean:495`):
identical statement with `rank ^ 8 * n.log2 ^ 2` replaced verbatim by `rank ^ 4 * n.log2 ^ 2`. -/
def ModuleLWETheorem_rank4 : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ (1 : ℕ),
    ∀ᶠ n : ℕ in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
      ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
        program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2))

/-- Bilinear-separated `Module-LWE` upper bound (`∀ᶠ n` form):
`time := 2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`. -/
def ModuleLWETheorem_separated : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ (1 : ℕ),
    ∀ᶠ n : ℕ in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
      ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
        program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8)))

/-- Explicit-threshold `Module-LWE` upper bound (without `∀ᶠ n` filter):
holds uniformly for every `rank ≥ 1` and every power-of-two degree
`n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14))`. -/
def ModuleLWETheorem_from_threshold : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ (1 : ℕ),
    ∀ n ≥ 2 ^ (6 * rank * (2 * (6 * rank).log2 + 14)), n.isPowerOfTwo →
      ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
        ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
          program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
            (time := 2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8)))

/-- Uniform bilinear-separated `Module-SIS` upper bound (`Cases.lean:461`):
`time := 2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))` for all `1 ≤ rows < columns` and powers of two `n ≥ 32`. -/
def ModuleSISTheorem_separated : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rows ≥ 1, ∀ columns > rows,
    ∀ n ≥ 32, n.isPowerOfTwo → ∀ q ≤ 2 ^ n, normBound n rows columns q < q →
      program.SolvesEveryInstance (moduleSIS n rows columns q (normBound n rows columns q))
        (told := [n, rows, columns]) (time := 2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8)))

/-- Pure `columns⁴` `Module-SIS` upper bound throughout the regime `columns ^ 2 ≤ n.log2` (`n ≥ 32`). -/
def ModuleSISTheorem_rank4 : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rows ≥ 1, ∀ columns > rows,
    ∀ n ≥ 32, n.isPowerOfTwo → columns ^ 2 ≤ n.log2 → ∀ q ≤ 2 ^ n, normBound n rows columns q < q →
      program.SolvesEveryInstance (moduleSIS n rows columns q (normBound n rows columns q))
        (told := [n, rows, columns]) (time := 2 ^ (c * columns ^ 4 * n.log2 ^ 2))

end QL.Minimal
