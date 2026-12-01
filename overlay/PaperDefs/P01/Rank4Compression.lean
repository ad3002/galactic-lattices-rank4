/-
Copyright (c) 2026 Aleksey Komissarov. Released under Apache 2.0 license.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases

/-! # Paper 1 (`Cases.lean`): `rank⁴` Exponent Compression for `Module-LWE` and `Module-SIS`

Trusted statement module (imports `PaperDefs.P01.Cases` alone, zero proof internals).
States the sharpened bilinear-separated and asymptotic `rank⁴` forms of `ModuleSISTheorem` and `ModuleLWETheorem`:

1. `ModuleLWETheorem_rank4`: identical character-for-character to `QL.ModuleLWETheorem` (`Cases.lean:495`),
   with `time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2)` compressed to `time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2)`.
2. `ModuleLWETheorem_separated`: uniform separated form `time := 2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`.
3. `ModuleSISTheorem_separated`: uniform separated form `time := 2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))`
   for all powers of two `n ≥ 32`.
4. `ModuleSISTheorem_rank4`: pure `time := 2 ^ (c * columns ^ 4 * n.log2 ^ 2)` form for all powers of two `n ≥ 32`
   with `columns ^ 2 ≤ n.log2` (in particular, eventually for every fixed shape as `n → ∞`).
-/

@[expose] public section

namespace QL.Minimal

open Crypto

/-- Exact `rank⁴` compression of `QL.Minimal.ModuleLWETheorem` (`PaperDefs/P01/Cases.lean:495`):
one quantum program, told `[n, rank, rank]`, solves search `moduleLWE` on all but a `2^(-n / (240 rank))`
fraction of square matrices in quantum time `2 ^ (c * rank ^ 4 * n.log2 ^ 2)` (compressed from `rank ^ 8`). -/
def ModuleLWETheorem_rank4 : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ (1 : ℕ),
    ∀ᶠ n : ℕ in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
      ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
        program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2 ^ (c * rank ^ 4 * n.log2 ^ 2))

/-- Uniform bilinear-separated `Module-LWE` theorem: time `2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8))`. -/
def ModuleLWETheorem_separated : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ (1 : ℕ),
    ∀ᶠ n : ℕ in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
      ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
        program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2 ^ (c * (rank ^ 4 * n.log2 ^ 2 + rank ^ 8)))

/-- Uniform bilinear-separated `Module-SIS` theorem (`Cases.lean:461`):
time `2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8))` for all powers of two `n ≥ 32`. -/
def ModuleSISTheorem_separated : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rows ≥ 1, ∀ columns > rows,
    ∀ n ≥ 32, n.isPowerOfTwo → ∀ q ≤ 2 ^ n, normBound n rows columns q < q →
      program.SolvesEveryInstance (moduleSIS n rows columns q (normBound n rows columns q))
        (told := [n, rows, columns]) (time := 2 ^ (c * (columns ^ 4 * n.log2 ^ 2 + columns ^ 8)))

/-- Pure `columns⁴` `Module-SIS` theorem throughout the regime `columns ^ 2 ≤ n.log2` (`n ≥ 32`). -/
def ModuleSISTheorem_rank4 : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rows ≥ 1, ∀ columns > rows,
    ∀ n ≥ 32, n.isPowerOfTwo → columns ^ 2 ≤ n.log2 → ∀ q ≤ 2 ^ n, normBound n rows columns q < q →
      program.SolvesEveryInstance (moduleSIS n rows columns q (normBound n rows columns q))
        (told := [n, rows, columns]) (time := 2 ^ (c * columns ^ 4 * n.log2 ^ 2))

end QL.Minimal
