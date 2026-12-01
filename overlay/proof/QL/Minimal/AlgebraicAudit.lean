/-
Copyright (c) 2026 Aleksey Komissarov. Released under Apache 2.0 license.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Weyl.Dim

/-! # Representation-Theoretic & Exterior-Algebraic Audit Theorems (`Tier 2` and `Tier 3`)

Machine-checked directly in the upstream `lattices/` Mathlib environment (`Lean 4.34.1`):
1. **Upstream Schur–Weyl `dimV` Positive-Root Compression (`QL.dimV` on `QL.Shape δ`):**
   Proves directly on Paper 1's `dimV (ν : Shape δ)` that for any shape with `ν.cols ≤ 2 * D`,
   `dimV ν ≤ (2 * D + 1) ^ (δ * (δ - 1) / 2)`, so `(dimV ν)^4 ≤ (2 * D + 1)^(2^2)` at `δ = 2`
   and `(dimV ν)^3 ≤ (2 * D + 1)^(3^2)` at `δ = 3` (contrasting with the `(2 * D + 1)^(δ^2)` relaxation
   used in `Data/Flag.lean:143` and `Lemmas/Descent/Messages.lean:81`).
2. **Rank-3 vs. Rank-4 Exterior Coordinate Syzygies over Arbitrary Commutative Rings, Domains, and Fields:**
   Modeled in explicit Hodge/Plücker coordinates (`R × R × R` for `Λ²(R³)` and `Blade4 R` for `Λ²(R⁴)`):
   - Over *any* commutative ring `R` (`[CommRing R]`), `u₁ ∧ u₂ = c₁₂ • ω`, `u₁ ∧ ω = u₂ ∧ ω = 0`,
     every kernel vector `x` (`x ∧ ω = 0`) satisfies `c₁₂ • x = x₁ • u₁ + x₂ • u₂` (`rank3_scaled_blade_and_kernel_span`),
     and when `c₁₂ = 0`, `ω = (c₂₃, c₃₁, 0)` factors directly over `R` as `(-c₃₁, c₂₃, 0) ∧ (0, 0, 1)`
     (`rank3_c12_zero_unscaled_blade`).
   - Over *any* integral domain `R` (`[CommRing R] [IsDomain R]`), `ker(· ∧ ω)` is `R`-saturated
     (`r ≠ 0 → r • x ∈ ker → x ∈ ker`) and, whenever `c₁₂ ≠ 0`, `u₁, u₂` are `R`-linearly independent
     (`rank3_kernel_saturated_and_indep`). Over any field `K` (`[Field K]`, e.g., `Frac(R)`), whenever `c₁₂ ≠ 0`,
     `ω` factors directly as `(c₁₂⁻¹ • u₁) ∧ u₂` (`rank3_field_unscaled_blade`).
   - Over *any* nontrivial commutative ring `R` (`[CommRing R] [Nontrivial R]`), every pure 2-blade `x ∧ y` in `Blade4 R`
     annihilates the Klein–Plücker quadric `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0` (`rank4_pure_blade_plucker_zero`),
     whereas `e₁ ∧ e₂ + e₃ ∧ e₄` has Plücker value `1 ≠ 0` and is non-decomposable (`rank4_symplectic_not_decomposable`).
-/

namespace QL.Audit

/-! ## 1. Schur–Weyl `dimV` Positive-Root Bound on Paper 1's `Shape δ` (`Tier 2`) -/

/-- Direct bound on Paper 1's Schur–Weyl dimension `QL.dimV`: for `ν : Shape δ` with `ν.cols ≤ 2 * D`,
`dimV ν ≤ (2 * D + 1) ^ (δ * (δ - 1) / 2)` (whereas `Messages.lean:81` relaxes the exponent to `δ ^ 2`). -/
theorem weyl_dimV_root_bound {δ D : ℕ} (ν : Shape δ) (hcol : ν.cols ≤ 2 * D) :
    dimV ν ≤ (2 * D + 1) ^ (δ * (δ - 1) / 2) := by
  calc dimV ν ≤ (1 + ν.cols) ^ (δ * (δ - 1) / 2) := QL.dimV_le ν
    _ ≤ (2 * D + 1) ^ (δ * (δ - 1) / 2) := Nat.pow_le_pow_left (by omega) _

/-- At rank `δ = 2`, `(dimV ν) ^ 4 ≤ (2 * D + 1) ^ (2 ^ 2)`: the exponent of `2 * D + 1` in `dimV` is `1` vs `4`
(a `4×` reduction in `log dimV`, hence `16×` in `(log dimV)²`). -/
theorem weyl_dimV_rank2_fourth_power {D : ℕ} (ν : Shape 2) (hcol : ν.cols ≤ 2 * D) :
    dimV ν ≤ 2 * D + 1 ∧ (dimV ν) ^ 4 ≤ (2 * D + 1) ^ (2 ^ 2) := by
  have h1 : dimV ν ≤ (2 * D + 1) ^ 1 := weyl_dimV_root_bound ν hcol
  rw [pow_one] at h1
  exact ⟨h1, Nat.pow_le_pow_left h1 4⟩

/-- At rank `δ = 3`, `(dimV ν) ^ 3 ≤ (2 * D + 1) ^ (3 ^ 2)`: the exponent of `2 * D + 1` in `dimV` is `3` vs `9`
(a `3×` reduction in `log dimV`, hence `9×` in `(log dimV)²`). -/
theorem weyl_dimV_rank3_cube {D : ℕ} (ν : Shape 3) (hcol : ν.cols ≤ 2 * D) :
    dimV ν ≤ (2 * D + 1) ^ 3 ∧ (dimV ν) ^ 3 ≤ (2 * D + 1) ^ (3 ^ 2) := by
  have h3 : dimV ν ≤ (2 * D + 1) ^ 3 := weyl_dimV_root_bound ν hcol
  refine ⟨h3, ?_⟩
  calc (dimV ν) ^ 3 ≤ ((2 * D + 1) ^ 3) ^ 3 := Nat.pow_le_pow_left h3 3
    _ = (2 * D + 1) ^ (3 ^ 2) := by norm_num [← pow_mul]

/-! ## 2. Rank-3 vs Rank-4 Plücker Dichotomy over Arbitrary Commutative Rings & Domains (`Tier 3`) -/

section CommRingPlucker

variable {R : Type*} [CommRing R]

/-- Exterior product `u ∧ v ∈ Λ²(R³)` in Hodge coordinates `(e₂∧e₃, e₃∧e₁, e₁∧e₂)`. -/
def wedge3 (u v : R × R × R) : R × R × R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- Top exterior pairing `x ∧ ω ∈ Λ³(R³) ≅ R`. -/
def wedge3Top (x ω : R × R × R) : R :=
  x.1 * ω.1 + x.2.1 * ω.2.1 + x.2.2 * ω.2.2

/-- Over ANY commutative ring `R`, every `ω = (c₂₃, c₃₁, c₁₂) ∈ Λ²(R³)` satisfies the `c₁₂`-scaled blade
decomposition `u₁ ∧ u₂ = c₁₂ • ω`, kernel membership `u₁ ∧ ω = u₂ ∧ ω = 0`, and the exact `c₁₂`-scaled
kernel-spanning syzygy `x ∧ ω = 0 → c₁₂ • x = x₁ • u₁ + x₂ • u₂`. -/
theorem rank3_scaled_blade_and_kernel_span (c23 c31 c12 : R) :
    let ω : R × R × R := (c23, c31, c12)
    let u1 : R × R × R := (c12, 0, -c23)
    let u2 : R × R × R := (0, c12, -c31)
    wedge3 u1 u2 = (c12 * c23, c12 * c31, c12 * c12) ∧
      wedge3Top u1 ω = 0 ∧
      wedge3Top u2 ω = 0 ∧
      ∀ x : R × R × R, wedge3Top x ω = 0 →
        (c12 * x.1, c12 * x.2.1, c12 * x.2.2) =
          (x.1 * u1.1 + x.2.1 * u2.1, x.1 * u1.2.1 + x.2.1 * u2.2.1, x.1 * u1.2.2 + x.2.1 * u2.2.2) := by
  dsimp [wedge3, wedge3Top]
  refine ⟨?_, by ring, by ring, fun x hx => ?_⟩
  · exact Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp))
  · ext
    · simp [mul_comm]
    · simp [mul_comm]
    · dsimp
      linear_combination hx

/-- When `c₁₂ = 0`, `ω = (c₂₃, c₃₁, 0) ∈ Λ²(R³)` factors directly over ANY commutative ring `R`
as an unscaled pure 2-blade `(-c₃₁, c₂₃, 0) ∧ (0, 0, 1)`. -/
theorem rank3_c12_zero_unscaled_blade (c23 c31 : R) :
    wedge3 (-c31, c23, 0) (0, 0, 1) = (c23, c31, 0) := by
  dsimp [wedge3]
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- Over ANY integral domain `R` (`e.g. R = 𝒪_{2N} = ℤ[ζ_{2N}]`), the kernel `{x ∈ R³ | x ∧ ω = 0}` is
`R`-saturated (torsion-free quotient) AND for `c₁₂ ≠ 0`, `u₁` and `u₂` are `R`-linearly independent! -/
theorem rank3_kernel_saturated_and_indep [IsDomain R] (c23 c31 c12 : R) :
    let ω : R × R × R := (c23, c31, c12)
    let u1 : R × R × R := (c12, 0, -c23)
    let u2 : R × R × R := (0, c12, -c31)
    (∀ (r : R) (x : R × R × R), r ≠ 0 → wedge3Top (r * x.1, r * x.2.1, r * x.2.2) ω = 0 → wedge3Top x ω = 0) ∧
    (c12 ≠ 0 → ∀ a b : R,
      (a * u1.1 + b * u2.1, a * u1.2.1 + b * u2.2.1, a * u1.2.2 + b * u2.2.2) = (0, 0, 0) → a = 0 ∧ b = 0) := by
  dsimp [wedge3Top]
  refine ⟨fun r x hr hrx => ?_, fun hc12 a b hab => ?_⟩
  · have h_fact : r * (x.1 * c23 + x.2.1 * c31 + x.2.2 * c12) = 0 := by linear_combination hrx
    exact (mul_eq_zero.1 h_fact).resolve_left hr
  · have h1 : a * c12 = 0 := by simpa using congrArg Prod.fst hab
    have h2 : b * c12 = 0 := by simpa using congrArg (fun p => p.2.1) hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right hc12, (mul_eq_zero.1 h2).resolve_right hc12⟩

/-- Over ANY field `K` (`e.g. K = Frac(R)` for an integral domain `R`), whenever `c₁₂ ≠ 0`,
`ω = (c₂₃, c₃₁, c₁₂)` factors directly as the unscaled 2-blade `(c₁₂⁻¹ • u₁) ∧ u₂`. -/
theorem rank3_field_unscaled_blade {K : Type*} [Field K] (c23 c31 c12 : K) (hc12 : c12 ≠ 0) :
    wedge3 (c12⁻¹ * c12, 0, c12⁻¹ * (-c23)) (0, c12, -c31) = (c23, c31, c12) := by
  dsimp [wedge3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [hc12]; ring
  · field_simp [hc12]; ring
  · field_simp [hc12]; ring

/-- Plücker coordinates on `Λ²(R⁴)` over an arbitrary commutative ring `R`. -/
structure Blade4 (R : Type*) where
  (p12 p13 p14 p23 p24 p34 : R)

def wedge4 (x1 x2 x3 x4 y1 y2 y3 y4 : R) : Blade4 R :=
  ⟨x1 * y2 - x2 * y1, x1 * y3 - x3 * y1, x1 * y4 - x4 * y1,
   x2 * y3 - x3 * y2, x2 * y4 - x4 * y2, x3 * y4 - x4 * y3⟩

def pluckerQuadric4 (ω : Blade4 R) : R :=
  ω.p12 * ω.p34 - ω.p13 * ω.p24 + ω.p14 * ω.p23

def symplecticForm4 : Blade4 R := ⟨1, 0, 0, 0, 0, 1⟩

/-- Over ANY commutative ring `R`, every pure 2-blade `x ∧ y ∈ Λ²(R⁴)` satisfies `pluckerQuadric4 (x ∧ y) = 0`. -/
theorem rank4_pure_blade_plucker_zero (x1 x2 x3 x4 y1 y2 y3 y4 : R) :
    pluckerQuadric4 (wedge4 x1 x2 x3 x4 y1 y2 y3 y4) = 0 := by
  dsimp [pluckerQuadric4, wedge4]
  ring

/-- Over ANY nontrivial commutative ring `R` (`1 ≠ 0`), `e₁ ∧ e₂ + e₃ ∧ e₄` has Plücker invariant `1 ≠ 0`
and is never equal to a pure 2-blade `x ∧ y`! -/
theorem rank4_symplectic_not_decomposable [Nontrivial R] :
    pluckerQuadric4 (symplecticForm4 (R := R)) = 1 ∧
    ∀ x1 x2 x3 x4 y1 y2 y3 y4 : R,
      wedge4 x1 x2 x3 x4 y1 y2 y3 y4 ≠ symplecticForm4 := by
  refine ⟨by simp [pluckerQuadric4, symplecticForm4], fun x1 x2 x3 x4 y1 y2 y3 y4 h => ?_⟩
  have hz := rank4_pure_blade_plucker_zero x1 x2 x3 x4 y1 y2 y3 y4
  rw [h] at hz
  simp [pluckerQuadric4, symplecticForm4] at hz

end CommRingPlucker

end QL.Audit
