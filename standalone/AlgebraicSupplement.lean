/-
  Copyright (c) 2026 Aleksey Komissarov.
  Released under the Apache 2.0 license.
  SPDX-License-Identifier: Apache-2.0

  Standalone Zero-Dependency Arithmetic Companion (`Lean 4`, 0 external imports):
  `lean standalone/AlgebraicSupplement.lean` (0 sorryAx, 0 external imports)

  Scope Note (Exact Type-to-Claim Mapping):
  This standalone file requires NO Mathlib download and checks ONLY the elementary
  integer / natural-number combinatorics underlying the complexity audit.
  For the full upstream `lattices/` + Mathlib formalization (`Lean 4.34.1`), see:
  - `overlay/proof/QL/Minimal/Rank4Compression.lean`: end-to-end quantum word-RAM upper bounds
    (`moduleLWE_rank4`, `moduleLWE_separated`, `moduleLWE_from_threshold`, `moduleSIS_separated`,
    `moduleSIS_rank4`) over `CryptoDefs` / `PaperDefs`.
  - `overlay/proof/QL/Minimal/AlgebraicAudit.lean`: direct Schur–Weyl dimension bounds on
    Paper 1's `QL.dimV (ν : Shape δ)` (`weyl_dimV_root_bound`, `weyl_dimV_rank2_fourth_power`,
    `weyl_dimV_rank3_cube`) and exterior-blade / Plücker syzygies over arbitrary commutative rings
    and integral domains (`[CommRing R]`, `[IsDomain R]`, `[Nontrivial R]`).

  Contents of this zero-import integer companion:
  1. `hn_maximal_slope_sum_lock` & `hn_strict_rank_ceiling`:
     Discrete arithmetic slope-uniqueness consequences from assumed integer rank modularity
     (`r_sum + r_inter = r₁ + r₂`) and degree supermodularity (`d₁ + d₂ ≤ d_sum + d_inter`).
  2. `hn_concave_polygon_strict_vertex` & `rank2_unique_dense_line`:
     Discrete affine-shift invariance of strict concave vertices (`2 p_curr > p_prev + p_next`)
     and integer sum exclusion (`2 d₁ > d_M ∧ d₁ + d₂ ≤ d_M → 2 d₂ < d_M`).
  3. `tensor_signal_beats_blur`:
     Elementary natural-number amplification inequality `(B + 1) * η > B` for `η ≥ 1`
     (illustrating only the arithmetic margin discussed in Open Question 4).
  4. `bilinear_exponent_separation` & `asymptotic_pure_k4_regime`:
     `(k^2 L + k^4)^2 ≤ 2 k^4 L^2 + 2 k^8` and `≤ 4 k^4 L^2` for all `L ≥ k^2`
     (and normalized exponent-proxy ratio `> 108×` at `k = 4, L = 30`).
  5. `reduced_weyl_root_strictly_beats_box` & `exact_weyl_compression_factors`:
     Arithmetic inequalities comparing `|Φ⁺(GL_k)| = k(k - 1)/2` against `k^2`
     (normalized proxy ratios `16×` at `k = 2`, `9×` at `k = 3`, `64/9×` at `k = 4`,
     and `> 774×` combined proxy ratio at `k = 4, L = 30`).
  6. `rank3_universal_2blade_decomposition`, `rank4_pure_blade_plucker_zero`, `rank4_symplectic_not_decomposable`:
     Coordinate exterior-product identities over `Int` (generalized to arbitrary `[CommRing R]`
     and `[IsDomain R]` in `overlay/proof/QL/Minimal/AlgebraicAudit.lean`).
-/

namespace GalacticLatticesSupplement

-- ============================================================================
-- 1. Harder–Narasimhan Canonical Uniqueness & Rank-2 Shadow Elimination
-- ============================================================================

def NonEmptyUnstableModuleWitness : Prop :=
  ∃ (r_star d_star r_M d_M : Int),
    r_star = 1 ∧ d_star = 3 ∧ r_M = 2 ∧ d_M = 4 ∧ r_star * d_M < d_star * r_M

theorem domain_nonempty : NonEmptyUnstableModuleWitness :=
  ⟨1, 3, 2, 4, rfl, rfl, rfl, rfl, by decide⟩

theorem hn_maximal_slope_sum_lock
    (r_star d_star r₁ d₁ r₂ d₂ r_sum d_sum r_inter d_inter : Int)
    (hr_pos : 0 < r_star)
    (h_max₁ : r_star * d₁ = d_star * r₁)
    (h_max₂ : r_star * d₂ = d_star * r₂)
    (h_ceil_inter : r_star * d_inter ≤ d_star * r_inter)
    (h_ceil_sum : r_star * d_sum ≤ d_star * r_sum)
    (h_rank_mod : r_sum + r_inter = r₁ + r₂)
    (h_deg_supermod : d₁ + d₂ ≤ d_sum + d_inter) :
    r_star * d_sum = d_star * r_sum := by
  have h_mul : r_star * (d₁ + d₂) ≤ r_star * (d_sum + d_inter) :=
    Int.mul_le_mul_of_nonneg_left h_deg_supermod (Int.le_of_lt hr_pos)
  have h_lhs : r_star * (d₁ + d₂) = d_star * (r_sum + r_inter) := by
    calc
      r_star * (d₁ + d₂) = r_star * d₁ + r_star * d₂ := Int.mul_add r_star d₁ d₂
      _ = d_star * r₁ + d_star * r₂ := by rw [h_max₁, h_max₂]
      _ = d_star * (r₁ + r₂) := (Int.mul_add d_star r₁ r₂).symm
      _ = d_star * (r_sum + r_inter) := by rw [← h_rank_mod]
  have h_expand_r : d_star * (r_sum + r_inter) = d_star * r_sum + d_star * r_inter :=
    Int.mul_add d_star r_sum r_inter
  have h_expand_d : r_star * (d_sum + d_inter) = r_star * d_sum + r_star * d_inter :=
    Int.mul_add r_star d_sum d_inter
  omega

theorem hn_strict_rank_ceiling
    (r_star d_star r_max d_max r₂ d₂ r_sum d_sum r_inter d_inter : Int)
    (hr_pos : 0 < r_star)
    (h_max₁ : r_star * d_max = d_star * r_max)
    (h_max₂ : r_star * d₂ = d_star * r₂)
    (h_ceil_inter : r_star * d_inter ≤ d_star * r_inter)
    (h_strict_above : r_max < r_sum → r_star * d_sum < d_star * r_sum)
    (h_ceil_sum : r_star * d_sum ≤ d_star * r_sum)
    (h_rank_mod : r_sum + r_inter = r_max + r₂)
    (h_deg_supermod : d_max + d₂ ≤ d_sum + d_inter) :
    r_sum ≤ r_max := by
  have h_eq := hn_maximal_slope_sum_lock
    r_star d_star r_max d_max r₂ d₂ r_sum d_sum r_inter d_inter
    hr_pos h_max₁ h_max₂ h_ceil_inter h_ceil_sum h_rank_mod h_deg_supermod
  omega

theorem hn_concave_polygon_strict_vertex
    (p_prev p_curr p_next c r_prev : Int)
    (h_drop : p_curr - p_prev > p_next - p_curr) :
    2 * p_curr > p_prev + p_next ∧
      2 * (p_curr + c * (r_prev + 1)) >
        (p_prev + c * r_prev) + (p_next + c * (r_prev + 2)) := by
  constructor
  · omega
  · have h_lin : c * r_prev + c * (r_prev + 2) = 2 * (c * (r_prev + 1)) := by
      calc
        c * r_prev + c * (r_prev + 2) = c * (r_prev + (r_prev + 2)) := (Int.mul_add c _ _).symm
        _ = c * (2 * (r_prev + 1)) := by
          have h_idx : r_prev + (r_prev + 2) = 2 * (r_prev + 1) := by omega
          rw [h_idx]
        _ = 2 * (c * (r_prev + 1)) := by rw [← Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]
    omega

theorem rank2_unique_dense_line
    (d_M d₁ d₂ : Int)
    (h_dense₁ : 2 * d₁ > d_M)
    (h_indep_hadamard : d₁ + d₂ ≤ d_M) :
    2 * d₂ < d_M := by
  omega

theorem tensor_signal_beats_blur
    (η B : Nat) (hη : 1 ≤ η) :
    (B + 1) * η > B := by
  have h1 : (B + 1) * 1 ≤ (B + 1) * η := Nat.mul_le_mul_left (B + 1) hη
  omega

-- ============================================================================
-- 2. Bilinear Separation & Reduced `GL_k` Positive-Root Compression
-- ============================================================================

theorem sq_add_le_two_sq_add_two_sq (A B : Int) :
    (A + B) * (A + B) ≤ 2 * (A * A) + 2 * (B * B) := by
  have h_nonneg : 0 ≤ (A - B) * (A - B) := by
    by_cases h : 0 ≤ A - B
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(A - B) := by omega
      have heq : (-(A - B)) * (-(A - B)) = (A - B) * (A - B) := by
        rw [Int.neg_mul_neg]
      rw [← heq]
      exact Int.mul_nonneg hn hn
  have h_id : 2 * (A * A) + 2 * (B * B) - (A + B) * (A + B) = (A - B) * (A - B) := by
    have c1 : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by
      simp [Int.add_mul, Int.mul_add]
      omega
    have c2 : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by
      simp [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      omega
    rw [c1, c2, Int.mul_comm B A]
    omega
  omega

theorem bilinear_exponent_separation (k L : Int) :
    let k2 := k * k
    let k4 := k2 * k2
    let k8 := k4 * k4
    (k2 * L + k4) * (k2 * L + k4) ≤ 2 * (k4 * (L * L)) + 2 * k8 := by
  dsimp
  have h_cs := sq_add_le_two_sq_add_two_sq ((k * k) * L) ((k * k) * (k * k))
  have h_a2 : ((k * k) * L) * ((k * k) * L) = ((k * k) * (k * k)) * (L * L) := by
    calc
      ((k * k) * L) * ((k * k) * L) = (k * k) * (L * ((k * k) * L)) := Int.mul_assoc _ _ _
      _ = (k * k) * (((k * k) * L) * L) := by rw [Int.mul_comm L ((k * k) * L)]
      _ = (k * k) * ((k * k) * (L * L)) := by rw [Int.mul_assoc (k * k) L L]
      _ = ((k * k) * (k * k)) * (L * L) := (Int.mul_assoc _ _ _).symm
  rw [← h_a2]
  exact h_cs

theorem asymptotic_pure_k4_regime (k L : Nat) (hL : k * k ≤ L) :
    let k2 := k * k
    let k4 := k2 * k2
    (k2 * L + k4) * (k2 * L + k4) ≤ 4 * k4 * (L * L) := by
  dsimp
  have h1 : (k * k) * (k * k) ≤ (k * k) * L := Nat.mul_le_mul_left (k * k) hL
  have h2 : (k * k) * L + (k * k) * (k * k) ≤ 2 * ((k * k) * L) := by omega
  have h3 : ((k * k) * L + (k * k) * (k * k)) * ((k * k) * L + (k * k) * (k * k)) ≤
      (2 * ((k * k) * L)) * (2 * ((k * k) * L)) := Nat.mul_le_mul h2 h2
  have h4 : (2 * ((k * k) * L)) * (2 * ((k * k) * L)) = 4 * ((k * k) * (k * k)) * (L * L) := by
    calc
      (2 * ((k * k) * L)) * (2 * ((k * k) * L))
        = (2 * 2) * (((k * k) * L) * ((k * k) * L)) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 4 * (((k * k) * (k * k)) * (L * L)) := by
          have ha : ((k * k) * L) * ((k * k) * L) = ((k * k) * (k * k)) * (L * L) := by
            simp [Nat.mul_left_comm, Nat.mul_comm]
          rw [ha]
      _ = 4 * ((k * k) * (k * k)) * (L * L) := (Nat.mul_assoc _ _ _).symm
  rw [← h4]
  exact h3

theorem k4_L30_108x_benchmark :
    let k := 4
    let L := 30
    let exact_exp := (k ^ 2 * L + k ^ 4) ^ 2
    let crude_exp := k ^ 8 * L ^ 2
    exact_exp = 541696 ∧ crude_exp = 58982400 ∧ 108 * exact_exp < crude_exp := by
  decide

def glPosRoots (k : Nat) : Nat := k * (k - 1) / 2

theorem reduced_weyl_root_strictly_beats_box (k : Nat) (hk : 2 ≤ k) :
    (k * (k - 1)) * (k * (k - 1)) < (k * k) * (k * k) ∧
    4 * (glPosRoots k * glPosRoots k) ≤ (k * (k - 1)) * (k * (k - 1)) := by
  have hk_sub : k - 1 < k := by omega
  have hk_pos : 0 < k := by omega
  have h_lt1 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left hk_sub hk_pos
  constructor
  · exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt h_lt1) h_lt1 (Nat.mul_pos hk_pos hk_pos)
  · have h_div : 2 * glPosRoots k ≤ k * (k - 1) := by
      dsimp [glPosRoots]
      rw [Nat.mul_comm 2 _]
      exact Nat.div_mul_le_self (k * (k - 1)) 2
    have h_sq : (2 * glPosRoots k) * (2 * glPosRoots k) ≤ (k * (k - 1)) * (k * (k - 1)) :=
      Nat.mul_le_mul h_div h_div
    have h_four : (2 * glPosRoots k) * (2 * glPosRoots k) = 4 * (glPosRoots k * glPosRoots k) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [← h_four]
    exact h_sq

theorem exact_weyl_compression_factors :
    16 * (glPosRoots 2) ^ 2 = (2 ^ 2) ^ 2 ∧
    9 * (glPosRoots 3) ^ 2 = (3 ^ 2) ^ 2 ∧
    64 * (glPosRoots 4) ^ 2 = 9 * (4 ^ 2) ^ 2 ∧
    774 * (glPosRoots 4 * (30 + 4 ^ 2)) ^ 2 < 4 ^ 8 * 30 ^ 2 := by
  decide

-- ============================================================================
-- 3. Rank-3 Zero Plücker Defect vs Rank-4 Klein–Plücker Wall
-- ============================================================================

def wedge3 (u v : Int × Int × Int) : Int × Int × Int :=
  let (u1, u2, u3) := u
  let (v1, v2, v3) := v
  (u2 * v3 - u3 * v2, u3 * v1 - u1 * v3, u1 * v2 - u2 * v1)

def wedge3Top (x ω : Int × Int × Int) : Int :=
  let (x1, x2, x3) := x
  let (c23, c31, c12) := ω
  x1 * c23 + x2 * c31 + x3 * c12

theorem rank3_universal_2blade_decomposition (c23 c31 c12 : Int) :
    let ω := (c23, c31, c12)
    let u1 := (c12, (0 : Int), -c23)
    let u2 := ((0 : Int), c12, -c31)
    wedge3 u1 u2 = (c12 * c23, c12 * c31, c12 * c12) ∧
      wedge3Top u1 ω = 0 ∧
      wedge3Top u2 ω = 0 := by
  dsimp [wedge3, wedge3Top]
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · simp [Int.neg_mul]
      rw [Int.mul_comm c23 c12]
    · apply Prod.ext
      · simp [Int.mul_neg]
      · simp
  · rw [Int.neg_mul, Int.mul_comm c23 c12]
    omega
  · rw [Int.neg_mul, Int.mul_comm c31 c12]
    omega

structure Blade4 where
  p12 : Int
  p13 : Int
  p14 : Int
  p23 : Int
  p24 : Int
  p34 : Int
  deriving DecidableEq, Repr

def wedge4 (x1 x2 x3 x4 y1 y2 y3 y4 : Int) : Blade4 :=
  { p12 := x1 * y2 - x2 * y1
    p13 := x1 * y3 - x3 * y1
    p14 := x1 * y4 - x4 * y1
    p23 := x2 * y3 - x3 * y2
    p24 := x2 * y4 - x4 * y2
    p34 := x3 * y4 - x4 * y3 }

def pluckerQuadric4 (ω : Blade4) : Int :=
  ω.p12 * ω.p34 - ω.p13 * ω.p24 + ω.p14 * ω.p23

theorem rank4_pure_blade_plucker_zero (x1 x2 x3 x4 y1 y2 y3 y4 : Int) :
    pluckerQuadric4 (wedge4 x1 x2 x3 x4 y1 y2 y3 y4) = 0 := by
  dsimp [pluckerQuadric4, wedge4]
  have s1 : (x1 * y2 - x2 * y1) * (x3 * y4 - x4 * y3) =
      x1 * y2 * (x3 * y4) - x1 * y2 * (x4 * y3) - x2 * y1 * (x3 * y4) + x2 * y1 * (x4 * y3) := by
    simp [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    omega
  have s2 : (x1 * y3 - x3 * y1) * (x2 * y4 - x4 * y2) =
      x1 * y3 * (x2 * y4) - x1 * y3 * (x4 * y2) - x3 * y1 * (x2 * y4) + x3 * y1 * (x4 * y2) := by
    simp [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    omega
  have s3 : (x1 * y4 - x4 * y1) * (x2 * y3 - x3 * y2) =
      x1 * y4 * (x2 * y3) - x1 * y4 * (x3 * y2) - x4 * y1 * (x2 * y3) + x4 * y1 * (x3 * y2) := by
    simp [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    omega
  rw [s1, s2, s3]
  have t1 : x1 * y2 * (x3 * y4) = x1 * x3 * (y2 * y4) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t2 : x1 * y3 * (x2 * y4) = x1 * x2 * (y3 * y4) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t3 : x1 * y2 * (x4 * y3) = x1 * x4 * (y2 * y3) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t4 : x1 * y4 * (x2 * y3) = x1 * x2 * (y3 * y4) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t5 : x2 * y1 * (x3 * y4) = x2 * x3 * (y1 * y4) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t6 : x4 * y1 * (x2 * y3) = x2 * x4 * (y1 * y3) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t7 : x2 * y1 * (x4 * y3) = x2 * x4 * (y1 * y3) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t8 : x1 * y3 * (x4 * y2) = x1 * x4 * (y2 * y3) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t9 : x3 * y1 * (x2 * y4) = x2 * x3 * (y1 * y4) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t10 : x3 * y1 * (x4 * y2) = x3 * x4 * (y1 * y2) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t11 : x1 * y4 * (x3 * y2) = x1 * x3 * (y2 * y4) := by simp [Int.mul_left_comm, Int.mul_comm]
  have t12 : x4 * y1 * (x3 * y2) = x3 * x4 * (y1 * y2) := by simp [Int.mul_left_comm, Int.mul_comm]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  omega

def symplecticForm4 : Blade4 := { p12 := 1, p13 := 0, p14 := 0, p23 := 0, p24 := 0, p34 := 1 }

theorem rank4_symplectic_not_decomposable :
    pluckerQuadric4 symplecticForm4 = 1 ∧
    ∀ x1 x2 x3 x4 y1 y2 y3 y4 : Int,
      wedge4 x1 x2 x3 x4 y1 y2 y3 y4 ≠ symplecticForm4 := by
  refine ⟨rfl, fun x1 x2 x3 x4 y1 y2 y3 y4 h => ?_⟩
  have hz := rank4_pure_blade_plucker_zero x1 x2 x3 x4 y1 y2 y3 y4
  rw [h] at hz
  contradiction

end GalacticLatticesSupplement

#print axioms GalacticLatticesSupplement.domain_nonempty
#print axioms GalacticLatticesSupplement.hn_maximal_slope_sum_lock
#print axioms GalacticLatticesSupplement.hn_strict_rank_ceiling
#print axioms GalacticLatticesSupplement.hn_concave_polygon_strict_vertex
#print axioms GalacticLatticesSupplement.rank2_unique_dense_line
#print axioms GalacticLatticesSupplement.tensor_signal_beats_blur
#print axioms GalacticLatticesSupplement.bilinear_exponent_separation
#print axioms GalacticLatticesSupplement.asymptotic_pure_k4_regime
#print axioms GalacticLatticesSupplement.k4_L30_108x_benchmark
#print axioms GalacticLatticesSupplement.reduced_weyl_root_strictly_beats_box
#print axioms GalacticLatticesSupplement.exact_weyl_compression_factors
#print axioms GalacticLatticesSupplement.rank3_universal_2blade_decomposition
#print axioms GalacticLatticesSupplement.rank4_pure_blade_plucker_zero
#print axioms GalacticLatticesSupplement.rank4_symplectic_not_decomposable
