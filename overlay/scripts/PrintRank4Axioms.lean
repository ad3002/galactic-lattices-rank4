/-
Copyright (c) 2026 Aleksey Komissarov. Released under Apache 2.0 license.
SPDX-License-Identifier: Apache-2.0
-/
import Solution.Rank4Compression

-- Tier 1: End-to-End Quantum Word-RAM Upper Bounds (`PaperDefs/P01/Rank4Compression.lean`)
#print axioms QL.Minimal.moduleLWE_rank4
#print axioms QL.Minimal.moduleLWE_separated
#print axioms QL.Minimal.moduleLWE_from_threshold
#print axioms QL.Minimal.moduleSIS_separated
#print axioms QL.Minimal.moduleSIS_rank4

-- Tier 2: Schur–Weyl `dimV` Positive-Root Bounds on Upstream `QL.Shape` (`QL.P01.Weyl.Dim`)
#print axioms QL.Audit.weyl_dimV_root_bound
#print axioms QL.Audit.weyl_dimV_rank2_fourth_power
#print axioms QL.Audit.weyl_dimV_rank3_cube

-- Tier 3: Rank-3 vs Rank-4 Plücker Dichotomy over Arbitrary `CommRing` / `IsDomain` / `Field`
#print axioms QL.Audit.rank3_scaled_blade_and_kernel_span
#print axioms QL.Audit.rank3_c12_zero_unscaled_blade
#print axioms QL.Audit.rank3_kernel_saturated_and_indep
#print axioms QL.Audit.rank3_field_unscaled_blade
#print axioms QL.Audit.rank4_pure_blade_plucker_zero
#print axioms QL.Audit.rank4_symplectic_not_decomposable
