/-
Copyright (c) 2026 Aleksey Komissarov. Released under Apache 2.0 license.
SPDX-License-Identifier: Apache-2.0
-/
/-
Prints the axioms behind the `rank⁴` compressed Module-LWE and Module-SIS theorems:
    lake build Solution.Rank4Compression && lake env lean scripts/PrintRank4Axioms.lean
Every theorem depends only on [propext, Classical.choice, Quot.sound] (0 sorryAx, 0 custom axioms).
-/
import Solution.Rank4Compression

#print axioms QL.Minimal.moduleLWE_rank4
#print axioms QL.Minimal.moduleLWE_separated
#print axioms QL.Minimal.moduleSIS_separated
#print axioms QL.Minimal.moduleSIS_rank4
