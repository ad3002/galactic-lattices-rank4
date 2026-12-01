/-
Copyright (c) 2026 Aleksey Komissarov. Released under Apache 2.0 license.
SPDX-License-Identifier: Apache-2.0
-/
import PaperDefs.P01.Rank4Compression
import QL.Minimal.ModuleSIS
import QL.Minimal.ModuleLWE
import QL.Minimal.Rows
import QL.P01.Main.ModuleLWE
import QL.P01.Decode.Lattice.VJ

/-! # Proof of `rank⁴` Running-Time Upper-Bound Compression for `Module-SIS` and `Module-LWE`

Replaces `ToldDegree.levelAll_shape_le` (`s² a + s⁴ ≤ 2 s⁴ a`, which squares to `4 s⁸ a²`)
with the exact Cauchy–Schwarz separation `(s² a + s⁴)² ≤ 2 (s⁴ a² + s⁸)` inside `levelAll_pow_le`,
proving all five trusted statements (`ModuleLWETheorem_rank4`, `ModuleLWETheorem_separated`,
`ModuleLWETheorem_from_threshold`, `ModuleSISTheorem_separated`, and `ModuleSISTheorem_rank4`)
directly in the upstream quantum word-RAM model (`0` custom axioms).
-/

namespace QL.Minimal

open Alg Crypto Machine MLWE Real

/-! ## 1. Bilinear-Separated `levelAll` Bound (`replacing ToldDegree.lean:46–56`) -/

private theorem levelAll_shape_le_rank4 {c a r s : ℕ} (T e : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) (le : r ≤ s) :
    2 ^ T * (levelAll true 1 2 c (2 ^ a) r s 0 + 2) ^ e ≤
      2 ^ (7 * max (2 * c * e) (T + 14 * e) * (s ^ 4 * a ^ 2 + s ^ 8)) := by
  have square : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have s4_pos : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hs
  have s_le_s8 : s ≤ s ^ 8 := Nat.le_self_pow (by omega) s
  have a_le : a ≤ s ^ 4 * a ^ 2 := le_trans square (Nat.le_mul_of_pos_left _ s4_pos)
  have rest : r + s + 3 ≤ 2 ^ (4 * s) := le_trans (by omega) (Nat.lt_two_pow_self (n := 4 * s))
  have numbers : 2 ^ a + r + s + 0 + 2 ≤ 2 ^ (5 * (s ^ 4 * a ^ 2 + s ^ 8)) :=
    calc 2 ^ a + r + s + 0 + 2 ≤ 2 ^ a * (r + s + 3) := by nlinarith [Nat.one_le_two_pow (n := a)]
      _ ≤ 2 ^ (a + 4 * s) := pow_add 2 a _ ▸ Nat.mul_le_mul_left _ rest
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have sq_sep : (s ^ 2 * a + s ^ 4) ^ 2 ≤ 2 * (s ^ 4 * a ^ 2 + s ^ 8) := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) ^ 2 * a - s ^ 4)]
  let M := max (2 * c * e) (T + 14 * e)
  calc 2 ^ T * (levelAll true 1 2 c (2 ^ a) r s 0 + 2) ^ e
      ≤ 2 ^ (M * (s ^ 2 * a + s ^ 4) ^ 2) * (2 ^ (5 * (s ^ 4 * a ^ 2 + s ^ 8))) ^ M :=
        levelAll_pow_le T e numbers le_rfl
    _ = 2 ^ (M * (s ^ 2 * a + s ^ 4) ^ 2 + 5 * (s ^ 4 * a ^ 2 + s ^ 8) * M) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (M * (2 * (s ^ 4 * a ^ 2 + s ^ 8)) + 5 * (s ^ 4 * a ^ 2 + s ^ 8) * M) :=
        Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (Nat.mul_le_mul_left M sq_sep) _)
    _ = 2 ^ (7 * M * (s ^ 4 * a ^ 2 + s ^ 8)) := by ring_nf

/-- ONE program, told `n = 2^a` and a shape `r × s`, carries out `t`, for `r ≤ s` in time
`2^(C (s⁴ a² + s⁸))` (improving `exists_conducts_shape`'s `2^(C s⁸ a²)`). -/
theorem exists_conducts_shape_rank4 {c : ℕ} {ι : Type} {a r s : ι → ℕ} {t : ι × List Bool → Alg runSig (List Bool)}
    (h : Long.Prompt (shapeCtx c a r s) t) : ∃ᵈ (P : Source) (C : ℕ), ∀ i,
      (2 ^ a i + r i + s i + 2) ^ 4 ≤ P.words [2 ^ a i, r i, s i] ∧ ∃ N,
        (Conducts P [2 ^ a i, r i, s i] N fun x => t (i, x)) ∧
          (1 ≤ a i → 1 ≤ s i → r i ≤ s i → N ≤ 2 ^ (C * (s i ^ 4 * a i ^ 2 + s i ^ 8))) := by
  have size_le n κ D m : quasiAll true 1 4 (2 * c) n κ D m ≤ levelAll true 1 2 c n κ D m :=
    le_of_eq_of_le (by simp only [quasiAll]; ring) (sq_quasiAll_le true 1 2 c n κ D m)
  obtain ⟨code, b, leads⟩ := (h.le (top_le_toldAll size_le)).exists_told
  have params n r s : Par.params [n, r, s] = Par.params [n, r, s, 0] := funext fun i => by fin_cases i <;> rfl
  have value n r s : (Par.levelAll true 1 2 c).eval (Par.params [n, r, s]) = levelAll true 1 2 c n r s 0 :=
    params n r s ▸ Par.eval_levelAll ..
  have words n r s : Source.words ⟨code, b, .levelAll true 1 2 c⟩ [n, r, s] = levelAll true 1 2 c n r s 0 :=
    value n r s
  refine ⟨⟨code, b, .levelAll true 1 2 c⟩, _, fun i => ⟨?_, timeAll (hosted code) b true 1 2 c (2 ^ a i) (r i) (s i) 0,
    ?_, fun ha hs le => (mul_timeAt_le ..).trans (levelAll_shape_le_rank4 _ _ ha hs le)⟩⟩
  · rw [words]
    refine le_trans ?_ (sq_quasiAll_le ..)
    rw [quasiAll, one_mul, mul_pow, ← pow_mul]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have all : join (2 ^ a i) (r i) + join (s i) 0 ≤ levelAll true 1 2 c (2 ^ a i) (r i) (s i) 0 :=
    (add_le_join ..).trans (le_join_right ..)
  have left := add_le_join (2 ^ a i) (r i)
  have right := add_le_join (s i) 0
  have pos := (a i).two_pow_pos
  simp only [Conducts, Source.reads, words]
  exact (leads ⟨by simp, by simp; omega⟩ (value ..) (params .. ▸ Par.below_levelAll ..) (Par.size_levelAll ..)
    (by rw [timeAll])).imp fun _ leads input => leads (i, input) rfl

/-! ## 2. `Module-SIS`: `2^(c (columns⁴ lg² n + columns⁸))` and `2^(2c columns⁴ lg² n)` -/

private theorem phi_le_r4 {m : ℝ} (hm : 25 ≤ m) : (√m + 7) ^ 2 / (2 * π) ≤ m := by
  have five : 5 ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  have square : √m ^ 2 = m := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_gt_three]

private theorem of_isShortSolution_r4 {n d k q : ℕ} [NeZero n] (fits : Fits n q) (large : 25 ≤ k * n)
    {A : Fin d → Fin k → Fin n → Fin q} {y : Matrix (Fin k) (Fin n) ℤ} (h : IsShortSolution q (matrixWord n A).mat y) :
    IsShortKernelVector A (normBound n d k q) y := by
  refine ⟨h.ne_zero, fun i t => fits.coef_mulVec A y i t ▸ mem_span_iff.1 (h.kernel i) t, ?_⟩
  have factor : (√(k * n) + 7) ^ 2 / (2 * π) ≤ (k * n : ℝ) := phi_le_r4 (by exact_mod_cast large)
  have norm := h.two_le
  rw [ModuleLattices.Phi] at norm
  push_cast at norm
  exact norm.trans (mul_le_mul_of_nonneg_right factor (by positivity))

private theorem exists_solver_rank4 : ∃ᵈ (P : Source) (c : ℕ), ExecutesKernelText P.long.withCoin ∧
    ∀ d k a T, 1 ≤ d → d < k → 1 ≤ a → 2 ^ (c * (k ^ 4 * a ^ 2 + k ^ 8)) ≤ T →
      ∀ x : SISWord (2 ^ a) d k (2 ^ a), 2 ≤ x.1.mat 0 0 →
        3 / 4 ≤ outputWeight P.long [2 ^ a, d, k] T x.words
          fun y : MatrixInMemory (2 ^ a + k * 2 ^ a) k (2 ^ a) => IsShortSolution (x.1.mat 0 0) x.2.mat y.mat := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have stops := budgeted.certifies.stops
  obtain ⟨J, circuits⟩ := stops.exists_dgsJobs
  have samples : QL.Samples (dgsDraw J) := circuits.samples stops
  let ι := {p : ℕ × ℕ × ℕ // 1 ≤ p.2.1 ∧ p.2.1 < p.2.2}
  let Γ := shapeCtx (ι := ι) 16 (·.1.1) (·.1.2.1) (·.1.2.2)
  have prompt := SIS.prompt_of (Γ := Γ) stops samples shape_degree shape_degree shape_rows shape_columns shape_bits
    (·.1.2.1) (·.1.2.2)
    (shape_pow.of_le fun p => Nat.pow_le_pow_right two_pos (budgetExp_succ_le (p.1.2.1.trans_lt p.1.2.2)))
  obtain ⟨s, c, runs⟩ := exists_conducts_shape_rank4 (prompt_twice prompt)
  have wide {d k} (hd : 1 ≤ d) (hk : d < k) (a) : (k + 1) ^ 2 * (2 ^ a + 2) ^ 2 ≤ s.words [2 ^ a, d, k] := by
    calc _ ≤ (2 ^ a + d + k + 2) ^ 2 * (2 ^ a + d + k + 2) ^ 2 := by gcongr <;> grind
      _ ≤ _ := (pow_add ..).ge.trans (runs ⟨(a, d, k), hd, hk⟩).1
  have text : ExecutesKernelText s.long.withCoin :=
    have ⟨δ, performs⟩ := performsTold_sisText budgeted circuits
    ⟨budgeted.choices, δ, inferInstance, _, ModuleLattices.quickWidths, sameText_long s, fun d hd k hk a =>
      have ⟨_, hrun, _⟩ := (runs ⟨(a, d, k), hd, hk⟩).2
      performs hd hk hrun (wide hd hk a)⟩
  refine ⟨s, c, text, fun d k a T hd hk ha hT x hq => ?_⟩
  obtain ⟨_, hrun, time⟩ := (runs ⟨(a, d, k), hd, hk⟩).2
  have space := wide hd hk a
  have input : 2 ^ a * (1 + d * k * 2 ^ a) ≤ s.words [2 ^ a, d, k] := by
    refine le_trans ?_ space
    generalize 2 ^ a = n
    calc n * (1 + d * k * n) ≤ n * (1 + k * k * n) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have output : matrixBits (2 ^ a + k * 2 ^ a) k (2 ^ a) ≤ 64 * s.words [2 ^ a, d, k] := by
    refine (Nat.mul_assoc ..).trans_le (Nat.mul_le_mul_left 64 (le_trans ?_ space))
    generalize 2 ^ a = n
    ring_nf
    omega
  obtain ⟨sure, fail⟩ := SIS.sisText_spec stops samples Nat.one_le_two_pow hd hk x input hq rfl
  exact three_quarters_le hrun ((time ha (hd.trans hk.le) hk.le).trans hT) output sure fail

theorem exists_kernelFinder_rank4 : ∃ᵈ (P : Source) (c : ℕ), ExecutesKernelText P.long.withCoin ∧
    ∀ d ≥ 1, ∀ k > d, ∀ a, 32 ≤ 2 ^ a → ∀ T, 2 ^ (c * (k ^ 4 * a ^ 2 + k ^ 8)) ≤ T →
      ∀ q ≤ 2 ^ 2 ^ a, normBound (2 ^ a) d k q < q →
        QuantumProgram.SolvesEveryInstance P.long.withCoin (moduleSIS (2 ^ a) d k q (normBound (2 ^ a) d k q))
          [2 ^ a, d, k] T := by
  obtain ⟨P, c, text, solves⟩ := exists_solver_rank4
  refine ⟨P, c, text, fun d hd k hk a degree T hT q high above A => ?_⟩
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have fits : Fits (2 ^ a) q := fits_of_le Nat.one_le_two_pow high
  have large : 25 ≤ k * 2 ^ a := le_trans (by omega) (Nat.le_mul_of_pos_left (2 ^ a) (by omega))
  have low : 2 ≤ q := by
    have size : (25 : ℝ) ≤ k * (2 ^ a : ℕ) := by exact_mod_cast large
    have nonneg : 0 ≤ normBound (2 ^ a) d k q := by unfold normBound; positivity
    have pos : 1 ≤ q := by exact_mod_cast nonneg.trans_lt above
    have power : (1 : ℝ) ≤ (q : ℝ) ^ (d / k : ℝ) := Real.one_le_rpow (by exact_mod_cast pos) (by positivity)
    have : (2 : ℝ) ≤ q := by
      unfold normBound at above
      nlinarith
    exact_mod_cast this
  have found := solves d k a T hd hk ha hT (modulusWord _ q, matrixWord _ A)
    (fits.mat_modulusWord.ge.trans' (by exact_mod_cast low))
  rw [fits.mat_modulusWord] at found
  have short := found.trans (outputWeight_mono fun y => of_isShortSolution_r4 fits large)
  classical
  exact (short.trans' (by norm_num)).trans_eq (successProb_winScore P.long _ _ A
    (input := writeModulusAndMatrix (2 ^ a))
    (win := fun A y => IsShortKernelVector A (normBound (2 ^ a) d k q) (read (2 ^ a + k * 2 ^ a) y))).symm

theorem moduleSIS_separated : ModuleSISTheorem_separated := by
  obtain ⟨P, c, -, solves⟩ := exists_kernelFinder_rank4
  refine ⟨P.long.withCoin, c, ?_⟩
  rintro rows pos columns wide _ large ⟨a, rfl⟩ q high above
  rw [Nat.log2_two_pow]
  exact solves rows pos columns wide a large _ le_rfl q high above

theorem moduleSIS_rank4 : ModuleSISTheorem_rank4 := by
  obtain ⟨P, c, -, solves⟩ := exists_kernelFinder_rank4
  refine ⟨P.long.withCoin, 2 * c, ?_⟩
  rintro rows pos columns wide _ large ⟨a, rfl⟩ hk2 q high above
  rw [Nat.log2_two_pow] at hk2 ⊢
  have hk4 : columns ^ 4 ≤ a ^ 2 := by
    calc columns ^ 4 = (columns ^ 2) ^ 2 := by ring
      _ ≤ a ^ 2 := Nat.pow_le_pow_left hk2 2
  have hk8 : columns ^ 8 ≤ columns ^ 4 * a ^ 2 := by
    calc columns ^ 8 = columns ^ 4 * columns ^ 4 := by ring
      _ ≤ columns ^ 4 * a ^ 2 := Nat.mul_le_mul_left _ hk4
  have hT : 2 ^ (c * (columns ^ 4 * a ^ 2 + columns ^ 8)) ≤ 2 ^ (2 * c * columns ^ 4 * a ^ 2) :=
    Nat.pow_le_pow_right two_pos (by nlinarith)
  exact solves rows pos columns wide a large _ hT q high above

/-! ## 3. `Module-LWE`: Exact `rank⁴` Compression of `Cases.lean`'s `ModuleLWETheorem` -/

private theorem two_pow_lt_five_pow_r4 {D : ℕ} (hD : 1 ≤ D) : 2 ^ (D + D) < 5 ^ D := by
  rw [pow_add, ← mul_pow]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

private theorem one_lt_five_pow_r4 {D : ℕ} (hD : 1 ≤ D) : (1 : ℚ) < (5 ^ D : ℕ) :=
  mod_cast Nat.one_le_two_pow.trans_lt (two_pow_lt_five_pow_r4 hD)

private theorem two_lt_gammaOf_r4 {D : ℕ} (hD : 1 ≤ D) : 2 < gammaOf (5 ^ D : ℕ) (D + D) :=
  (gammaOf_spec (one_lt_five_pow_r4 hD) (by omega)).2.2.2.2 (mod_cast two_pow_lt_five_pow_r4 hD)

private abbrev rankCtx_r4 : Ctx := shapeCtx (ι := {p : ℕ × ℕ // 1 ≤ p.2}) 3281 (·.1.1) (·.1.2) (·.1.2)

private theorem oracular_secretText_r4 : Oracular rankCtx_r4 (2 ^ ·.1.1.1) (fun p => p.1.1.2 + p.1.1.2 + 1)
    (fun p => 1 + (2 ^ p.1.1.1).log2) fun p =>
      withoutFirstRow (keyText p.1.1.2 p.1.1.2 (5 ^ p.1.1.2)) p.1.1.1 (2 ^ p.1.1.1) p.2 := by
  have hn : PolyU rankCtx_r4 (2 ^ ·.1.1.1) := shape_degree (c := 3281)
  have hD : PolyU rankCtx_r4 (·.1.1.2) := shape_columns (c := 3281)
  have hC : Poly rankCtx_r4 fun p => ((5 ^ p.1.1.2 : ℕ) : ℚ) := by poly
  have base : Poly rankCtx_r4 fun p => baseOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2) := by poly [baseOf]
  have hη : Poly rankCtx_r4 fun p => etaOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2) := by poly [etaOf]
  have hγ : Poly rankCtx_r4 fun p => gammaOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2) := by poly [gammaOf]
  have one (p : rankCtx_r4.ι) : leastListIndex (gammaOf (5 ^ p.1.1.2 : ℕ) (p.1.1.2 + p.1.1.2)) = 1 :=
    leastJ_eq_one (mod_cast two_lt_gammaOf_r4 p.1.2)
  unfold withoutFirstRow keyText keysText listThen
  refine Oracular.map (oracular_onInstance hn hn hD hD (shape_bits (c := 3281)) fun two_le hq hA hu =>
    Oracular.map ?_ ?_) (by poly)
  · have decode := oracular_listDecode (ω := fun _ => 1) hn.weakenSub hq hD.weakenSub hD.weakenSub hA hu (.const 1)
      hγ.weakenSub hη.weakenSub (fun p => numbers_gammaOf p.1.1.2 p.1.1.2 (one_lt_five_pow_r4 p.1.1.2) (two_le p))
      ((PBd.const 16).of_le fun p => by rw [listRoom, one]; rfl)
    exact { decode with
      within p := (decode.within p).mono fun _ within => by
        rwa [ModuleLattices.decodingRank, one, max_eq_left (by omega)] at within }
  · poly [keep, writeKey, Poly.rowsOf]

private theorem wideExp_le_r4 {D : ℕ} (n : ℕ) (hD : 1 ≤ D) :
    wideExp n (D + D + 1) ^ 2 ≤ 2 * 3281 * (D ^ 2 * n.log2 + D ^ 4) ^ 2 := by
  have rank : max (D + D + 1) 2 ≤ 3 * D := by omega
  calc wideExp n (D + D + 1) ^ 2 ≤ ((3 * D) ^ 2 * n.log2 + (3 * D) ^ 4) ^ 2 := by unfold wideExp; gcongr
    _ ≤ (81 * (D ^ 2 * n.log2 + D ^ 4)) ^ 2 := by gcongr; ring_nf; omega
    _ ≤ _ := (mul_pow ..).trans_le (Nat.mul_le_mul_right _ (by norm_num))

theorem exists_returnsSecrets_rank4 : ∃ᵈ (P : Source) (c : ℕ), ExecutesSecretText P.long.withCoin ∧
    ∀ D a q T, 1 ≤ D → 1 ≤ a → fromN (D + D) (etaOf (5 ^ D : ℕ) (D + D)) ≤ 2 ^ a → 2 ≤ q →
      (7 * a + 20) ^ (3 * (D + D)) ≤ q → q.log2 ≤ 2 ^ a → 2 ^ (c * (D ^ 4 * a ^ 2 + D ^ 8)) ≤ T →
        2 ^ 2 ^ a * Nat.card {A : Fin (D * D) → Fin (2 ^ a) → Fin q //
          ¬ReturnsSecrets P.long T (5 ^ D) A} ^ probK (etaOf (5 ^ D : ℕ) (D + D)) ≤
            (q ^ (D * D * 2 ^ a)) ^ probK (etaOf (5 ^ D : ℕ) (D + D)) := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have budget : Room rankCtx_r4 (2 ^ ·.1.1.1) fun p => p.1.1.2 + p.1.1.2 + 1 :=
    .of_two_pow ((shape_pow (c := 3281)).of_le fun p => Nat.pow_le_pow_right two_pos (wideExp_le_r4 _ p.1.2))
  obtain ⟨P, c, runs⟩ := exists_conducts_shape_rank4
    (prompt_twice (prompt_answered (oracular_secretText_r4.prompt_queried budgeted.certifies budget)))
  simp only [Nat.log2_two_pow] at runs
  have asking {D} (hD : 1 ≤ D) a x : Asking (withoutFirstRow (keyText D D (5 ^ D)) a (2 ^ a) x) (1 + a) := by
    simpa only [Nat.log2_two_pow] using oracular_secretText_r4.asking (⟨(a, D), hD⟩, x)
  have room {D} (hD : 1 ≤ D) a : (D ^ 2 + 3 * D + 2) * (2 * 2 ^ a + 2) ^ 2 ≤ P.words [2 ^ a, D, D] := by
    refine le_trans ?_ (runs ⟨(a, D), hD⟩).1
    have mean : 4 * ((2 ^ a + 1) * (2 * D + 1)) ≤ (2 ^ a + D + D + 2) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((2 : ℤ) ^ a - 2 * D)]
    calc _ ≤ (2 * (2 * D + 1)) ^ 2 * (2 * 2 ^ a + 2) ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (4 * ((2 ^ a + 1) * (2 * D + 1))) ^ 2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left mean 2).trans_eq (pow_mul ..).symm
  refine ⟨P, c, ⟨budgeted.choices, inferInstance, _, ModuleLattices.quickRadius, sameText_long P, fun D hD =>
    queriesTwiceTold budgeted (room hD) (asking hD) fun a => (runs ⟨(a, D), hD⟩).2.imp fun _ => And.left⟩,
    fun D a q T hD ha degree hq range small hT => ?_⟩
  obtain ⟨_, hrun, time⟩ := (runs ⟨(a, D), hD⟩).2
  obtain ⟨input, output⟩ := room_le (D := D) (m := D) (R := 1 + (D + D)) (n := 2 ^ a) (κ := 2 ^ a)
    (le_of_eq_of_le (by ring) (room hD a))
  have one_lt := one_lt_five_pow_r4 hD
  refine count_le_of_good hD hD one_lt degree hq range (by simpa using small)
    fun A good x s e modulus matrix isKey => ?_
  have sure : (withoutFirstRow (keyText D D (5 ^ D)) a (2 ^ a) (P.reads [2 ^ a, D, D] x.words)).Sure filtAns fun l =>
      MatrixInMemory.mat (κ := 2 ^ a) (r := D) (c := 2 ^ a) (word _ l) = s := by
    rintro _ ⟨o, out, rfl⟩
    obtain ⟨l, rfl, short, all_keys⟩ :=
      (sure_keysText hD hD one_lt hq x input modulus _ o out).2 (by rwa [Matrix.ext matrix])
    have mem : (s, e) ∈ l := all_keys.ge (modulus ▸ (isKey_iff_mem_keys ..).1 isKey)
    obtain rfl : l = [(s, e)] := by
      obtain ⟨u, v, rfl⟩ := List.append_of_mem mem
      rw [listLen_eq_one (two_lt_gammaOf_r4 hD)] at short
      cases u <;> cases v <;> simp_all
    obtain ⟨secret, error⟩ := keys_fit hD one_lt (by omega) (all_keys.le List.mem_cons_self)
    exact mat_drop (isKeyWord_keyBits Nat.one_le_two_pow secret error)
  obtain ⟨zeroError, fail⟩ := answered_zeroError budgeted.certifies (asking hD a _) sure
  exact three_quarters_le hrun ((time ha hD le_rfl).trans hT)
    (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) output) zeroError fail

private theorem normSq_le_r4 {n d η : ℕ} (s : BoundedVector n d η) : ∑ j, normSq (fun t => (s j t : ℤ)) ≤ d * (n * η ^ 2) := by
  have entry (j t) : (s j t : ℤ) ^ 2 ≤ η ^ 2 := sq_le_sq' (Finset.mem_Icc.1 (s j t).2).1 (Finset.mem_Icc.1 (s j t).2).2
  calc ∑ j, normSq (fun t => (s j t : ℤ))
      ≤ ∑ _ : Fin d, ∑ _ : Fin n, (η : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => entry j t
    _ = d * (n * η ^ 2) := by simp

private theorem short_r4 {n d q η : ℕ} (hd : 1 ≤ d) (hq : 10 * d * η ^ 2 * n < q) (s e : BoundedVector n d η) :
    ((5 ^ d : ℕ) : ℤ) ^ 2 * keyNormSq (.of (s · ·)) (.of (e · ·)) ^ (d + d) < q ^ (2 * d) := by
  have norm : keyNormSq (.of (s · ·)) (.of (e · ·)) ≤ d * (n * η ^ 2) + d * (n * η ^ 2) :=
    add_le_add (normSq_le_r4 s) (normSq_le_r4 e)
  have nonneg : 0 ≤ keyNormSq (.of (s · ·)) (.of (e · ·)) := by
    unfold keyNormSq
    positivity
  calc ((5 ^ d : ℕ) : ℤ) ^ 2 * keyNormSq (.of (s · ·)) (.of (e · ·)) ^ (d + d)
      ≤ ((5 ^ d : ℕ) : ℤ) ^ 2 * (d * (n * η ^ 2) + d * (n * η ^ 2) : ℤ) ^ (d + d) := by gcongr
    _ = (5 * (d * (n * η ^ 2) + d * (n * η ^ 2)) : ℤ) ^ (2 * d) := by
        rw [mul_pow, ← two_mul d, Nat.cast_pow, ← pow_mul, mul_comm d 2, Nat.cast_ofNat]
    _ < (q : ℤ) ^ (2 * d) := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
        have cast : (10 * d * η ^ 2 * n : ℤ) < q := by exact_mod_cast hq
        linarith

private theorem successProb_eq_r4 {n d q η : ℕ} {P : Prog Empty Empty} {T : ℕ}
    (A : Fin d → Fin d → Fin n → Fin q) (s e : BoundedVector n d η) :
    (moduleLWE A η).successProb P.withCoin [n, d, d] T (s, e) =
      outputWeight P [n, d, d] T ((moduleLWE A η).input (s, e)) fun y => ∀ j t, read n y j t = s j t :=
  successProb_winScore P _ T (s, e) (Inst := (moduleLWE A η).Inst) (win := fun x y => ∀ j t, read n y j t = x.1 j t)

private theorem le_successProb_r4 {n d q η : ℕ} {P : Prog Empty Empty} {T : ℕ} [NeZero n]
    {A : Fin d → Fin d → Fin n → Fin q} (hd : 1 ≤ d)
    (hq : 10 * d * η ^ 2 * n < q) (high : q ≤ 2 ^ n) (h : ReturnsSecrets P T (5 ^ d) (rows A))
    (s e : BoundedVector n d η) : 3 / 4 ≤ (moduleLWE A η).successProb P.withCoin [n, d, d] T (s, e) := by
  have q_pos : (0 : ℤ) < q := by omega
  let b (i t) : ℤ := (negacyclicMulVec A (s · ·) i t + e i t) % q
  let w : InstanceWord n d d n := (modulusWord n q, matrixWord n A, spell n b)
  have fits := fits_of_le NeZero.one_le high
  have residues : w.2.2.mat = .of b :=
    fits.mat_spell fun _ _ => ⟨Int.emod_nonneg _ q_pos.ne', (Int.emod_lt_of_pos _ q_pos).le⟩
  have key : IsKey (5 ^ d) q w.2.1.mat w.2.2.mat (.of (s · ·)) (.of (e · ·)) := by
    refine ⟨fun i => mem_span_iff.2 fun t => ?_, short_r4 hd hq s e⟩
    have product := fits.coef_mulVec A (s · ·) i t
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, residues,
      Negacyclic.coefficients_ofCoefficients,
      Negacyclic.coefficients_ofCoefficients]
    exact product ▸ Int.dvd_emod_sub_self
  have found := h w _ _ fits.mat_modulusWord (fits.mat_matrixWord A) key
  refine (found.trans (outputWeight_mono fun y spells j t => ?_)).trans_eq (successProb_eq_r4 A s e).symm
  rw [read_eq, spells, Matrix.of_apply]

private theorem probK_le_r4 {d : ℕ} (hd : 1 ≤ d) : MLWE.probK (MLWE.etaOf (5 ^ d : ℕ) (d + d)) ≤ 240 * d := by
  have ratio : (5 / 4 : ℚ) ≤ (5 / 4) ^ d := le_self_pow₀ (by norm_num) (by omega)
  have square : (2 : ℚ) ^ (d + d) = 4 ^ d := by rw [pow_add, ← mul_pow]; norm_num
  have large : (4 : ℚ) ^ d < 5 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have quarter : (1 / 4 : ℚ) ≤ min 1 ((5 / 4) ^ d - 1) := le_min (by norm_num) (by linarith)
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  rw [MLWE.probK, MLWE.etaOf, MLWE.baseOf, Nat.ceil_le]
  push_cast
  rw [ite_eq_left (square ▸ large), square, ← div_pow, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

private theorem pow_le_two_pow_r4 {M a : ℕ} (hM : 1 ≤ M) (ha : M * (2 * (M.log2 + 7)) ≤ a) : (7 * a + 20) ^ M ≤ 2 ^ a := by
  have large : 2 * (M.log2 + 7) ≤ a / M := (Nat.le_div_iff_mul_le hM).2 (mul_comm M _ ▸ ha)
  obtain ⟨v, quotient⟩ : ∃ v, a / M = M.log2 + 6 + (v + 1) := ⟨a / M - (M.log2 + 7), by omega⟩
  have next : a / M + 1 ≤ 2 ^ (v + 1) := by
    have := Nat.lt_two_pow_self (n := v)
    omega
  have rank : 27 * M ≤ 2 ^ (M.log2 + 6) := by
    have := Nat.lt_log2_self (n := M)
    rw [pow_add] at this ⊢
    omega
  have below : a < M * (a / M + 1) := Nat.lt_mul_div_succ a hM
  have base : 7 * a + 20 ≤ 2 ^ (a / M) :=
    calc 7 * a + 20 ≤ 27 * M * (a / M + 1) := by rw [mul_assoc]; omega
      _ ≤ 2 ^ (M.log2 + 6) * 2 ^ (v + 1) := Nat.mul_le_mul rank next
      _ = 2 ^ (a / M) := by rw [quotient, ← pow_add]
  calc (7 * a + 20) ^ M ≤ (2 ^ (a / M)) ^ M := Nat.pow_le_pow_left base M
    _ ≤ 2 ^ a := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self a M)

theorem exists_secretFinder_rank4 : ∃ᵈ (P : Machine.Source) (c : ℕ), ExecutesSecretText P.long.withCoin ∧
    ∀ d ≥ (1 : ℕ), ∀ a, secretThreshold d ≤ 2 ^ a → ∀ T, 2 ^ (c * (d ^ 4 * a ^ 2 + d ^ 8)) ≤ T →
      ∀ η ≥ 1, ∀ q ∈ Set.Icc (11 * d * η ^ 2 * 2 ^ a) (2 ^ 2 ^ a),
        ForAllButFraction (2 ^ (-((2 ^ a : ℕ) : ℝ) / (240 * d))) fun A : Fin d → Fin d → Fin (2 ^ a) → Fin q =>
          QuantumProgram.SolvesEveryInstance P.long.withCoin (moduleLWE A η) [2 ^ a, d, d] T := by
  obtain ⟨P, c, text, h⟩ := exists_returnsSecrets_rank4
  refine ⟨P, c, text, fun d hd a start T hT η hη q ⟨hq, high⟩ => ?_⟩
  let M := 3 * (d + d)
  simp only [secretThreshold, max_le_iff, Nat.pow_le_pow_iff_right one_lt_two] at start
  obtain ⟨late, large⟩ := start
  have low : (7 * a + 20) ^ M ≤ 2 ^ a := pow_le_two_pow_r4 (by omega) late
  have ha : 1 ≤ a := le_trans (Nat.mul_pos (by omega) (by omega)) late
  have size : 2 ^ a ≤ d * η ^ 2 * 2 ^ a := Nat.le_mul_of_pos_left _ (by positivity)
  have two_le : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
  have n_le : 2 ^ a ≤ q := by linarith
  have room : 10 * d * η ^ 2 * 2 ^ a < q := by linarith
  have : NeZero q := ⟨by omega⟩
  have few := h d a q T hd ha large (two_le.trans n_le) (low.trans n_le) (log2_le high) hT
  have missed : Nat.card {A : Fin d → Fin d → Fin (2 ^ a) → Fin q //
        ¬QuantumProgram.SolvesEveryInstance P.long.withCoin (moduleLWE A η) [2 ^ a, d, d] T} ≤
      Nat.card {A : Fin (d * d) → Fin (2 ^ a) → Fin q //
        ¬ReturnsSecrets P.long T (5 ^ d) A} :=
    Nat.card_le_card_of_injective
      (Subtype.map rows fun _ => mt fun all ⟨s, e⟩ => le_trans (by norm_num) (le_successProb_r4 hd room high all s e))
      (Subtype.map_injective _ rows_injective)
  have total : Nat.card (Fin d → Fin d → Fin (2 ^ a) → Fin q) = q ^ (d * d * 2 ^ a) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    ring
  refine forAllButFraction_of_pow_le (by exact_mod_cast probK_le_r4 hd) (le_trans ?_ (total ▸ few))
  gcongr

theorem moduleLWE_separated : ModuleLWETheorem_separated := by
  obtain ⟨P, c, -, solves⟩ := exists_secretFinder_rank4
  refine ⟨P.long.withCoin, c, fun rank pos => eventually_of_threshold (n₀ := secretThreshold rank) fun a large => ?_⟩
  rw [Nat.log2_two_pow]
  exact solves rank pos a large _ le_rfl

private theorem secretThreshold_le_closed_form {d : ℕ} (hd : 1 ≤ d) :
    secretThreshold d ≤ 2 ^ (6 * d * (2 * (6 * d).log2 + 14)) := by
  have h_eq : 3 * (d + d) * (2 * ((3 * (d + d)).log2 + 7)) = 6 * d * (2 * (6 * d).log2 + 14) := by
    have h6 : 3 * (d + d) = 6 * d := by omega
    rw [h6]
    ring
  rw [secretThreshold, h_eq, max_le_iff]
  refine ⟨le_rfl, ?_⟩
  have hE : 84 * d ≤ 6 * d * (2 * (6 * d).log2 + 14) := by nlinarith
  rw [MLWE.fromN, max_le_iff]
  refine ⟨Nat.pow_le_pow_right two_pos (by omega), ?_⟩
  set P := MLWE.probK (MLWE.etaOf (5 ^ d : ℕ) (d + d))
  have hP : P ≤ 240 * d := probK_le_r4 hd
  have hlog : P.log2 ≤ P := by
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Nat.lt_two_pow_self (n := P.log2)).le.trans (Nat.log2_self_le h0)
  have hd_pow : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
  have h1 : P ≤ 2 ^ (d + 8) := by
    calc P ≤ 256 * d := by omega
      _ ≤ 256 * 2 ^ d := Nat.mul_le_mul_left 256 hd_pow
      _ = 2 ^ (d + 8) := by ring
  have h2 : d + d + P.log2 + 6 ≤ 2 ^ (d + 8) := by
    calc d + d + P.log2 + 6 ≤ 256 * d := by omega
      _ ≤ 256 * 2 ^ d := Nat.mul_le_mul_left 256 hd_pow
      _ = 2 ^ (d + 8) := by ring
  calc P * (d + d + P.log2 + 6)
      ≤ 2 ^ (d + 8) * 2 ^ (d + 8) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * d + 16) := by ring
    _ ≤ 2 ^ (6 * d * (2 * (6 * d).log2 + 14)) := Nat.pow_le_pow_right two_pos (by omega)

theorem moduleLWE_from_threshold : ModuleLWETheorem_from_threshold := by
  obtain ⟨P, c, -, solves⟩ := exists_secretFinder_rank4
  refine ⟨P.long.withCoin, c, ?_⟩
  rintro rank pos _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact solves rank pos a ((secretThreshold_le_closed_form pos).trans large) _ le_rfl

/-- MAIN THEOREM: `ModuleLWETheorem` (`Cases.lean:495`) with `rank ^ 8` replaced verbatim by `rank ^ 4`! -/
theorem moduleLWE_rank4 : ModuleLWETheorem_rank4 := by
  obtain ⟨P, c, -, solves⟩ := exists_secretFinder_rank4
  refine ⟨P.long.withCoin, 2 * c, fun rank pos =>
    eventually_of_threshold (n₀ := max (secretThreshold rank) (2 ^ (rank ^ 2))) fun a large => ?_⟩
  rw [Nat.log2_two_pow]
  obtain ⟨h_sec, h_pow⟩ := max_le_iff.1 large
  have hk2 : rank ^ 2 ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 h_pow
  have hk4 : rank ^ 4 ≤ a ^ 2 := by
    calc rank ^ 4 = (rank ^ 2) ^ 2 := by ring
      _ ≤ a ^ 2 := Nat.pow_le_pow_left hk2 2
  have hk8 : rank ^ 8 ≤ rank ^ 4 * a ^ 2 := by
    calc rank ^ 8 = rank ^ 4 * rank ^ 4 := by ring
      _ ≤ rank ^ 4 * a ^ 2 := Nat.mul_le_mul_left _ hk4
  have hT : 2 ^ (c * (rank ^ 4 * a ^ 2 + rank ^ 8)) ≤ 2 ^ (2 * c * rank ^ 4 * a ^ 2) :=
    Nat.pow_le_pow_right two_pos (by nlinarith)
  exact solves rank pos a h_sec _ hT

end QL.Minimal
