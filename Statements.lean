import Stendhal

/-
Statements.lean — Headline Theorem Index, Non-Vacuity Witnesses, and Axiom Audit
for `AshishBora/stendhal-lean` (zero-dependency Lean 4 v4.23.0).
-/

namespace StendhalStatements

open Stendhal

-- 1. Universal LFMIS Uniqueness & Spiral Bijection
#check @Stendhal.spiralIdx_spiralCoord
#check @Stendhal.spiralCoord_spiralIdx
#check @Stendhal.lfmis_unique
#check @Stendhal.checkerboard_indep

-- 2. Infinite Family of Orthogonal (a, 0)-Leapers (all a ≥ 1)
#check @Stendhal.orth_eq_lfmis
#check @Stendhal.orthPred_periodic
#check @Stendhal.orthPred_shift_neg

-- 3. Infinite Family of Diagonal (a, a)-Leapers (all a ≥ 1) & Fers (1, 1)
#check @Stendhal.diag_eq_lfmis
#check @Stendhal.fers_eq_even_y
#check @Stendhal.diagPred_periodic
#check @Stendhal.diagPred_flip

-- 4. Unconditional Resolution of OEIS A308885 (1-Player Knight (2, 1))
#check @Stendhal.knight_eq_lfmis
#check @Stendhal.knight_shell_count
#check @Stendhal.knightBoxCount_exact_6m
#check @Stendhal.knight_density_one_third_exact

-- 5. Exact Backward-Degree Bound for OEIS A308884
#check @Stendhal.not_both_earlier
#check @Stendhal.backwardKnightDeg_le_four

-- 6. Multi-Player & Directed-Enmity Stendhal Systems (Paper 2)
#check @Stendhal.spiralCoord_step_unit
#check @Stendhal.spiralCoord_parity
#check @Stendhal.placeAt_spec
#check @Stendhal.placeAt_injective
#check @Stendhal.even_parity_decoupling
#check @Stendhal.k_player_vazir_interlocking
#check @Stendhal.k_player_vazir_odd_empty
#check @Stendhal.source_player_zero_empty

-- 7. First-Quadrant Boustrophedon Spiral & OEIS A392181 Self-Healing Transition (Paper 3)
#check @Stendhal.fqIdx_fqCoord
#check @Stendhal.fqCoord_fqIdx
#check @Stendhal.fqCoord_step_unit
#check @Stendhal.fqCoord_parity
#check @Stendhal.fqLfmis_unique
#check @Stendhal.fq_orth_eq_lfmis
#check @Stendhal.fq_fers_eq_even_y
#check @Stendhal.fq_knight_eq_lfmis
#check @Stendhal.fq_knight_self_healing
#check @Stendhal.fq_knight_shell_count
#check @Stendhal.fq_knight_box_count_exact

-- 8. Trapped (a, b)-Leapers on ℤ² and ℕ² (Paper 4: Dilation, Escape, Transitions, & A316667 Cert)
#check @Stendhal.infiniteWalk_unique
#check @Stendhal.not_both_infinite_and_finite
#check @Stendhal.spiralIdx_scale_lt
#check @Stendhal.z2_infiniteWalk_scale
#check @Stendhal.z2_finiteWalk_scale
#check @Stendhal.z2_orth_escape
#check @Stendhal.fq_orth_escape_odd
#check @Stendhal.fq_orth_escape_even
#check @Stendhal.z2_fers_eq_diamond
#check @Stendhal.z2_diag_escape
#check @Stendhal.fq_diag_trapped_odd
#check @Stendhal.fq_diag_trapped_even
#check @Stendhal.verifyZ2Trapped_sound
#check @Stendhal.verifyFqTrapped_sound
#check @Stendhal.a316667_knight_trapped
#check @Stendhal.scaled_knight_trapped
#check @Stendhal.fq_knight_trapped
#check @Stendhal.fq_camel_trapped
#check @Stendhal.fq_zebra_trapped
#check @Stendhal.fq_giraffe_trapped
#check @Stendhal.fq_antelope_trapped

-- 9. r-Tolerance / Threshold Stendhal on ℤ² and ℕ² (Paper 5)
#check @Stendhal.z2TolLfmis_unique
#check @Stendhal.fqTolLfmis_unique
#check @Stendhal.z2_not_both_earlier_gen
#check @Stendhal.z2_backwardDeg_le_half
#check @Stendhal.z2_tolLfmis_saturates
#check @Stendhal.fq_not_both_earlier_gen
#check @Stendhal.fq_backwardDeg_le_half
#check @Stendhal.fq_tolLfmis_saturates
#check @Stendhal.z2_vazir_tol2_eq
#check @Stendhal.fq_vazir_tol2_eq
#check @Stendhal.fq_fers_tol2_eq
#check @Stendhal.fq_knight_tol2_eq
#check @Stendhal.fq_knight_tol2_self_healing
#check @Stendhal.fq_knight_tol2_shell_count
#check @Stendhal.fq_knight_tol2_box_count_exact

-- 10. Track 2A: Seed-Induced Unjamming, Rectangular-Spiral Trichotomy, & Hexagonal Glinski Rosette (Paper 6)
#check @Stendhal.seededLfmis_unique
#check @Stendhal.seed_m1_m1_eq_even_cb
#check @Stendhal.seed_2_m1_eq_odd_cb
#check @Stendhal.seed_m1_2_eq_odd_cb
#check @Stendhal.rectIdx_rectCoord
#check @Stendhal.rectCoord_rectIdx
#check @Stendhal.rect_knight_ge3_eq
#check @Stendhal.rect_knight_2_eq
#check @Stendhal.r2CumFormula_3m
#check @Stendhal.r2_density_five_twelfths_exact
#check @Stendhal.hexIdx_hexCoord
#check @Stendhal.hexCoord_hexIdx
#check @Stendhal.hex_glinski_3col_indep
#check @Stendhal.hex_glinski_eq_rosette
#check @Stendhal.hexCumFormula_5m
#check @Stendhal.hex_density_seven_twentyfifths_exact

-- 11. Track 1: OEIS A308884 Full 5-Color First-Fit Spiral Knight Coloring (Paper 7)
#check @Stendhal.a308884_eq_cert
#check @Stendhal.a308884_radial_period6
#check @Stendhal.a308884_le_four
#check @Stendhal.a308884_color4_iff
#check @Stendhal.a308884_color4_infinite
#check @Stendhal.a308884_cumulative_partition

-- 12. Track 2C: Rule 110 Turing Universality, All-256 ECA Embedding & P-Completeness (Paper 8)
#check @Stendhal.rule110_nor_decomp
#check @Stendhal.spiralIdx_lt_north_cone
#check @Stendhal.diagIdx_lt_of_step
#check @Stendhal.rule110Adj_symm
#check @Stendhal.rule110Adj_irrefl_and_radius2
#check @Stendhal.rule110BackNbrs_iff
#check @Stendhal.rule110Adj_spiral_causal
#check @Stendhal.rule110_seed_row_init
#check @Stendhal.rule110_spiral_simulation
#check @Stendhal.eca_universal_spiral_simulation
#check @Stendhal.nor_circuit_lfmis_eq

-- ============================================================================
-- Mandatory Non-Vacuity Witnesses (proving all theorem hypotheses are inhabited)
-- ============================================================================

/-- Non-vacuity witness for `orth_eq_lfmis` (Vazir `a = 1`, Satrap `a = 2`, Spehbed `a = 3`). -/
example : lfmis (leaperAdj 1 0) (0, 0) = true := by
  rw [orth_eq_lfmis 1 (by omega)]; decide

example : lfmis (leaperAdj 2 0) (1, 1) = true := by
  rw [orth_eq_lfmis 2 (by omega)]; decide

example : lfmis (leaperAdj 3 0) (2, 0) = false := by
  rw [orth_eq_lfmis 3 (by omega)]; decide

/-- Non-vacuity witness for `diag_eq_lfmis` (Fers `a = 1`, Aspbad `a = 2`). -/
example : lfmis (leaperAdj 1 1) (5, 4) = true := by
  rw [fers_eq_even_y]; decide

example : lfmis (leaperAdj 2 2) (0, 0) = true := by
  rw [diag_eq_lfmis 2 (by omega)]; decide

/-- Non-vacuity witness for `checkerboard_indep` on the Knight `(2, 1)` graph. -/
example : ∀ u v : Int × Int, checkerboard u = true → checkerboard v = true → ¬leaperAdj 2 1 u v :=
  checkerboard_indep 2 1 (by decide)

/-- Non-vacuity witness for `knight_eq_lfmis`, `knight_shell_count`, and `knight_density_one_third_exact`. -/
example : lfmis (leaperAdj 2 1) (0, 0) = true ∧ lfmis (leaperAdj 2 1) (2, 1) = false := by
  rw [knight_eq_lfmis, knight_eq_lfmis]; decide

example : knightShellCount 12 = 51 ∧ knightBoxCount 6 = 53 := by
  exact ⟨(knight_shell_count 2).1 (by omega), knightBoxCount_exact_6m 1 (by omega)⟩

example : 3 * knightBoxCount 6 + 9 * 1 + 1 = (2 * 6 + 1) * (2 * 6 + 1) :=
  knight_density_one_third_exact 1 (by omega)

/-- Non-vacuity witness for `even_parity_decoupling`: heterogeneous 2-player Fers `(1,1)` vs Aspbad `(2,2)`. -/
def fersVsAspbadSys : StendhalSystem where
  k := 2
  hk := by omega
  moves := fun i =>
    if i.val = 0 then [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    else [(2, 2), (2, -2), (-2, 2), (-2, -2)]
  enmity := fun j i => j != i

example : ∀ t : Nat, placeAt fersVsAspbadSys t = t :=
  even_parity_decoupling fersVsAspbadSys (by decide)
    (fun ⟨jv, hjv⟩ ⟨iv, hiv⟩ h => by
      simp only [fersVsAspbadSys, bne_iff_ne, ne_eq, Fin.mk.injEq] at h hjv hiv ⊢
      omega)
    (fun ⟨jv, hjv⟩ m hm => by
      simp only [fersVsAspbadSys] at hjv hm
      rcases (by omega : jv = 0 ∨ jv = 1) with rfl | rfl <;>
        (simp only [↓reduceIte, Nat.one_ne_zero, List.mem_cons, List.not_mem_nil, or_false] at hm;
         rcases hm with rfl | rfl | rfl | rfl <;> decide))

/-- Non-vacuity witness for `k_player_vazir_interlocking`: 3-player symmetric Vazir `(1,0)`. -/
def threePlayerVazirSys : StendhalSystem where
  k := 3
  hk := by omega
  moves := fun _ => [(1, 0), (-1, 0), (0, 1), (0, -1)]
  enmity := fun j i => j != i

example : ∀ t : Nat, placeAt threePlayerVazirSys t = 2 * t :=
  k_player_vazir_interlocking threePlayerVazirSys (by decide)
    (fun _ m hm => by simp [threePlayerVazirSys] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)
    (fun _ => by simp [threePlayerVazirSys])
    (fun j i hne => bne_iff_ne.mpr hne)

/-- Non-vacuity witness for `source_player_zero_empty`: 2-player one-way enmity (Black Vazir → Red Vazir). -/
def oneWayVazirSys : StendhalSystem where
  k := 2
  hk := by omega
  moves := fun _ => [(1, 0), (-1, 0), (0, 1), (0, -1)]
  enmity := fun j i => j.val == 0 && i.val == 1

example : ∀ n : Nat, ∃ t : Nat, t < 2 * (n + 1) ∧ placeAt oneWayVazirSys t = n :=
  source_player_zero_empty oneWayVazirSys ⟨0, by decide⟩ (fun j => by simp [oneWayVazirSys])

/-- Non-vacuity witnesses for First-Quadrant `A392181` self-healing & `(a,0)` / `(1,1)` leapers. -/
example : fqLfmis (fqLeaperAdj 3 0) (3, 3) = true := by
  rw [fq_orth_eq_lfmis 3 (by omega)]; decide

example : fqLfmis (fqLeaperAdj 1 1) (7, 4) = true := by
  rw [fq_fers_eq_even_y]; decide

example : fqLfmis (fqLeaperAdj 2 1) (10, 0) = true ∧ fqLfmis (fqLeaperAdj 2 1) (10, 1) = false := by
  exact ⟨by rw [fq_knight_self_healing 10 0 (by omega)]; decide,
         by rw [fq_knight_self_healing 10 1 (by omega)]; decide⟩

example : 2 * fqKnightBoxCount 10 + 20 = 11 * 11 + 11 % 2 :=
  fq_knight_box_count_exact 10 (by omega)

/-- Non-vacuity witnesses for Track 4 Trapped Leapers (escape, 6/8-step trap, A316667 & scaled knights). -/
example : IsInfiniteGreedyWalk (leaperAdj 3 0) spiralIdx (0, 0) (fun t => scalePt 3 (spiralCoord t)) :=
  z2_orth_escape 3 (by omega)

example : IsInfiniteGreedyWalk (leaperAdj 2 2) spiralIdx (0, 0) (fun t => scalePt 2 (diamondCoord t)) :=
  z2_diag_escape 2 (by omega)

example : IsFiniteTrappedWalk (fqLeaperAdj 3 3) fqIdx (0, 0) 6 (fqDiagOddPath 3) ∧
          fqIdx (fqDiagOddPath 3 6) + 1 = 49 :=
  fq_diag_trapped_odd 3 (by omega) (by decide)

example : IsFiniteTrappedWalk (fqLeaperAdj 2 2) fqIdx (0, 0) 8 (fqDiagEvenPath 2) ∧
          fqIdx (fqDiagEvenPath 2 8) + 1 = 65 :=
  fq_diag_trapped_even 2 (by omega) (by decide)

example : spiralIdx (a316667_knight_pathT.get 2015) + 1 = 2084 :=
  a316667_knight_trapped.2.2

example : scalePt 3 (a316667_knight_pathT.get 2015) = (30, 69) :=
  (scaled_knight_trapped 3 (by omega)).2

/-- Non-vacuity witnesses for Track 5 `r`-Tolerance / Threshold Stendhal. -/
example : z2TolLfmis (symMoveList [(2, 1), (2, -1), (1, 2), (1, -2)]) 5 (10, -7) = true :=
  z2_tolLfmis_saturates [(2, 1), (2, -1), (1, 2), (1, -2)] 5 (by decide) (10, -7)

example : fqTolLfmis (symMoveList [(2, 1), (2, -1), (1, 2), (1, -2)]) 5 (10, 7) = true :=
  fq_tolLfmis_saturates [(2, 1), (2, -1), (1, 2), (1, -2)] 5 (by decide) (10, 7)

example : z2TolLfmis tolVazirMoves 2 (3, 0) = true ∧ z2TolLfmis tolVazirMoves 2 (-3, 0) = false := by
  rw [z2_vazir_tol2_eq, z2_vazir_tol2_eq]; decide

example : fqTolLfmis tolVazirMoves 2 (5, 0) = true ∧ fqTolLfmis tolFersMoves 2 (5, 5) = true := by
  rw [fq_vazir_tol2_eq, fq_fers_tol2_eq]; decide

example : fqTolLfmis tolKnightMoves 2 (10, 0) = false ∧ fqTolLfmis tolKnightMoves 2 (10, 1) = true := by
  exact ⟨by rw [fq_knight_tol2_self_healing 10 0 (by omega)]; decide,
         by rw [fq_knight_tol2_self_healing 10 1 (by omega)]; decide⟩

example : 2 * fqKnightTol2BoxCount 10 + 11 % 2 = 11 * 11 + 8 :=
  fq_knight_tol2_box_count_exact 10 (by omega)

/-- Non-vacuity witnesses for Track 2A (1-knight seed unjamming, rectangular spiral trichotomy, & hexagonal Glinski rosette). -/
example : seededLfmis knightAdjB [(-1, -1)] (10, 4) = true ∧
          seededLfmis knightAdjB [(-1, -1)] (10, 5) = false := by
  rw [seed_m1_m1_eq_even_cb, seed_m1_m1_eq_even_cb]; decide

example : seededLfmis knightAdjB [(2, -1)] (10, 5) = true ∧
          seededLfmis knightAdjB [(-1, 2)] (10, 5) = true := by
  rw [seed_2_m1_eq_odd_cb, seed_m1_2_eq_odd_cb]; decide

example : rectLfmis 3 knightAdjB (10, 6) = true ∧ rectLfmis 7 knightAdjB (10, 5) = false := by
  rw [rect_knight_ge3_eq 3 (by omega), rect_knight_ge3_eq 7 (by omega)]; decide

example : rectLfmis 2 knightAdjB (-5, -5) = true ∧ rectLfmis 2 knightAdjB (4, 0) = true ∧
          12 * r2CumFormula (3 * 5) + 30 * 5 = 5 * ((6 * 5 + 1) * (6 * 5 + 2)) + 26 := by
  refine ⟨by rw [rect_knight_2_eq]; decide, by rw [rect_knight_2_eq]; decide,
          r2_density_five_twelfths_exact 5 (by omega)⟩

example : hexLfmis glinskiAdj (5, 0) = true ∧ hexLfmis glinskiAdj (2, 0) = false ∧
          25 * hexCumFormula (5 * 4) = 7 * (1 + 3 * (5 * 4) * (5 * 4 + 1)) + 120 * 4 + 18 := by
  refine ⟨by rw [hex_glinski_eq_rosette]; decide, by rw [hex_glinski_eq_rosette]; decide,
          hex_density_seven_twentyfifths_exact 4⟩

/-- Non-vacuity witnesses for Track 1 (OEIS `A308884` full 5-color First-Fit spiral knight coloring). -/
example : a308884 (0, 0) = 0 ∧ a308884 (2, 1) = 1 ∧ a308884 (62, 4) = 4 ∧ a308884 (100, 100) ≤ 4 := by
  refine ⟨by rw [a308884_eq_cert _ (by decide)]; decide,
          by rw [a308884_eq_cert _ (by decide)]; decide,
          a308884_color4_infinite 10 (by omega),
          a308884_le_four (100, 100)⟩

example : a308884 (40, 35) = a308884 (34, 29) :=
  a308884_radial_period6 (40, 35) (by decide)

example : (48 * 5 * 5 + 5 * 5) + (48 * 5 * 5 - 4 * 5 + 1) + (32 * 5 * 5 + 11 * 5 - 9) +
          (16 * 5 * 5 + 5 * 5 + 15) + (7 * 5 - 6) = (12 * 5 + 1) * (12 * 5 + 1) :=
  (a308884_cumulative_partition 5 (by omega)).1

/-- Non-vacuity witnesses for Track 2C (Rule 110 4-species radius-2 spiral LFMIS, all-256 ECA, & NOR-circuit). -/
example : spiralRule110 3 (fun x => x == 0) (0, 20) = ecaIter rule110 (fun x => x == 0) 2 0 :=
  rule110_spiral_simulation 3 (fun x => x == 0) 2 0 (by decide)

example : spiralEca (fun a _ c => a != c) 2 (fun x => x == 0) (0, 40) =
          ecaIter (fun a _ c => a != c) (fun x => x == 0) 2 0 :=
  eca_universal_spiral_simulation (fun a _ c => a != c) 2 (fun x => x == 0) 2 0 (by decide)

/-- Concrete 3-gate NOR circuit (`gate 2 = NOR(gate 0, gate 1)`). -/
def sampleNorCircuit : NorCircuit where
  n := 3
  pred := fun i => if i == 2 then [0, 1] else []
  dag := fun i j hj => by
    by_cases h : (i == 2) = true
    · simp only [h, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hj
      simp only [beq_iff_eq] at h; omega
    · rw [if_neg h] at hj; cases hj

example : lfmisNorCircuit sampleNorCircuit (fun _ => false) 2 = true := by
  have h0 : evalNorCircuit sampleNorCircuit (fun _ => false) 0 = false := by rw [evalNorCircuit]; rfl
  have h1 : evalNorCircuit sampleNorCircuit (fun _ => false) 1 = false := by rw [evalNorCircuit]; rfl
  rw [nor_circuit_lfmis_eq, evalNorCircuit]
  have hp2 : sampleNorCircuit.pred 2 = [0, 1] := rfl
  rw [hp2]
  simp only [List.any_cons, List.any_nil, Bool.or_false,
             show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, ↓reduceDIte, h0, h1]; rfl

-- ============================================================================
-- Axiom Audit (must be standard axioms only: no `Lean.ofReduceBool`, no `sorryAx`)
-- ============================================================================

#print axioms Stendhal.spiralIdx_spiralCoord
#print axioms Stendhal.lfmis_unique
#print axioms Stendhal.checkerboard_indep
#print axioms Stendhal.orth_eq_lfmis
#print axioms Stendhal.orthPred_shift_neg
#print axioms Stendhal.diag_eq_lfmis
#print axioms Stendhal.fers_eq_even_y
#print axioms Stendhal.knight_eq_lfmis
#print axioms Stendhal.knight_shell_count
#print axioms Stendhal.knightBoxCount_exact_6m
#print axioms Stendhal.knight_density_one_third_exact
#print axioms Stendhal.backwardKnightDeg_le_four
#print axioms Stendhal.spiralCoord_step_unit
#print axioms Stendhal.spiralCoord_parity
#print axioms Stendhal.placeAt_spec
#print axioms Stendhal.placeAt_injective
#print axioms Stendhal.even_parity_decoupling
#print axioms Stendhal.k_player_vazir_interlocking
#print axioms Stendhal.k_player_vazir_odd_empty
#print axioms Stendhal.source_player_zero_empty
#print axioms Stendhal.fqIdx_fqCoord
#print axioms Stendhal.fqCoord_step_unit
#print axioms Stendhal.fqCoord_parity
#print axioms Stendhal.fqLfmis_unique
#print axioms Stendhal.fq_orth_eq_lfmis
#print axioms Stendhal.fq_fers_eq_even_y
#print axioms Stendhal.fq_knight_eq_lfmis
#print axioms Stendhal.fq_knight_self_healing
#print axioms Stendhal.fq_knight_shell_count
#print axioms Stendhal.fq_knight_box_count_exact
#print axioms Stendhal.spiralIdx_scale_lt
#print axioms Stendhal.z2_infiniteWalk_scale
#print axioms Stendhal.z2_finiteWalk_scale
#print axioms Stendhal.z2_orth_escape
#print axioms Stendhal.fq_orth_escape_odd
#print axioms Stendhal.fq_orth_escape_even
#print axioms Stendhal.z2_fers_eq_diamond
#print axioms Stendhal.z2_diag_escape
#print axioms Stendhal.fq_diag_trapped_odd
#print axioms Stendhal.fq_diag_trapped_even
#print axioms Stendhal.a316667_knight_trapped
#print axioms Stendhal.scaled_knight_trapped
#print axioms Stendhal.fq_knight_trapped
#print axioms Stendhal.fq_camel_trapped
#print axioms Stendhal.fq_zebra_trapped
#print axioms Stendhal.fq_giraffe_trapped
#print axioms Stendhal.fq_antelope_trapped
#print axioms Stendhal.z2TolLfmis_unique
#print axioms Stendhal.fqTolLfmis_unique
#print axioms Stendhal.z2_not_both_earlier_gen
#print axioms Stendhal.z2_backwardDeg_le_half
#print axioms Stendhal.z2_tolLfmis_saturates
#print axioms Stendhal.fq_not_both_earlier_gen
#print axioms Stendhal.fq_backwardDeg_le_half
#print axioms Stendhal.fq_tolLfmis_saturates
#print axioms Stendhal.z2_vazir_tol2_eq
#print axioms Stendhal.fq_vazir_tol2_eq
#print axioms Stendhal.fq_fers_tol2_eq
#print axioms Stendhal.fq_knight_tol2_eq
#print axioms Stendhal.fq_knight_tol2_self_healing
#print axioms Stendhal.fq_knight_tol2_shell_count
#print axioms Stendhal.fq_knight_tol2_box_count_exact
#print axioms Stendhal.seededLfmis_unique
#print axioms Stendhal.seed_m1_m1_eq_even_cb
#print axioms Stendhal.seed_2_m1_eq_odd_cb
#print axioms Stendhal.seed_m1_2_eq_odd_cb
#print axioms Stendhal.rectIdx_rectCoord
#print axioms Stendhal.rectCoord_rectIdx
#print axioms Stendhal.rect_knight_ge3_eq
#print axioms Stendhal.rect_knight_2_eq
#print axioms Stendhal.r2CumFormula_3m
#print axioms Stendhal.r2_density_five_twelfths_exact
#print axioms Stendhal.hexIdx_hexCoord
#print axioms Stendhal.hexCoord_hexIdx
#print axioms Stendhal.hex_glinski_3col_indep
#print axioms Stendhal.hex_glinski_eq_rosette
#print axioms Stendhal.hexCumFormula_5m
#print axioms Stendhal.hex_density_seven_twentyfifths_exact
#print axioms Stendhal.a308884_eq_cert
#print axioms Stendhal.a308884_radial_period6
#print axioms Stendhal.a308884_le_four
#print axioms Stendhal.a308884_color4_iff
#print axioms Stendhal.a308884_color4_infinite
#print axioms Stendhal.a308884_cumulative_partition
#print axioms Stendhal.rule110_nor_decomp
#print axioms Stendhal.spiralIdx_lt_north_cone
#print axioms Stendhal.diagIdx_lt_of_step
#print axioms Stendhal.rule110Adj_symm
#print axioms Stendhal.rule110Adj_irrefl_and_radius2
#print axioms Stendhal.rule110BackNbrs_iff
#print axioms Stendhal.rule110Adj_spiral_causal
#print axioms Stendhal.rule110_seed_row_init
#print axioms Stendhal.rule110_spiral_simulation
#print axioms Stendhal.eca_universal_spiral_simulation
#print axioms Stendhal.nor_circuit_lfmis_eq

end StendhalStatements
