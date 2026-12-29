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

end StendhalStatements
