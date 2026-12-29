import Stendhal.Spiral

/-
Stendhal.LFMIS

Lexicographically First Maximal Independent Set (LFMIS) on `ℤ × ℤ` under the square spiral
well-ordering `spiralIdx`, together with the universal uniqueness characterization and
general `(a, b)`-leaper adjacency.
-/

namespace Stendhal

/-- Symmetric `(a, b)`-leaper adjacency on `ℤ × ℤ`. -/
def leaperAdj (a b : Nat) (u v : Int × Int) : Prop :=
  let dx := (u.1 - v.1).natAbs
  let dy := (u.2 - v.2).natAbs
  (dx = a ∧ dy = b) ∨ (dx = b ∧ dy = a)

instance (a b : Nat) (u v : Int × Int) : Decidable (leaperAdj a b u v) := by
  unfold leaperAdj
  infer_instance

theorem leaperAdj_symm (a b : Nat) {u v : Int × Int} (h : leaperAdj a b u v) :
    leaperAdj a b v u := by
  unfold leaperAdj at *
  have h1 : (v.1 - u.1).natAbs = (u.1 - v.1).natAbs := by omega
  have h2 : (v.2 - u.2).natAbs = (u.2 - v.2).natAbs := by omega
  rw [h1, h2]
  exact h

/-- Decidable check: does `n` have an earlier `Adj`-neighbor already placed by `f`? -/
def hasEarlierNeighbor (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj]
    (n : Nat) (f : ∀ m < n, Bool) : Bool :=
  let rec go (m : Nat) (hm : m ≤ n) : Bool :=
    match m with
    | 0 => false
    | m' + 1 =>
      if f m' (by omega) && decide (Adj (spiralCoord m') (spiralCoord n)) then true
      else go m' (by omega)
  go n (Nat.le_refl n)

theorem hasEarlierNeighbor_go_true (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj]
    (n : Nat) (f : ∀ m < n, Bool) :
    ∀ (m : Nat) (hm : m ≤ n),
      hasEarlierNeighbor.go Adj n f m hm = true ↔
      ∃ j : Nat, ∃ hj : j < m, f j (by omega) = true ∧ Adj (spiralCoord j) (spiralCoord n) := by
  intro m hm
  induction m with
  | zero =>
    simp [hasEarlierNeighbor.go]
  | succ m' ih =>
    unfold hasEarlierNeighbor.go
    by_cases hcond : (f m' (by omega) && decide (Adj (spiralCoord m') (spiralCoord n))) = true
    · simp only [hcond, ↓reduceIte, true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨m', Nat.lt_succ_self m', hcond.1, hcond.2⟩
    · rw [if_neg hcond]
      rw [ih (by omega)]
      constructor
      · rintro ⟨j, hj, hf, hadj⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hf, hadj⟩
      · rintro ⟨j, hj, hf, hadj⟩
        by_cases hjm : j = m'
        · subst hjm
          exfalso
          apply hcond
          simp [hf, hadj]
        · exact ⟨j, by omega, hf, hadj⟩

theorem hasEarlierNeighbor_eq_true (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj]
    (n : Nat) (f : ∀ m < n, Bool) :
    hasEarlierNeighbor Adj n f = true ↔
    ∃ j : Nat, ∃ hj : j < n, f j hj = true ∧ Adj (spiralCoord j) (spiralCoord n) :=
  hasEarlierNeighbor_go_true Adj n f n (Nat.le_refl n)

/-- The Lexicographically First Maximal Independent Set (LFMIS) indexed by spiral index `n : ℕ`. -/
noncomputable def lfmisIdx (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj] : Nat → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n rec =>
    !hasEarlierNeighbor Adj n rec)

/-- The LFMIS on `ℤ × ℤ` under the square spiral ordering. -/
noncomputable def lfmis (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj] (p : Int × Int) : Bool :=
  lfmisIdx Adj (spiralIdx p)

theorem lfmisIdx_eq (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj] (n : Nat) :
    lfmisIdx Adj n = !hasEarlierNeighbor Adj n (fun m _ => lfmisIdx Adj m) := by
  unfold lfmisIdx
  exact WellFounded.fix_eq Nat.lt_wfRel.wf _ n

theorem lfmisIdx_eq_false_iff (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj] (n : Nat) :
    lfmisIdx Adj n = false ↔
    ∃ j : Nat, j < n ∧ lfmisIdx Adj j = true ∧ Adj (spiralCoord j) (spiralCoord n) := by
  rw [lfmisIdx_eq]
  simp only [Bool.not_eq_false', hasEarlierNeighbor_eq_true]
  constructor
  · rintro ⟨j, hj, hf, hadj⟩; exact ⟨j, hj, hf, hadj⟩
  · rintro ⟨j, hj, hf, hadj⟩; exact ⟨j, hj, hf, hadj⟩

/-- **Theorem A (Universal Uniqueness Characterization of LFMIS):**
Any Boolean predicate `P : ℤ × ℤ → Bool` that is an independent set for `Adj` and
backward-dominating under `spiralIdx` equals `lfmis Adj` at every lattice point `(x, y) ∈ ℤ × ℤ`. -/
theorem lfmis_unique (Adj : Int × Int → Int × Int → Prop) [DecidableRel Adj]
    (P : Int × Int → Bool)
    (hIndep : ∀ u v : Int × Int, P u = true → P v = true → ¬Adj u v)
    (hDom : ∀ u : Int × Int, P u = false →
      ∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ Adj v u ∧ P v = true) :
    ∀ p : Int × Int, lfmis Adj p = P p := by
  have hIdx : ∀ n : Nat, lfmisIdx Adj n = P (spiralCoord n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases hP : P (spiralCoord n)
      · -- P (spiralCoord n) = false
        obtain ⟨v, hv_lt, hv_adj, hv_P⟩ := hDom (spiralCoord n) hP
        rw [spiralIdx_spiralCoord] at hv_lt
        have hlv : lfmisIdx Adj (spiralIdx v) = true := by
          rw [ih (spiralIdx v) hv_lt, spiralCoord_spiralIdx, hv_P]
        have hf : lfmisIdx Adj n = false := (lfmisIdx_eq_false_iff Adj n).mpr
          ⟨spiralIdx v, hv_lt, hlv, by rw [spiralCoord_spiralIdx]; exact hv_adj⟩
        exact hf
      · -- P (spiralCoord n) = true
        cases hL : lfmisIdx Adj n
        · exfalso
          obtain ⟨j, hj_lt, hj_L, hj_adj⟩ := (lfmisIdx_eq_false_iff Adj n).mp hL
          have hj_P : P (spiralCoord j) = true := by rw [← ih j hj_lt]; exact hj_L
          exact hIndep (spiralCoord j) (spiralCoord n) hj_P hP hj_adj
        · rfl
  intro p
  unfold lfmis
  rw [hIdx (spiralIdx p), spiralCoord_spiralIdx]

/-- **Bipartite Checkerboard Independent Set:** Whenever `a + b` is odd, the checkerboard
`((x + y) % 2 == 0)` is an independent set of `leaperAdj a b` of density `1/2`. -/
def checkerboard (p : Int × Int) : Bool :=
  (p.1 + p.2) % 2 == 0

theorem checkerboard_indep (a b : Nat) (hodd : (a + b) % 2 = 1) :
    ∀ u v : Int × Int, checkerboard u = true → checkerboard v = true → ¬leaperAdj a b u v := by
  intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
  simp only [checkerboard, beq_iff_eq] at hu hv
  unfold leaperAdj at hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

end Stendhal
