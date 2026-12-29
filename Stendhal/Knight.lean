import Stendhal.LFMIS

/-
Stendhal.Knight

Unconditional resolution of N. J. A. Sloane's Feb 6, 2026 open question on OEIS A308885
(1-player greedy knight placement on the counterclockwise square spiral):

1. `knight_eq_lfmis`: For EVERY `(x, y) ∈ ℤ × ℤ`, `lfmis (leaperAdj 2 1) (x, y) = knightPred (x, y)`,
   where `knightPred` consists of four shifted copies of a single 6 × 6 periodic crystal `T0`
   (density 12/36 = 1/3), four period-6 1D axis seams, and a 53-knight finite core in `[-6, 6]²`.
2. `knight_shell_count`: Exact period-6 closed-form shell count for all `k ≥ 7`, proving that
   A308885 locks into exact periodicity at shell 7 and never turns chaotic.
3. `knight_density_one_third`: Exact cumulative box-count bound establishing asymptotic
   jamming density `1/3` (strict spiral jamming loss compared to the bipartite density `1/2`).
-/

namespace Stendhal

/-- The fundamental 6 × 6 periodic knight crystal `T0` (12 occupied cells per 36 = density 1/3). -/
def knightT0 (x y : Int) : Bool :=
  let rx := x % 6
  let ry := y % 6
  if ry == 0 then rx == 0 || rx == 1 || rx == 3 || rx == 5
  else if ry == 1 || ry == 5 then rx == 0
  else if ry == 2 || ry == 4 then rx == 3
  else rx == 0 || rx == 2 || rx == 3 || rx == 4

/-- The 53 occupied cells of `A308885` inside the finite core `[-6, 6]²`. -/
def knightCore (x y : Int) : Bool :=
  match y with
  | -6 => x == -6 || x == 0 || x == 3 || x == 5 || x == 6
  | -5 => x == -6 || x == -5 || x == -3 || x == -1 || x == 0 || x == 6
  | -4 => x == -6 || x == 3
  | -3 => x == -3 || x == 2 || x == 3 || x == 4 || x == 6
  | -2 => x == -6 || x == -4 || x == -3 || x == -2 || x == 3
  | -1 => x == -3 || x == 6
  |  0 => x == -6 || x == 0 || x == 1 || x == 6
  |  1 => x == -6 || x == 0 || x == 1
  |  2 => x == -3 || x == 4
  |  3 => x == -6 || x == -4 || x == -3 || x == -2 || x == 3 || x == 4 || x == 5
  |  4 => x == -3 || x == 4
  |  5 => x == -6 || x == 0 || x == 1
  |  6 => x == -6 || x == -5 || x == -3 || x == 0 || x == 1 || x == 4 || x == 6
  | _  => false

/-- Exact closed-form piecewise mod-6 predicate for `A308885` on all of `ℤ × ℤ`. -/
def knightPred (p : Int × Int) : Bool :=
  let x := p.1
  let y := p.2
  if shell p ≤ 6 then knightCore x y
  else if x ≥ 2 ∧ y ≥ 3 then knightT0 (x - 1) y
  else if x ≤ -1 ∧ y ≥ 1 then knightT0 x y
  else if x ≤ -1 ∧ y ≤ -1 then knightT0 x (y - 1)
  else if x ≥ 3 ∧ y ≤ -1 then knightT0 x y
  else if (x = 0 ∨ x = 1) ∧ y ≥ 7 then (y % 3) == 0
  else if x = 0 ∧ y ≤ -7 then
    let ry := y % 6
    ry == 0 || ry == 1 || ry == 2 || ry == 4
  else if (x = 1 ∨ x = 2) ∧ y ≤ -7 then false
  else if x ≥ 7 ∧ y = 0 then
    let rx := x % 6
    rx == 0 || rx == 1 || rx == 3 || rx == 5
  else if x ≥ 7 ∧ (y = 1 ∨ y = 2) then false
  else (x % 6) == 0

/-- The 8 knight displacement vectors. -/
def knightMoves : List (Int × Int) :=
  [(2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)]

private theorem knightT0_shift_x (x y : Int) : knightT0 (x + 6) y = knightT0 x y := by
  unfold knightT0; dsimp only
  have h : (x + 6) % 6 = x % 6 := Int.add_emod_right x 6
  rw [h]

private theorem knightT0_shift_y (x y : Int) : knightT0 x (y + 6) = knightT0 x y := by
  unfold knightT0; dsimp only
  have h : (y + 6) % 6 = y % 6 := Int.add_emod_right y 6
  rw [h]

/-- Shift invariance of `knightPred` along `+x` for `x ≥ 7`. -/
theorem knightPred_shift_x_pos (x y : Int) (hx : x ≥ 7) :
    knightPred (x + 6, y) = knightPred (x, y) := by
  unfold knightPred; dsimp only
  have hsh1 : ¬(shell (x + 6, y) ≤ 6) := by simp only [shell]; omega
  have hsh2 : ¬(shell (x, y) ≤ 6) := by simp only [shell]; omega
  rw [if_neg hsh1, if_neg hsh2]
  by_cases hy3 : y ≥ 3
  · rw [if_pos (⟨by omega, hy3⟩ : x + 6 ≥ 2 ∧ y ≥ 3), if_pos (⟨by omega, hy3⟩ : x ≥ 2 ∧ y ≥ 3)]
    have heq : x + 6 - 1 = (x - 1) + 6 := by omega
    rw [heq, knightT0_shift_x]
  · rw [if_neg (by omega : ¬(x + 6 ≥ 2 ∧ y ≥ 3)), if_neg (by omega : ¬(x ≥ 2 ∧ y ≥ 3))]
    rw [if_neg (by omega : ¬(x + 6 ≤ -1 ∧ y ≥ 1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≥ 1))]
    rw [if_neg (by omega : ¬(x + 6 ≤ -1 ∧ y ≤ -1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≤ -1))]
    by_cases hym1 : y ≤ -1
    · rw [if_pos (⟨by omega, hym1⟩ : x + 6 ≥ 3 ∧ y ≤ -1), if_pos (⟨by omega, hym1⟩ : x ≥ 3 ∧ y ≤ -1), knightT0_shift_x]
    · rw [if_neg (by omega : ¬(x + 6 ≥ 3 ∧ y ≤ -1)), if_neg (by omega : ¬(x ≥ 3 ∧ y ≤ -1))]
      rw [if_neg (by omega : ¬((x + 6 = 0 ∨ x + 6 = 1) ∧ y ≥ 7)), if_neg (by omega : ¬((x = 0 ∨ x = 1) ∧ y ≥ 7))]
      rw [if_neg (by omega : ¬(x + 6 = 0 ∧ y ≤ -7)), if_neg (by omega : ¬(x = 0 ∧ y ≤ -7))]
      rw [if_neg (by omega : ¬((x + 6 = 1 ∨ x + 6 = 2) ∧ y ≤ -7)), if_neg (by omega : ¬((x = 1 ∨ x = 2) ∧ y ≤ -7))]
      by_cases hy0 : y = 0
      · subst hy0
        rw [if_pos (⟨by omega, rfl⟩ : x + 6 ≥ 7 ∧ (0 : Int) = 0), if_pos (⟨by omega, rfl⟩ : x ≥ 7 ∧ (0 : Int) = 0)]
        rw [Int.add_emod_right]
      · rw [if_neg (by omega : ¬(x + 6 ≥ 7 ∧ y = 0)), if_neg (by omega : ¬(x ≥ 7 ∧ y = 0))]
        rw [if_pos (by omega : x + 6 ≥ 7 ∧ (y = 1 ∨ y = 2)), if_pos (by omega : x ≥ 7 ∧ (y = 1 ∨ y = 2))]

/-- Shift invariance of `knightPred` along `-x` for `x ≤ -7`. -/
theorem knightPred_shift_x_neg (x y : Int) (hx : x ≤ -7) :
    knightPred (x - 6, y) = knightPred (x, y) := by
  have hmod : (x - 6) % 6 = x % 6 := by
    have h1 := Int.add_emod_right (x - 6) 6
    have h2 : x - 6 + 6 = x := by omega
    rw [h2] at h1; exact h1.symm
  have hT0 : knightT0 (x - 6) y = knightT0 x y := by
    have h1 := knightT0_shift_x (x - 6) y
    have h2 : x - 6 + 6 = x := by omega
    rw [h2] at h1; exact h1.symm
  have hT0' : knightT0 (x - 6) (y - 1) = knightT0 x (y - 1) := by
    have h1 := knightT0_shift_x (x - 6) (y - 1)
    have h2 : x - 6 + 6 = x := by omega
    rw [h2] at h1; exact h1.symm
  unfold knightPred; dsimp only
  have hsh1 : ¬(shell (x - 6, y) ≤ 6) := by simp only [shell]; omega
  have hsh2 : ¬(shell (x, y) ≤ 6) := by simp only [shell]; omega
  rw [if_neg hsh1, if_neg hsh2]
  rw [if_neg (by omega : ¬(x - 6 ≥ 2 ∧ y ≥ 3)), if_neg (by omega : ¬(x ≥ 2 ∧ y ≥ 3))]
  by_cases hy1 : y ≥ 1
  · rw [if_pos (⟨by omega, hy1⟩ : x - 6 ≤ -1 ∧ y ≥ 1), if_pos (⟨by omega, hy1⟩ : x ≤ -1 ∧ y ≥ 1), hT0]
  · rw [if_neg (by omega : ¬(x - 6 ≤ -1 ∧ y ≥ 1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≥ 1))]
    by_cases hym1 : y ≤ -1
    · rw [if_pos (⟨by omega, hym1⟩ : x - 6 ≤ -1 ∧ y ≤ -1), if_pos (⟨by omega, hym1⟩ : x ≤ -1 ∧ y ≤ -1), hT0']
    · rw [if_neg (by omega : ¬(x - 6 ≤ -1 ∧ y ≤ -1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≤ -1))]
      rw [if_neg (by omega : ¬(x - 6 ≥ 3 ∧ y ≤ -1)), if_neg (by omega : ¬(x ≥ 3 ∧ y ≤ -1))]
      rw [if_neg (by omega : ¬((x - 6 = 0 ∨ x - 6 = 1) ∧ y ≥ 7)), if_neg (by omega : ¬((x = 0 ∨ x = 1) ∧ y ≥ 7))]
      rw [if_neg (by omega : ¬(x - 6 = 0 ∧ y ≤ -7)), if_neg (by omega : ¬(x = 0 ∧ y ≤ -7))]
      rw [if_neg (by omega : ¬((x - 6 = 1 ∨ x - 6 = 2) ∧ y ≤ -7)), if_neg (by omega : ¬((x = 1 ∨ x = 2) ∧ y ≤ -7))]
      rw [if_neg (by omega : ¬(x - 6 ≥ 7 ∧ y = 0)), if_neg (by omega : ¬(x ≥ 7 ∧ y = 0))]
      rw [if_neg (by omega : ¬(x - 6 ≥ 7 ∧ (y = 1 ∨ y = 2))), if_neg (by omega : ¬(x ≥ 7 ∧ (y = 1 ∨ y = 2)))]
      rw [hmod]

/-- Shift invariance of `knightPred` along `+y` for `y ≥ 7`. -/
theorem knightPred_shift_y_pos (x y : Int) (hy : y ≥ 7) :
    knightPred (x, y + 6) = knightPred (x, y) := by
  unfold knightPred; dsimp only
  have hsh1 : ¬(shell (x, y + 6) ≤ 6) := by simp only [shell]; omega
  have hsh2 : ¬(shell (x, y) ≤ 6) := by simp only [shell]; omega
  rw [if_neg hsh1, if_neg hsh2]
  by_cases hx2 : x ≥ 2
  · rw [if_pos (⟨hx2, by omega⟩ : x ≥ 2 ∧ y + 6 ≥ 3), if_pos (⟨hx2, by omega⟩ : x ≥ 2 ∧ y ≥ 3), knightT0_shift_y]
  · rw [if_neg (by omega : ¬(x ≥ 2 ∧ y + 6 ≥ 3)), if_neg (by omega : ¬(x ≥ 2 ∧ y ≥ 3))]
    by_cases hxm1 : x ≤ -1
    · rw [if_pos (⟨hxm1, by omega⟩ : x ≤ -1 ∧ y + 6 ≥ 1), if_pos (⟨hxm1, by omega⟩ : x ≤ -1 ∧ y ≥ 1), knightT0_shift_y]
    · rw [if_neg (by omega : ¬(x ≤ -1 ∧ y + 6 ≥ 1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≥ 1))]
      rw [if_neg (by omega : ¬(x ≤ -1 ∧ y + 6 ≤ -1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≤ -1))]
      rw [if_neg (by omega : ¬(x ≥ 3 ∧ y + 6 ≤ -1)), if_neg (by omega : ¬(x ≥ 3 ∧ y ≤ -1))]
      rw [if_pos (by omega : (x = 0 ∨ x = 1) ∧ y + 6 ≥ 7), if_pos (by omega : (x = 0 ∨ x = 1) ∧ y ≥ 7)]
      have h3 : (y + 6) % 3 = y % 3 := by omega
      rw [h3]

/-- Shift invariance of `knightPred` along `-y` for `y ≤ -7`. -/
theorem knightPred_shift_y_neg (x y : Int) (hy : y ≤ -7) :
    knightPred (x, y - 6) = knightPred (x, y) := by
  have hmod : (y - 6) % 6 = y % 6 := by
    have h1 := Int.add_emod_right (y - 6) 6
    have h2 : y - 6 + 6 = y := by omega
    rw [h2] at h1; exact h1.symm
  have hT0 : knightT0 x (y - 6) = knightT0 x y := by
    have h1 := knightT0_shift_y x (y - 6)
    have h2 : y - 6 + 6 = y := by omega
    rw [h2] at h1; exact h1.symm
  have hT0' : knightT0 x (y - 6 - 1) = knightT0 x (y - 1) := by
    have h1 := knightT0_shift_y x (y - 6 - 1)
    have h2 : y - 6 - 1 + 6 = y - 1 := by omega
    rw [h2] at h1; exact h1.symm
  unfold knightPred; dsimp only
  have hsh1 : ¬(shell (x, y - 6) ≤ 6) := by simp only [shell]; omega
  have hsh2 : ¬(shell (x, y) ≤ 6) := by simp only [shell]; omega
  rw [if_neg hsh1, if_neg hsh2]
  rw [if_neg (by omega : ¬(x ≥ 2 ∧ y - 6 ≥ 3)), if_neg (by omega : ¬(x ≥ 2 ∧ y ≥ 3))]
  rw [if_neg (by omega : ¬(x ≤ -1 ∧ y - 6 ≥ 1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≥ 1))]
  by_cases hxm1 : x ≤ -1
  · rw [if_pos (⟨hxm1, by omega⟩ : x ≤ -1 ∧ y - 6 ≤ -1), if_pos (⟨hxm1, by omega⟩ : x ≤ -1 ∧ y ≤ -1), hT0']
  · rw [if_neg (by omega : ¬(x ≤ -1 ∧ y - 6 ≤ -1)), if_neg (by omega : ¬(x ≤ -1 ∧ y ≤ -1))]
    by_cases hx3 : x ≥ 3
    · rw [if_pos (⟨hx3, by omega⟩ : x ≥ 3 ∧ y - 6 ≤ -1), if_pos (⟨hx3, by omega⟩ : x ≥ 3 ∧ y ≤ -1), hT0]
    · rw [if_neg (by omega : ¬(x ≥ 3 ∧ y - 6 ≤ -1)), if_neg (by omega : ¬(x ≥ 3 ∧ y ≤ -1))]
      rw [if_neg (by omega : ¬((x = 0 ∨ x = 1) ∧ y - 6 ≥ 7)), if_neg (by omega : ¬((x = 0 ∨ x = 1) ∧ y ≥ 7))]
      by_cases hx0 : x = 0
      · subst hx0
        rw [if_pos (⟨rfl, by omega⟩ : (0 : Int) = 0 ∧ y - 6 ≤ -7), if_pos (⟨rfl, by omega⟩ : (0 : Int) = 0 ∧ y ≤ -7), hmod]
      · rw [if_neg (by omega : ¬(x = 0 ∧ y - 6 ≤ -7)), if_neg (by omega : ¬(x = 0 ∧ y ≤ -7))]
        rw [if_pos (by omega : (x = 1 ∨ x = 2) ∧ y - 6 ≤ -7), if_pos (by omega : (x = 1 ∨ x = 2) ∧ y ≤ -7)]

-- Finite-box checkers (pure kernel `decide`, zero `native_decide`)
private def checkIndepAt (x y : Int) : Bool :=
  !knightPred (x, y) ||
  knightMoves.all (fun m => !knightPred (x + m.1, y + m.2))

private def checkBoxIndep (r : Nat) : Bool :=
  (List.range (2 * r + 1)).all fun i =>
    (List.range (2 * r + 1)).all fun j =>
      checkIndepAt ((i : Int) - (r : Int)) ((j : Int) - (r : Int))

private theorem checkBoxIndep_14 : checkBoxIndep 14 = true := by decide

private theorem indepAt_of_box14 (x y : Int) (hx : -14 ≤ x ∧ x ≤ 14) (hy : -14 ≤ y ∧ y ≤ 14) :
    checkIndepAt x y = true := by
  have h := checkBoxIndep_14
  unfold checkBoxIndep at h
  simp only [List.all_eq_true] at h
  have hi : (x + 14).toNat ∈ List.range (2 * 14 + 1) := List.mem_range.mpr (by omega)
  have hj : (y + 14).toNat ∈ List.range (2 * 14 + 1) := List.mem_range.mpr (by omega)
  have hxy := h _ hi _ hj
  have hx' : ((x + 14).toNat : Int) - ((14 : Nat) : Int) = x := by omega
  have hy' : ((y + 14).toNat : Int) - ((14 : Nat) : Int) = y := by omega
  rw [hx', hy'] at hxy
  exact hxy

private theorem checkIndepAt_all : ∀ x y : Int, checkIndepAt x y = true := by
  intro x y
  -- Strong induction on x.natAbs + y.natAbs
  suffices h : ∀ s : Nat, ∀ x y : Int, x.natAbs + y.natAbs = s → checkIndepAt x y = true from
    h (x.natAbs + y.natAbs) x y rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hs
    by_cases hx1 : x ≥ 15
    · have hsub := ih ((x - 6).natAbs + y.natAbs) (by omega) (x - 6) y rfl
      have hsame : checkIndepAt x y = checkIndepAt (x - 6) y := by
        unfold checkIndepAt knightMoves
        have h0 : knightPred (x, y) = knightPred (x - 6, y) := by
          have := knightPred_shift_x_pos (x - 6) y (by omega)
          have heq : x - 6 + 6 = x := by omega
          rw [heq] at this; exact this
        have hm : ∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 →
            knightPred (x + dx, y + dy) = knightPred (x - 6 + dx, y + dy) := by
          intro dx dy hdx1 hdx2
          have := knightPred_shift_x_pos (x - 6 + dx) (y + dy) (by omega)
          have heq : x - 6 + dx + 6 = x + dx := by omega
          rw [heq] at this; exact this
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        rw [h0, hm 2 1 (by omega) (by omega), hm 2 (-1) (by omega) (by omega),
            hm (-2) 1 (by omega) (by omega), hm (-2) (-1) (by omega) (by omega),
            hm 1 2 (by omega) (by omega), hm 1 (-2) (by omega) (by omega),
            hm (-1) 2 (by omega) (by omega), hm (-1) (-2) (by omega) (by omega)]
      rw [hsame]; exact hsub
    · by_cases hx2 : x ≤ -15
      · have hsub := ih ((x + 6).natAbs + y.natAbs) (by omega) (x + 6) y rfl
        have hsame : checkIndepAt x y = checkIndepAt (x + 6) y := by
          unfold checkIndepAt knightMoves
          have h0 : knightPred (x, y) = knightPred (x + 6, y) := by
            have := knightPred_shift_x_neg (x + 6) y (by omega)
            have heq : x + 6 - 6 = x := by omega
            rw [heq] at this; exact this
          have hm : ∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 →
              knightPred (x + dx, y + dy) = knightPred (x + 6 + dx, y + dy) := by
            intro dx dy hdx1 hdx2
            have := knightPred_shift_x_neg (x + 6 + dx) (y + dy) (by omega)
            have heq : x + 6 + dx - 6 = x + dx := by omega
            rw [heq] at this; exact this
          simp only [List.all_cons, List.all_nil, Bool.and_true]
          rw [h0, hm 2 1 (by omega) (by omega), hm 2 (-1) (by omega) (by omega),
              hm (-2) 1 (by omega) (by omega), hm (-2) (-1) (by omega) (by omega),
              hm 1 2 (by omega) (by omega), hm 1 (-2) (by omega) (by omega),
              hm (-1) 2 (by omega) (by omega), hm (-1) (-2) (by omega) (by omega)]
        rw [hsame]; exact hsub
      · by_cases hy1 : y ≥ 15
        · have hsub := ih (x.natAbs + (y - 6).natAbs) (by omega) x (y - 6) rfl
          have hsame : checkIndepAt x y = checkIndepAt x (y - 6) := by
            unfold checkIndepAt knightMoves
            have h0 : knightPred (x, y) = knightPred (x, y - 6) := by
              have := knightPred_shift_y_pos x (y - 6) (by omega)
              have heq : y - 6 + 6 = y := by omega
              rw [heq] at this; exact this
            have hm : ∀ dx dy : Int, -2 ≤ dy → dy ≤ 2 →
                knightPred (x + dx, y + dy) = knightPred (x + dx, y - 6 + dy) := by
              intro dx dy hdy1 hdy2
              have := knightPred_shift_y_pos (x + dx) (y - 6 + dy) (by omega)
              have heq : y - 6 + dy + 6 = y + dy := by omega
              rw [heq] at this; exact this
            simp only [List.all_cons, List.all_nil, Bool.and_true]
            rw [h0, hm 2 1 (by omega) (by omega), hm 2 (-1) (by omega) (by omega),
                hm (-2) 1 (by omega) (by omega), hm (-2) (-1) (by omega) (by omega),
                hm 1 2 (by omega) (by omega), hm 1 (-2) (by omega) (by omega),
                hm (-1) 2 (by omega) (by omega), hm (-1) (-2) (by omega) (by omega)]
          rw [hsame]; exact hsub
        · by_cases hy2 : y ≤ -15
          · have hsub := ih (x.natAbs + (y + 6).natAbs) (by omega) x (y + 6) rfl
            have hsame : checkIndepAt x y = checkIndepAt x (y + 6) := by
              unfold checkIndepAt knightMoves
              have h0 : knightPred (x, y) = knightPred (x, y + 6) := by
                have := knightPred_shift_y_neg x (y + 6) (by omega)
                have heq : y + 6 - 6 = y := by omega
                rw [heq] at this; exact this
              have hm : ∀ dx dy : Int, -2 ≤ dy → dy ≤ 2 →
                  knightPred (x + dx, y + dy) = knightPred (x + dx, y + 6 + dy) := by
                intro dx dy hdy1 hdy2
                have := knightPred_shift_y_neg (x + dx) (y + 6 + dy) (by omega)
                have heq : y + 6 + dy - 6 = y + dy := by omega
                rw [heq] at this; exact this
              simp only [List.all_cons, List.all_nil, Bool.and_true]
              rw [h0, hm 2 1 (by omega) (by omega), hm 2 (-1) (by omega) (by omega),
                  hm (-2) 1 (by omega) (by omega), hm (-2) (-1) (by omega) (by omega),
                  hm 1 2 (by omega) (by omega), hm 1 (-2) (by omega) (by omega),
                  hm (-1) 2 (by omega) (by omega), hm (-1) (-2) (by omega) (by omega)]
            rw [hsame]; exact hsub
          · exact indepAt_of_box14 x y (by omega) (by omega)

/-- **Independence of `knightPred` on all of `ℤ × ℤ`.** -/
theorem knightPred_indep :
    ∀ u v : Int × Int, knightPred u = true → knightPred v = true → ¬leaperAdj 2 1 u v := by
  intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
  have hc := checkIndepAt_all ux uy
  unfold checkIndepAt at hc
  rw [hu] at hc
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  have hmem : (vx - ux, vy - uy) ∈ knightMoves := by
    unfold leaperAdj at hadj
    unfold knightMoves
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases (by omega : vx - ux = 2 ∨ vx - ux = -2) with hx | hx <;>
      rcases (by omega : vy - uy = 1 ∨ vy - uy = -1) with hy | hy <;>
      simp [hx, hy]
    · rcases (by omega : vx - ux = 1 ∨ vx - ux = -1) with hx | hx <;>
      rcases (by omega : vy - uy = 2 ∨ vy - uy = -2) with hy | hy <;>
      simp [hx, hy]
  have hneg := hc (vx - ux, vy - uy) hmem
  have hsum : (ux + (vx - ux), uy + (vy - uy)) = (vx, vy) := Prod.ext (by omega) (by omega)
  rw [hsum, hv] at hneg
  exact Bool.noConfusion hneg

-- Now Backward Domination!
-- 1. Finite box [-14, 14]^2 check
private def checkDomAt (x y : Int) : Bool :=
  knightPred (x, y) ||
  knightMoves.any (fun m => knightPred (x + m.1, y + m.2) && decide (spiralIdx (x + m.1, y + m.2) < spiralIdx (x, y)))

private def checkBoxDom (r : Nat) : Bool :=
  (List.range (2 * r + 1)).all fun i =>
    (List.range (2 * r + 1)).all fun j =>
      checkDomAt ((i : Int) - (r : Int)) ((j : Int) - (r : Int))

private theorem checkBoxDom_16 : checkBoxDom 16 = true := by decide

-- 2. Deep sector domination checkers (purely shift-invariant!)
private def domEastMoves : List (Int × Int) := [(-2, 1), (-2, -1), (-1, 2), (-1, -2)]
private def domNorthMoves : List (Int × Int) := [(1, -2), (-1, -2), (2, -1), (-2, -1)]
private def domWestMoves : List (Int × Int) := [(2, 1), (2, -1), (1, 2), (1, -2)]
private def domSouthMoves : List (Int × Int) := [(1, 2), (-1, 2), (2, 1), (-2, 1)]

private def checkMovesDom (ms : List (Int × Int)) (x y : Int) : Bool :=
  knightPred (x, y) || ms.any (fun m => knightPred (x + m.1, y + m.2))

private def checkRect (ms : List (Int × Int)) (x0 : Int) (nx : Nat) (y0 : Int) (ny : Nat) : Bool :=
  (List.range nx).all fun i =>
    (List.range ny).all fun j =>
      checkMovesDom ms (x0 + (i : Int)) (y0 + (j : Int))

private theorem checkDeepEast_base : checkRect domEastMoves 9 6 (-14) 29 = true := by decide
private theorem checkDeepNorth_base : checkRect domNorthMoves (-14) 29 9 6 = true := by decide
private theorem checkDeepWest_base : checkRect domWestMoves (-14) 6 (-14) 29 = true := by decide
private theorem checkDeepSouth_base : checkRect domSouthMoves (-14) 29 (-14) 6 = true := by decide

private theorem checkRect_mem (ms : List (Int × Int)) (x0 : Int) (nx : Nat) (y0 : Int) (ny : Nat)
    (h : checkRect ms x0 nx y0 ny = true) (x y : Int)
    (hx : x0 ≤ x ∧ x < x0 + (nx : Int)) (hy : y0 ≤ y ∧ y < y0 + (ny : Int)) :
    checkMovesDom ms x y = true := by
  unfold checkRect at h
  simp only [List.all_eq_true] at h
  have hi : (x - x0).toNat ∈ List.range nx := List.mem_range.mpr (by omega)
  have hj : (y - y0).toNat ∈ List.range ny := List.mem_range.mpr (by omega)
  have hxy := h _ hi _ hj
  have hx' : x0 + ((x - x0).toNat : Int) = x := by omega
  have hy' : y0 + ((y - y0).toNat : Int) = y := by omega
  rw [hx', hy'] at hxy
  exact hxy

-- Universal shift invariance of checkMovesDom for any list of moves with |dx|, |dy| ≤ 2
private theorem checkMovesDom_shift_x_pos (ms : List (Int × Int))
    (hms : ∀ m ∈ ms, -2 ≤ m.1 ∧ m.1 ≤ 2) (x y : Int) (hx : x ≥ 15) :
    checkMovesDom ms x y = checkMovesDom ms (x - 6) y := by
  unfold checkMovesDom
  have h0 : knightPred (x, y) = knightPred (x - 6, y) := by
    have := knightPred_shift_x_pos (x - 6) y (by omega)
    have heq : x - 6 + 6 = x := by omega
    rw [heq] at this; exact this
  rw [h0]
  congr 1
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.any_cons]
    have hm := hms m (by simp)
    have h1 : knightPred (x + m.1, y + m.2) = knightPred (x - 6 + m.1, y + m.2) := by
      have := knightPred_shift_x_pos (x - 6 + m.1) (y + m.2) (by omega)
      have heq : x - 6 + m.1 + 6 = x + m.1 := by omega
      rw [heq] at this; exact this
    rw [h1, ih (fun m' hm' => hms m' (by simp [hm']))]

private theorem checkMovesDom_shift_x_neg (ms : List (Int × Int))
    (hms : ∀ m ∈ ms, -2 ≤ m.1 ∧ m.1 ≤ 2) (x y : Int) (hx : x ≤ -15) :
    checkMovesDom ms x y = checkMovesDom ms (x + 6) y := by
  unfold checkMovesDom
  have h0 : knightPred (x, y) = knightPred (x + 6, y) := by
    have := knightPred_shift_x_neg (x + 6) y (by omega)
    have heq : x + 6 - 6 = x := by omega
    rw [heq] at this; exact this
  rw [h0]
  congr 1
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.any_cons]
    have hm := hms m (by simp)
    have h1 : knightPred (x + m.1, y + m.2) = knightPred (x + 6 + m.1, y + m.2) := by
      have := knightPred_shift_x_neg (x + 6 + m.1) (y + m.2) (by omega)
      have heq : x + 6 + m.1 - 6 = x + m.1 := by omega
      rw [heq] at this; exact this
    rw [h1, ih (fun m' hm' => hms m' (by simp [hm']))]

private theorem checkMovesDom_shift_y_pos (ms : List (Int × Int))
    (hms : ∀ m ∈ ms, -2 ≤ m.2 ∧ m.2 ≤ 2) (x y : Int) (hy : y ≥ 15) :
    checkMovesDom ms x y = checkMovesDom ms x (y - 6) := by
  unfold checkMovesDom
  have h0 : knightPred (x, y) = knightPred (x, y - 6) := by
    have := knightPred_shift_y_pos x (y - 6) (by omega)
    have heq : y - 6 + 6 = y := by omega
    rw [heq] at this; exact this
  rw [h0]
  congr 1
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.any_cons]
    have hm := hms m (by simp)
    have h1 : knightPred (x + m.1, y + m.2) = knightPred (x + m.1, y - 6 + m.2) := by
      have := knightPred_shift_y_pos (x + m.1) (y - 6 + m.2) (by omega)
      have heq : y - 6 + m.2 + 6 = y + m.2 := by omega
      rw [heq] at this; exact this
    rw [h1, ih (fun m' hm' => hms m' (by simp [hm']))]

private theorem checkMovesDom_shift_y_neg (ms : List (Int × Int))
    (hms : ∀ m ∈ ms, -2 ≤ m.2 ∧ m.2 ≤ 2) (x y : Int) (hy : y ≤ -15) :
    checkMovesDom ms x y = checkMovesDom ms x (y + 6) := by
  unfold checkMovesDom
  have h0 : knightPred (x, y) = knightPred (x, y + 6) := by
    have := knightPred_shift_y_neg x (y + 6) (by omega)
    have heq : y + 6 - 6 = y := by omega
    rw [heq] at this; exact this
  rw [h0]
  congr 1
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.any_cons]
    have hm := hms m (by simp)
    have h1 : knightPred (x + m.1, y + m.2) = knightPred (x + m.1, y + 6 + m.2) := by
      have := knightPred_shift_y_neg (x + m.1) (y + 6 + m.2) (by omega)
      have heq : y + 6 + m.2 - 6 = y + m.2 := by omega
      rw [heq] at this; exact this
    rw [h1, ih (fun m' hm' => hms m' (by simp [hm']))]

private theorem deepEast_all (x y : Int) (hx : x ≥ 9) : checkMovesDom domEastMoves x y = true := by
  suffices h : ∀ s : Nat, ∀ x y : Int, x ≥ 9 → x.natAbs + y.natAbs = s →
      checkMovesDom domEastMoves x y = true from h (x.natAbs + y.natAbs) x y hx rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hx hs
    by_cases hx15 : x ≥ 15
    · rw [checkMovesDom_shift_x_pos domEastMoves (by intro m hm; simp [domEastMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hx15]
      exact ih ((x - 6).natAbs + y.natAbs) (by omega) (x - 6) y (by omega) rfl
    · by_cases hy15 : y ≥ 15
      · rw [checkMovesDom_shift_y_pos domEastMoves (by intro m hm; simp [domEastMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hy15]
        exact ih (x.natAbs + (y - 6).natAbs) (by omega) x (y - 6) hx rfl
      · by_cases hym15 : y ≤ -15
        · rw [checkMovesDom_shift_y_neg domEastMoves (by intro m hm; simp [domEastMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hym15]
          exact ih (x.natAbs + (y + 6).natAbs) (by omega) x (y + 6) hx rfl
        · exact checkRect_mem _ 9 6 (-14) 29 checkDeepEast_base x y (by omega) (by omega)

private theorem deepNorth_all (x y : Int) (hy : y ≥ 9) : checkMovesDom domNorthMoves x y = true := by
  suffices h : ∀ s : Nat, ∀ x y : Int, y ≥ 9 → x.natAbs + y.natAbs = s →
      checkMovesDom domNorthMoves x y = true from h (x.natAbs + y.natAbs) x y hy rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hy hs
    by_cases hy15 : y ≥ 15
    · rw [checkMovesDom_shift_y_pos domNorthMoves (by intro m hm; simp [domNorthMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hy15]
      exact ih (x.natAbs + (y - 6).natAbs) (by omega) x (y - 6) (by omega) rfl
    · by_cases hx15 : x ≥ 15
      · rw [checkMovesDom_shift_x_pos domNorthMoves (by intro m hm; simp [domNorthMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hx15]
        exact ih ((x - 6).natAbs + y.natAbs) (by omega) (x - 6) y hy rfl
      · by_cases hxm15 : x ≤ -15
        · rw [checkMovesDom_shift_x_neg domNorthMoves (by intro m hm; simp [domNorthMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hxm15]
          exact ih ((x + 6).natAbs + y.natAbs) (by omega) (x + 6) y hy rfl
        · exact checkRect_mem _ (-14) 29 9 6 checkDeepNorth_base x y (by omega) (by omega)

private theorem deepWest_all (x y : Int) (hx : x ≤ -9) : checkMovesDom domWestMoves x y = true := by
  suffices h : ∀ s : Nat, ∀ x y : Int, x ≤ -9 → x.natAbs + y.natAbs = s →
      checkMovesDom domWestMoves x y = true from h (x.natAbs + y.natAbs) x y hx rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hx hs
    by_cases hxm15 : x ≤ -15
    · rw [checkMovesDom_shift_x_neg domWestMoves (by intro m hm; simp [domWestMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hxm15]
      exact ih ((x + 6).natAbs + y.natAbs) (by omega) (x + 6) y (by omega) rfl
    · by_cases hy15 : y ≥ 15
      · rw [checkMovesDom_shift_y_pos domWestMoves (by intro m hm; simp [domWestMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hy15]
        exact ih (x.natAbs + (y - 6).natAbs) (by omega) x (y - 6) hx rfl
      · by_cases hym15 : y ≤ -15
        · rw [checkMovesDom_shift_y_neg domWestMoves (by intro m hm; simp [domWestMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hym15]
          exact ih (x.natAbs + (y + 6).natAbs) (by omega) x (y + 6) hx rfl
        · exact checkRect_mem _ (-14) 6 (-14) 29 checkDeepWest_base x y (by omega) (by omega)

private theorem deepSouth_all (x y : Int) (hy : y ≤ -9) : checkMovesDom domSouthMoves x y = true := by
  suffices h : ∀ s : Nat, ∀ x y : Int, y ≤ -9 → x.natAbs + y.natAbs = s →
      checkMovesDom domSouthMoves x y = true from h (x.natAbs + y.natAbs) x y hy rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hy hs
    by_cases hym15 : y ≤ -15
    · rw [checkMovesDom_shift_y_neg domSouthMoves (by intro m hm; simp [domSouthMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hym15]
      exact ih (x.natAbs + (y + 6).natAbs) (by omega) x (y + 6) (by omega) rfl
    · by_cases hx15 : x ≥ 15
      · rw [checkMovesDom_shift_x_pos domSouthMoves (by intro m hm; simp [domSouthMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hx15]
        exact ih ((x - 6).natAbs + y.natAbs) (by omega) (x - 6) y hy rfl
      · by_cases hxm15 : x ≤ -15
        · rw [checkMovesDom_shift_x_neg domSouthMoves (by intro m hm; simp [domSouthMoves] at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega) x y hxm15]
          exact ih ((x + 6).natAbs + y.natAbs) (by omega) (x + 6) y hy rfl
        · exact checkRect_mem _ (-14) 29 (-14) 6 checkDeepSouth_base x y (by omega) (by omega)

-- 3. Diagonal-band spiral-order preservation under diagonal shift by (±6, ±6)
-- On any quadrant with |x|, |y| ≥ 13 and ||x| - |y|| ≤ 2, shifting inward by (±6, ±6)
-- preserves the exact spiral ordering between (x, y) and any knight neighbor (x+dx, y+dy)!
private theorem spiralIdx_diag_shift (sx sy : Int) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (x y dx dy : Int)
    (hxb : sx * x ≥ 13) (hyb : sy * y ≥ 13) (hdx : -2 ≤ dx ∧ dx ≤ 2) (hdy : -2 ≤ dy ∧ dy ≤ 2)
    (hlt : spiralIdx (x - 6 * sx + dx, y - 6 * sy + dy) < spiralIdx (x - 6 * sx, y - 6 * sy)) :
    spiralIdx (x + dx, y + dy) < spiralIdx (x, y) := by
  -- Compare shells first!
  -- Notice: shell (x, y) = shell (x - 6*sx, y - 6*sy) + 6,
  -- and shell (x + dx, y + dy) = shell (x - 6*sx + dx, y - 6*sy + dy) + 6!
  have hsh_u : shell (x, y) = shell (x - 6 * sx, y - 6 * sy) + 6 := by
    simp only [shell]; rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> omega
  have hsh_v : shell (x + dx, y + dy) = shell (x - 6 * sx + dx, y - 6 * sy + dy) + 6 := by
    simp only [shell]; rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> omega
  by_cases hslt : shell (x - 6 * sx + dx, y - 6 * sy + dy) < shell (x - 6 * sx, y - 6 * sy)
  · exact spiralIdx_lt_of_shell_lt _ _ (by omega)
  · by_cases hsgt : shell (x - 6 * sx, y - 6 * sy) < shell (x - 6 * sx + dx, y - 6 * sy + dy)
    · exfalso; exact Nat.not_lt.mpr (Nat.le_of_lt (spiralIdx_lt_of_shell_lt _ _ hsgt)) hlt
    · -- Same shell k' ≥ 7, and k = k' + 6 ≥ 13!
      have heq_sh : shell (x - 6 * sx + dx, y - 6 * sy + dy) = shell (x - 6 * sx, y - 6 * sy) := by omega
      generalize hk' : shell (x - 6 * sx, y - 6 * sy) = k' at hsh_u hsh_v heq_sh
      have hk'_ge : k' ≥ 7 := by
        have : shell (x - 6 * sx, y - 6 * sy) = k' := hk'
        simp only [shell] at this
        rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> omega
      have hsh_v' : shell (x - 6 * sx + dx, y - 6 * sy + dy) = k' := heq_sh
      have hsh_u2 : shell (x, y) = k' + 6 := hsh_u
      have hsh_v2 : shell (x + dx, y + dy) = k' + 6 := by omega
      have hsq1' := sq_two_k_minus_one k' (by omega)
      have hge' := sq_two_k_ge k' (by omega)
      have hsq1 := sq_two_k_minus_one (k' + 6) (by omega)
      have hge := sq_two_k_ge (k' + 6) (by omega)
      have hub : -(k' : Int) ≤ x - 6 * sx ∧ x - 6 * sx ≤ (k' : Int) ∧
                 -(k' : Int) ≤ y - 6 * sy ∧ y - 6 * sy ≤ (k' : Int) := by
        have : max (x - 6 * sx).natAbs (y - 6 * sy).natAbs = k' := hk'; omega
      have hvb : -(k' : Int) ≤ x - 6 * sx + dx ∧ x - 6 * sx + dx ≤ (k' : Int) ∧
                 -(k' : Int) ≤ y - 6 * sy + dy ∧ y - 6 * sy + dy ≤ (k' : Int) := by
        have : max (x - 6 * sx + dx).natAbs (y - 6 * sy + dy).natAbs = k' := hsh_v'; omega
      -- Split on the 4 quadrants (sx, sy) and evaluate spiralIdx on the exact 2 edges meeting that corner!
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
      · -- NE corner: East edge (x = k) or North edge (y = k)
        by_cases huE : x - 6 * 1 = (k' : Int) ∧ y - 6 * 1 > -(k' : Int)
        · rw [spiralIdx_east hk' (by omega) huE] at hlt
          rw [spiralIdx_east hsh_u2 (by omega) ⟨by omega, by omega⟩]
          by_cases hvE : x - 6 * 1 + dx = (k' : Int) ∧ y - 6 * 1 + dy > -(k' : Int)
          · rw [spiralIdx_east hsh_v' (by omega) hvE] at hlt
            rw [spiralIdx_east hsh_v2 (by omega) ⟨by omega, by omega⟩]; omega
          · rw [spiralIdx_north hsh_v' (by omega) hvE (by
              have : max (x - 6 * 1 + dx).natAbs (y - 6 * 1 + dy).natAbs = k' := hsh_v'; omega)] at hlt
            omega
        · have huN : y - 6 * 1 = (k' : Int) := by
            have : max (x - 6 * 1).natAbs (y - 6 * 1).natAbs = k' := hk'; omega
          rw [spiralIdx_north hk' (by omega) huE huN] at hlt
          rw [spiralIdx_north hsh_u2 (by omega) (by omega) (by omega)]
          by_cases hvE : x - 6 * 1 + dx = (k' : Int) ∧ y - 6 * 1 + dy > -(k' : Int)
          · rw [spiralIdx_east hsh_v2 (by omega) ⟨by omega, by omega⟩]; omega
          · rw [spiralIdx_north hsh_v' (by omega) hvE (by
              have : max (x - 6 * 1 + dx).natAbs (y - 6 * 1 + dy).natAbs = k' := hsh_v'; omega)] at hlt
            rw [spiralIdx_north hsh_v2 (by omega) (by omega) (by
              have : max (x - 6 * 1 + dx).natAbs (y - 6 * 1 + dy).natAbs = k' := hsh_v'; omega)]
            omega
      · -- SE corner: East edge (x = k, y > -k) or South edge (y = -k)
        by_cases huE : x - 6 * 1 = (k' : Int) ∧ y - 6 * (-1) > -(k' : Int)
        · rw [spiralIdx_east hk' (by omega) huE] at hlt
          rw [spiralIdx_east hsh_u2 (by omega) ⟨by omega, by omega⟩]
          by_cases hvE : x - 6 * 1 + dx = (k' : Int) ∧ y - 6 * (-1) + dy > -(k' : Int)
          · rw [spiralIdx_east hsh_v' (by omega) hvE] at hlt
            rw [spiralIdx_east hsh_v2 (by omega) ⟨by omega, by omega⟩]; omega
          · rw [spiralIdx_south hsh_v' (by omega) hvE (by omega) (by omega)] at hlt
            omega
        · rw [spiralIdx_south hk' (by omega) huE (by omega) (by omega)] at hlt
          rw [spiralIdx_south hsh_u2 (by omega) (by omega) (by omega) (by omega)]
          by_cases hvE : x - 6 * 1 + dx = (k' : Int) ∧ y - 6 * (-1) + dy > -(k' : Int)
          · rw [spiralIdx_east hsh_v2 (by omega) ⟨by omega, by omega⟩]; omega
          · rw [spiralIdx_south hsh_v' (by omega) hvE (by omega) (by omega)] at hlt
            rw [spiralIdx_south hsh_v2 (by omega) (by omega) (by omega) (by omega)]; omega
      · -- NW corner: North edge (y = k) or West edge (x = -k)
        by_cases huN : y - 6 * 1 = (k' : Int)
        · rw [spiralIdx_north hk' (by omega) (by omega) huN] at hlt
          rw [spiralIdx_north hsh_u2 (by omega) (by omega) (by omega)]
          by_cases hvN : y - 6 * 1 + dy = (k' : Int)
          · rw [spiralIdx_north hsh_v' (by omega) (by omega) hvN] at hlt
            rw [spiralIdx_north hsh_v2 (by omega) (by omega) (by omega)]; omega
          · rw [spiralIdx_west hsh_v' (by omega) (by omega) hvN (by
              have : max (x - 6 * (-1) + dx).natAbs (y - 6 * 1 + dy).natAbs = k' := hsh_v'; omega)] at hlt
            omega
        · have huW : x - 6 * (-1) = -(k' : Int) := by
            have : max (x - 6 * (-1)).natAbs (y - 6 * 1).natAbs = k' := hk'; omega
          rw [spiralIdx_west hk' (by omega) (by omega) huN huW] at hlt
          rw [spiralIdx_west hsh_u2 (by omega) (by omega) (by omega) (by omega)]
          by_cases hvN : y - 6 * 1 + dy = (k' : Int)
          · rw [spiralIdx_north hsh_v2 (by omega) (by omega) (by omega)]; omega
          · rw [spiralIdx_west hsh_v' (by omega) (by omega) hvN (by
              have : max (x - 6 * (-1) + dx).natAbs (y - 6 * 1 + dy).natAbs = k' := hsh_v'; omega)] at hlt
            rw [spiralIdx_west hsh_v2 (by omega) (by omega) (by omega) (by
              have : max (x - 6 * (-1) + dx).natAbs (y - 6 * 1 + dy).natAbs = k' := hsh_v'; omega)]
            omega
      · -- SW corner: West edge (x = -k) or South edge (y = -k)
        by_cases huW : x - 6 * (-1) = -(k' : Int)
        · rw [spiralIdx_west hk' (by omega) (by omega) (by omega) huW] at hlt
          rw [spiralIdx_west hsh_u2 (by omega) (by omega) (by omega) (by omega)]
          by_cases hvW : x - 6 * (-1) + dx = -(k' : Int)
          · rw [spiralIdx_west hsh_v' (by omega) (by omega) (by omega) hvW] at hlt
            rw [spiralIdx_west hsh_v2 (by omega) (by omega) (by omega) (by omega)]; omega
          · rw [spiralIdx_south hsh_v' (by omega) (by omega) (by omega) hvW] at hlt
            omega
        · rw [spiralIdx_south hk' (by omega) (by omega) (by omega) huW] at hlt
          rw [spiralIdx_south hsh_u2 (by omega) (by omega) (by omega) (by omega)]
          by_cases hvW : x - 6 * (-1) + dx = -(k' : Int)
          · rw [spiralIdx_west hsh_v2 (by omega) (by omega) (by omega) (by omega)]; omega
          · rw [spiralIdx_south hsh_v' (by omega) (by omega) (by omega) hvW] at hlt
            rw [spiralIdx_south hsh_v2 (by omega) (by omega) (by omega) (by omega)]; omega

/-- **Backward Domination of `knightPred` on all of `ℤ × ℤ`.** -/
theorem knightPred_dom :
    ∀ u : Int × Int, knightPred u = false →
      ∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ leaperAdj 2 1 v u ∧ knightPred v = true := by
  suffices h : ∀ k : Nat, ∀ x y : Int, shell (x, y) = k → knightPred (x, y) = false →
      ∃ v : Int × Int, spiralIdx v < spiralIdx (x, y) ∧ leaperAdj 2 1 v (x, y) ∧ knightPred v = true by
    intro ⟨x, y⟩ hu; exact h (shell (x, y)) x y rfl hu
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x y hsh hu
    by_cases hk16 : k ≤ 16
    · -- Finite core box [-16, 16]^2
      have hbox := checkBoxDom_16
      unfold checkBoxDom at hbox
      simp only [List.all_eq_true] at hbox
      have hxb : -16 ≤ x ∧ x ≤ 16 := by simp only [shell] at hsh; omega
      have hyb : -16 ≤ y ∧ y ≤ 16 := by simp only [shell] at hsh; omega
      have hi : (x + 16).toNat ∈ List.range (2 * 16 + 1) := List.mem_range.mpr (by omega)
      have hj : (y + 16).toNat ∈ List.range (2 * 16 + 1) := List.mem_range.mpr (by omega)
      have hxy := hbox _ hi _ hj
      have hx' : ((x + 16).toNat : Int) - ((16 : Nat) : Int) = x := by omega
      have hy' : ((y + 16).toNat : Int) - ((16 : Nat) : Int) = y := by omega
      rw [hx', hy'] at hxy
      unfold checkDomAt at hxy
      rw [hu] at hxy
      simp only [Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
      rcases hxy with ⟨⟨dx, dy⟩, hmem, hp, hlt⟩
      refine ⟨(x + dx, y + dy), hlt, ?_, hp⟩
      simp only [knightMoves, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                       ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · -- k ≥ 15: split into 4 deep sectors vs 4 diagonal bands!
      by_cases hE : x ≥ (y.natAbs : Int) + 3
      · have hdom := deepEast_all x y (by simp only [shell] at hsh; omega)
        unfold checkMovesDom at hdom; rw [hu] at hdom
        simp only [Bool.false_or, List.any_eq_true] at hdom
        rcases hdom with ⟨⟨dx, dy⟩, hmem, hp⟩
        simp only [domEastMoves, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        refine ⟨(x + dx, y + dy), spiralIdx_lt_of_shell_lt _ _ ?_, ?_, hp⟩
        · simp only [shell] at hsh ⊢
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
      · by_cases hN : y ≥ (x.natAbs : Int) + 3
        · have hdom := deepNorth_all x y (by simp only [shell] at hsh; omega)
          unfold checkMovesDom at hdom; rw [hu] at hdom
          simp only [Bool.false_or, List.any_eq_true] at hdom
          rcases hdom with ⟨⟨dx, dy⟩, hmem, hp⟩
          simp only [domNorthMoves, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          refine ⟨(x + dx, y + dy), spiralIdx_lt_of_shell_lt _ _ ?_, ?_, hp⟩
          · simp only [shell] at hsh ⊢
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
        · by_cases hW : x ≤ -((y.natAbs : Int) + 3)
          · have hdom := deepWest_all x y (by simp only [shell] at hsh; omega)
            unfold checkMovesDom at hdom; rw [hu] at hdom
            simp only [Bool.false_or, List.any_eq_true] at hdom
            rcases hdom with ⟨⟨dx, dy⟩, hmem, hp⟩
            simp only [domWestMoves, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            refine ⟨(x + dx, y + dy), spiralIdx_lt_of_shell_lt _ _ ?_, ?_, hp⟩
            · simp only [shell] at hsh ⊢
              rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
          · by_cases hS : y ≤ -((x.natAbs : Int) + 3)
            · have hdom := deepSouth_all x y (by simp only [shell] at hsh; omega)
              unfold checkMovesDom at hdom; rw [hu] at hdom
              simp only [Bool.false_or, List.any_eq_true] at hdom
              rcases hdom with ⟨⟨dx, dy⟩, hmem, hp⟩
              simp only [domSouthMoves, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
              refine ⟨(x + dx, y + dy), spiralIdx_lt_of_shell_lt _ _ ?_, ?_, hp⟩
              · simp only [shell] at hsh ⊢
                rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
              · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr ⟨by omega, by omega⟩
                · exact Or.inr ⟨by omega, by omega⟩
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inl ⟨by omega, by omega⟩
            · -- Diagonal band: k ≥ 17, so |x| ≥ 15 and |y| ≥ 15! Shift diagonally inward by (±6, ±6) and apply IH!
              let sx : Int := if x ≥ 0 then 1 else -1
              let sy : Int := if y ≥ 0 then 1 else -1
              have hsx : sx = 1 ∨ sx = -1 := by dsimp only [sx]; split <;> simp
              have hsy : sy = 1 ∨ sy = -1 := by dsimp only [sy]; split <;> simp
              have hxb : sx * x ≥ 15 := by
                simp only [shell] at hsh; dsimp only [sx]; split <;> omega
              have hyb : sy * y ≥ 15 := by
                simp only [shell] at hsh; dsimp only [sy]; split <;> omega
              have hpred_shift : ∀ a b : Int, sx * a ≥ 13 → sy * b ≥ 13 →
                  knightPred (a - 6 * sx, b - 6 * sy) = knightPred (a, b) := by
                intro a b ha hb
                rcases hsx with hsx1 | hsx1 <;> rcases hsy with hsy1 | hsy1
                · rw [hsx1] at ha ⊢; rw [hsy1] at hb ⊢
                  have h1 := knightPred_shift_x_pos (a - 6 * 1) (b - 6 * 1) (by omega)
                  have h2 := knightPred_shift_y_pos a (b - 6 * 1) (by omega)
                  have ea : a - 6 * 1 + 6 = a := by omega
                  have eb : b - 6 * 1 + 6 = b := by omega
                  rw [ea] at h1; rw [eb] at h2; rw [← h1, h2]
                · rw [hsx1] at ha ⊢; rw [hsy1] at hb ⊢
                  have h1 := knightPred_shift_x_pos (a - 6 * 1) (b - 6 * (-1)) (by omega)
                  have h2 := knightPred_shift_y_neg a (b - 6 * (-1)) (by omega)
                  have ea : a - 6 * 1 + 6 = a := by omega
                  have eb : b - 6 * (-1) - 6 = b := by omega
                  rw [ea] at h1; rw [eb] at h2; rw [← h1, h2]
                · rw [hsx1] at ha ⊢; rw [hsy1] at hb ⊢
                  have h1 := knightPred_shift_x_neg (a - 6 * (-1)) (b - 6 * 1) (by omega)
                  have h2 := knightPred_shift_y_pos a (b - 6 * 1) (by omega)
                  have ea : a - 6 * (-1) - 6 = a := by omega
                  have eb : b - 6 * 1 + 6 = b := by omega
                  rw [ea] at h1; rw [eb] at h2; rw [← h1, h2]
                · rw [hsx1] at ha ⊢; rw [hsy1] at hb ⊢
                  have h1 := knightPred_shift_x_neg (a - 6 * (-1)) (b - 6 * (-1)) (by omega)
                  have h2 := knightPred_shift_y_neg a (b - 6 * (-1)) (by omega)
                  have ea : a - 6 * (-1) - 6 = a := by omega
                  have eb : b - 6 * (-1) - 6 = b := by omega
                  rw [ea] at h1; rw [eb] at h2; rw [← h1, h2]
              have hsh_sub : shell (x - 6 * sx, y - 6 * sy) < k := by
                simp only [shell] at hsh ⊢
                rcases hsx with hsx1 | hsx1 <;> rcases hsy with hsy1 | hsy1 <;>
                  (rw [hsx1] at hxb ⊢; rw [hsy1] at hyb ⊢; omega)
              have hu_sub : knightPred (x - 6 * sx, y - 6 * sy) = false := by
                rw [hpred_shift x y (by omega) (by omega)]; exact hu
              obtain ⟨⟨vx, vy⟩, hvlt, hvadj, hvpred⟩ :=
                ih (shell (x - 6 * sx, y - 6 * sy)) hsh_sub (x - 6 * sx) (y - 6 * sy) rfl hu_sub
              let dx := vx - (x - 6 * sx)
              let dy := vy - (y - 6 * sy)
              have hd : (-2 ≤ dx ∧ dx ≤ 2) ∧ (-2 ≤ dy ∧ dy ≤ 2) := by
                unfold leaperAdj at hvadj; dsimp only [dx, dy]
                rcases hvadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              have hvx_eq : vx = x - 6 * sx + dx := by dsimp only [dx]; omega
              have hvy_eq : vy = y - 6 * sy + dy := by dsimp only [dy]; omega
              refine ⟨(x + dx, y + dy), ?_, ?_, ?_⟩
              · exact spiralIdx_diag_shift sx sy hsx hsy x y dx dy (by omega) (by omega) hd.1 hd.2 (by rw [← hvx_eq, ← hvy_eq]; exact hvlt)
              · unfold leaperAdj at hvadj ⊢
                have hx1 : (x + dx - x).natAbs = (vx - (x - 6 * sx)).natAbs := by omega
                have hy1 : (y + dy - y).natAbs = (vy - (y - 6 * sy)).natAbs := by omega
                rw [hx1, hy1]; exact hvadj
              · have hp' := hpred_shift (x + dx) (y + dy)
                  (by rcases hsx with hsx1 | hsx1 <;> (rw [hsx1] at hxb ⊢; omega))
                  (by rcases hsy with hsy1 | hsy1 <;> (rw [hsy1] at hyb ⊢; omega))
                have ex : x + dx - 6 * sx = vx := by omega
                have ey : y + dy - 6 * sy = vy := by omega
                rw [ex, ey] at hp'
                rw [← hp']; exact hvpred

/-- **Theorem D (Unconditional Resolution of OEIS A308885):**
For EVERY lattice point `(x, y) ∈ ℤ × ℤ`, the 1-player greedy knight spiral `A308885`
equals the exact piecewise mod-6 crystal predicate `knightPred (x, y)`. -/
theorem knight_eq_lfmis :
    ∀ p : Int × Int, lfmis (leaperAdj 2 1) p = knightPred p :=
  lfmis_unique (leaperAdj 2 1) knightPred knightPred_indep knightPred_dom

-- ============================================================================
-- Exact Shell Counts (k ≥ 7) and Exact Asymptotic Jamming Density 1/3
-- ============================================================================

/-- Count of `knightPred = true` along an integer interval `[lo, lo + len - 1]`. -/
def countSeg (f : Int → Bool) (lo : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => (if f lo then 1 else 0) + countSeg f (lo + 1) n

theorem countSeg_add (f : Int → Bool) (lo : Int) (n m : Nat) :
    countSeg f lo (n + m) = countSeg f lo n + countSeg f (lo + (n : Int)) m := by
  induction n generalizing lo with
  | zero => simp [countSeg]
  | succ n ih =>
    have h1 : (n + 1) + m = (n + m) + 1 := by omega
    rw [h1]
    change (if f lo then 1 else 0) + countSeg f (lo + 1) (n + m) =
           ((if f lo then 1 else 0) + countSeg f (lo + 1) n) + countSeg f (lo + ((n + 1 : Nat) : Int)) m
    rw [ih (lo + 1)]
    have h2 : lo + 1 + (n : Int) = lo + ((n + 1 : Nat) : Int) := by omega
    rw [h2]; omega

theorem countSeg_congr (f g : Int → Bool) (lo : Int) (n : Nat)
    (h : ∀ i : Nat, i < n → f (lo + (i : Int)) = g (lo + (i : Int))) :
    countSeg f lo n = countSeg g lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    unfold countSeg
    have h0 := h 0 (by omega)
    have e0 : lo + ((0 : Nat) : Int) = lo := by omega
    rw [e0] at h0
    rw [h0]
    congr 1
    apply ih (lo + 1)
    intro i hi
    have := h (i + 1) (by omega)
    have heq : lo + ((i + 1 : Nat) : Int) = lo + 1 + (i : Int) := by omega
    rw [heq] at this; exact this

theorem countSeg_shift (f : Int → Bool) (lo d : Int) (n : Nat)
    (h : ∀ i : Nat, i < n → f (lo + d + (i : Int)) = f (lo + (i : Int))) :
    countSeg f (lo + d) n = countSeg f lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    unfold countSeg
    have h0 := h 0 (by omega)
    have e0 : lo + d + ((0 : Nat) : Int) = lo + d := by omega
    have e0' : lo + ((0 : Nat) : Int) = lo := by omega
    rw [e0, e0'] at h0
    rw [h0]
    congr 1
    have h1 : lo + d + 1 = (lo + 1) + d := by omega
    rw [h1]
    apply ih (lo + 1)
    intro i hi
    have := h (i + 1) (by omega)
    have e1 : lo + 1 + d + (i : Int) = lo + d + ((i + 1 : Nat) : Int) := by omega
    have e2 : lo + 1 + (i : Int) = lo + ((i + 1 : Nat) : Int) := by omega
    rw [e1, e2]; exact this

theorem countSeg_sub_one (f : Int → Bool) (lo : Int) (n : Nat) :
    countSeg (fun t => f (t - 1)) lo n = countSeg f (lo - 1) n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    unfold countSeg
    congr 1
    have h1 : lo + 1 - 1 = lo - 1 + 1 := by omega
    rw [ih (lo + 1), h1]

private theorem tile_step_sum (r : Nat) (hr : r < 6) :
    (if ((r : Int) == 0) then 4 else if ((r : Int) == 3) then 4 else 1) +
    (if ((((r + 5) % 6 : Nat) : Int) == 0) then 4 else if ((((r + 5) % 6 : Nat) : Int) == 3) then 4 else 1) +
    ((if (((r % 3 : Nat) : Int) == 0) then 4 else 1) +
     (if (((r % 3 : Nat) : Int) == 0) then 4 else 1)) +
    ((if ((((6 - r) % 6 : Nat) : Int) == 0) then 4 else if ((((6 - r) % 6 : Nat) : Int) == 3) then 4 else 1) +
     (if ((((6 - r) % 6 : Nat) : Int) == 0) then 4 else if ((((6 - r) % 6 : Nat) : Int) == 3) then 4 else 1)) +
    ((if ((((2 - r % 3) % 3 : Nat) : Int) == 0) then 4 else 1) +
     (if ((((3 - r % 3) % 3 : Nat) : Int) == 0) then 4 else 1)) =
    if (r % 3 == 0) then 26 else 11 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact number of knights in shell `k ≥ 1` (sum over East, North, West, South edges of length `2k` each). -/
def knightShellCount (k : Nat) : Nat :=
  if k = 0 then 1
  else
    countSeg (fun y => knightPred ((k : Int), y)) (-(k : Int) + 1) (2 * k) +
    countSeg (fun x => knightPred (x, (k : Int))) (-(k : Int)) (2 * k) +
    countSeg (fun y => knightPred (-(k : Int), y)) (-(k : Int)) (2 * k) +
    countSeg (fun x => knightPred (x, -(k : Int))) (-(k : Int) + 1) (2 * k)

theorem countSeg_eq_of_pointwise (f g : Int → Bool) (lo1 lo2 : Int) (n : Nat)
    (h : ∀ i : Nat, i < n → f (lo1 + (i : Int)) = g (lo2 + (i : Int))) :
    countSeg f lo1 n = countSeg g lo2 n := by
  induction n generalizing lo1 lo2 with
  | zero => rfl
  | succ n ih =>
    unfold countSeg
    have h0 := h 0 (by omega)
    have e01 : lo1 + ((0 : Nat) : Int) = lo1 := by omega
    have e02 : lo2 + ((0 : Nat) : Int) = lo2 := by omega
    rw [e01, e02] at h0
    rw [h0]
    congr 1
    apply ih (lo1 + 1) (lo2 + 1)
    intro i hi
    have := h (i + 1) (by omega)
    have e1 : lo1 + ((i + 1 : Nat) : Int) = lo1 + 1 + (i : Int) := by omega
    have e2 : lo2 + ((i + 1 : Nat) : Int) = lo2 + 1 + (i : Int) := by omega
    rw [← e1, ← e2]; exact this

-- Exact 6-step periodic increment on each of the 4 edges for k ≥ 7!
private theorem count_T0_x6 (x y : Int) :
    countSeg (fun t => knightT0 t y) x 6 = if y % 3 == 0 then 4 else 1 := by
  have h1 : countSeg (fun t => knightT0 t y) x 6 = countSeg (fun t => knightT0 t (y % 6)) (x % 6) 6 := by
    apply countSeg_eq_of_pointwise; intro i _
    unfold knightT0; dsimp only
    have hx : (x + (i : Int)) % 6 = (x % 6 + (i : Int)) % 6 := by omega
    have hy : y % 6 = (y % 6) % 6 := by omega
    rw [hx, ← hy]
  rw [h1]
  have hrx : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  have hry : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 := by omega
  have hy3 : (y % 3 == 0) = ((y % 6) % 3 == 0) := by
    have : y % 3 = (y % 6) % 3 := by omega
    rw [this]
  rw [hy3]
  rcases hrx with h | h | h | h | h | h <;>
  rcases hry with g | g | g | g | g | g <;>
  (rw [h, g]; decide)

private theorem count_T0_y6 (x y : Int) :
    countSeg (fun t => knightT0 x t) y 6 =
    if x % 6 == 0 then 4 else if x % 6 == 3 then 4 else 1 := by
  have h1 : countSeg (fun t => knightT0 x t) y 6 = countSeg (fun t => knightT0 (x % 6) t) (y % 6) 6 := by
    apply countSeg_eq_of_pointwise; intro i _
    unfold knightT0; dsimp only
    have hx : x % 6 = (x % 6) % 6 := by omega
    have hy : (y + (i : Int)) % 6 = (y % 6 + (i : Int)) % 6 := by omega
    rw [← hx, hy]
  rw [h1]
  have hrx : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  have hry : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 := by omega
  rcases hrx with h | h | h | h | h | h <;>
  rcases hry with g | g | g | g | g | g <;>
  (rw [h, g]; decide)

-- East edge step: k -> k + 6 adds (if k % 3 == 0 ∨ k % 3 == 1 then 5 else 2)
-- Wait: E(k) has k >= 7. For y in [-(k+6)+1, -(k)+0] (length 6): SE quadrant = T0(k, y).
-- For y in [k+1, k+6] (length 6): NE quadrant = T0(k-1, y).
-- And for y in [-k+1, k]: knightPred(k+6, y) = knightPred(k, y) by knightPred_shift_x_pos!
-- OH!! WHAT A 4-LINE PROOF FOR EACH EDGE!!
private theorem knightShellCount_step (k : Nat) (hk : k ≥ 7) :
    knightShellCount (k + 6) = knightShellCount k + (if k % 3 == 0 then 26 else 11) := by
  unfold knightShellCount
  rw [if_neg (by omega), if_neg (by omega)]
  -- 1. East edge: [-(k+6)+1, k+6] = [-(k+6)+1, -k] ++ [-k+1, k] ++ [k+1, k+6]
  have hE : countSeg (fun y => knightPred (((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int) + 1) (2 * (k + 6)) =
            countSeg (fun y => knightPred ((k : Int), y)) (-(k : Int) + 1) (2 * k) +
            (countSeg (fun y => knightT0 (k : Int) y) (-(k : Int) - 5) 6 +
             countSeg (fun y => knightT0 ((k : Int) - 1) y) ((k : Int) + 1) 6) := by
    have hlen : 2 * (k + 6) = (6 + 2 * k) + 6 := by omega
    rw [hlen, countSeg_add, countSeg_add]
    have hmid : countSeg (fun y => knightPred (((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int) + 1 + ((6 : Nat) : Int)) (2 * k) =
                countSeg (fun y => knightPred ((k : Int), y)) (-(k : Int) + 1) (2 * k) := by
      have hlo : -((k + 6 : Nat) : Int) + 1 + ((6 : Nat) : Int) = -(k : Int) + 1 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hx : ((k + 6 : Nat) : Int) = (k : Int) + 6 := by omega
      rw [hx]; exact knightPred_shift_x_pos (k : Int) _ (by omega)
    have hbot : countSeg (fun y => knightPred (((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int) + 1) 6 =
                countSeg (fun y => knightT0 (k : Int) y) (-(k : Int) - 5) 6 := by
      have hlo : -((k + 6 : Nat) : Int) + 1 = -(k : Int) - 5 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hx : ((k + 6 : Nat) : Int) = (k : Int) + 6 := by omega
      rw [hx, knightPred_shift_x_pos (k : Int) _ (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    have htop : countSeg (fun y => knightPred (((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int) + 1 + ((6 + 2 * k : Nat) : Int)) 6 =
                countSeg (fun y => knightT0 ((k : Int) - 1) y) ((k : Int) + 1) 6 := by
      have hlo : -((k + 6 : Nat) : Int) + 1 + ((6 + 2 * k : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hx : ((k + 6 : Nat) : Int) = (k : Int) + 6 := by omega
      rw [hx, knightPred_shift_x_pos (k : Int) _ (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_pos ⟨by omega, by omega⟩]
    rw [hmid, hbot, htop]; omega
  -- 2. North edge: [-(k+6), k+5] = [-(k+6), -(k+1)] ++ [-k, k-1] ++ [k, k+5]
  have hN : countSeg (fun x => knightPred (x, ((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int)) (2 * (k + 6)) =
            countSeg (fun x => knightPred (x, (k : Int))) (-(k : Int)) (2 * k) +
            (countSeg (fun x => knightT0 x (k : Int)) (-(k : Int) - 6) 6 +
             countSeg (fun x => knightT0 (x - 1) (k : Int)) (k : Int) 6) := by
    have hlen : 2 * (k + 6) = (6 + 2 * k) + 6 := by omega
    rw [hlen, countSeg_add, countSeg_add]
    have hmid : countSeg (fun x => knightPred (x, ((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int) + ((6 : Nat) : Int)) (2 * k) =
                countSeg (fun x => knightPred (x, (k : Int))) (-(k : Int)) (2 * k) := by
      have hlo : -((k + 6 : Nat) : Int) + ((6 : Nat) : Int) = -(k : Int) := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hy : ((k + 6 : Nat) : Int) = (k : Int) + 6 := by omega
      rw [hy]; exact knightPred_shift_y_pos _ (k : Int) (by omega)
    have hleft : countSeg (fun x => knightPred (x, ((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int)) 6 =
                 countSeg (fun x => knightT0 x (k : Int)) (-(k : Int) - 6) 6 := by
      have hlo : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hy : ((k + 6 : Nat) : Int) = (k : Int) + 6 := by omega
      rw [hy, knightPred_shift_y_pos _ (k : Int) (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    have hright : countSeg (fun x => knightPred (x, ((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int) + ((6 + 2 * k : Nat) : Int)) 6 =
                  countSeg (fun x => knightT0 (x - 1) (k : Int)) (k : Int) 6 := by
      have hlo : -((k + 6 : Nat) : Int) + ((6 + 2 * k : Nat) : Int) = (k : Int) := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hy : ((k + 6 : Nat) : Int) = (k : Int) + 6 := by omega
      rw [hy, knightPred_shift_y_pos _ (k : Int) (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_pos ⟨by omega, by omega⟩]
    rw [hmid, hleft, hright]; omega
  -- 3. West edge: [-(k+6), k+5] = [-(k+6), -(k+1)] ++ [-k, k-1] ++ [k, k+5]
  have hW : countSeg (fun y => knightPred (-((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int)) (2 * (k + 6)) =
            countSeg (fun y => knightPred (-(k : Int), y)) (-(k : Int)) (2 * k) +
            (countSeg (fun y => knightT0 (-(k : Int)) (y - 1)) (-(k : Int) - 6) 6 +
             countSeg (fun y => knightT0 (-(k : Int)) y) (k : Int) 6) := by
    have hlen : 2 * (k + 6) = (6 + 2 * k) + 6 := by omega
    rw [hlen, countSeg_add, countSeg_add]
    have hmid : countSeg (fun y => knightPred (-((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int) + ((6 : Nat) : Int)) (2 * k) =
                countSeg (fun y => knightPred (-(k : Int), y)) (-(k : Int)) (2 * k) := by
      have hlo : -((k + 6 : Nat) : Int) + ((6 : Nat) : Int) = -(k : Int) := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hx : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hx]; exact knightPred_shift_x_neg (-(k : Int)) _ (by omega)
    have hbot : countSeg (fun y => knightPred (-((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int)) 6 =
                countSeg (fun y => knightT0 (-(k : Int)) (y - 1)) (-(k : Int) - 6) 6 := by
      have hlo : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      rw [knightPred_shift_x_neg (-(k : Int)) (-(k : Int) - 6 + (i : Int)) (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨by omega, by omega⟩]
    have htop : countSeg (fun y => knightPred (-((k + 6 : Nat) : Int), y)) (-((k + 6 : Nat) : Int) + ((6 + 2 * k : Nat) : Int)) 6 =
                countSeg (fun y => knightT0 (-(k : Int)) y) (k : Int) 6 := by
      have hlo : -((k + 6 : Nat) : Int) + ((6 + 2 * k : Nat) : Int) = (k : Int) := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hx : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hx, knightPred_shift_x_neg (-(k : Int)) _ (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    rw [hmid, hbot, htop]; omega
  -- 4. South edge: [-(k+6)+1, k+6] = [-(k+6)+1, -k] ++ [-k+1, k] ++ [k+1, k+6]
  have hS : countSeg (fun x => knightPred (x, -((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int) + 1) (2 * (k + 6)) =
            countSeg (fun x => knightPred (x, -(k : Int))) (-(k : Int) + 1) (2 * k) +
            (countSeg (fun x => knightT0 x (-(k : Int) - 1)) (-(k : Int) - 5) 6 +
             countSeg (fun x => knightT0 x (-(k : Int))) ((k : Int) + 1) 6) := by
    have hlen : 2 * (k + 6) = (6 + 2 * k) + 6 := by omega
    rw [hlen, countSeg_add, countSeg_add]
    have hmid : countSeg (fun x => knightPred (x, -((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int) + 1 + ((6 : Nat) : Int)) (2 * k) =
                countSeg (fun x => knightPred (x, -(k : Int))) (-(k : Int) + 1) (2 * k) := by
      have hlo : -((k + 6 : Nat) : Int) + 1 + ((6 : Nat) : Int) = -(k : Int) + 1 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hy : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hy]; exact knightPred_shift_y_neg _ (-(k : Int)) (by omega)
    have hleft : countSeg (fun x => knightPred (x, -((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int) + 1) 6 =
                 countSeg (fun x => knightT0 x (-(k : Int) - 1)) (-(k : Int) - 5) 6 := by
      have hlo : -((k + 6 : Nat) : Int) + 1 = -(k : Int) - 5 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hy : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hy, knightPred_shift_y_neg _ (-(k : Int)) (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨by omega, by omega⟩]
    have hright : countSeg (fun x => knightPred (x, -((k + 6 : Nat) : Int))) (-((k + 6 : Nat) : Int) + 1 + ((6 + 2 * k : Nat) : Int)) 6 =
                  countSeg (fun x => knightT0 x (-(k : Int))) ((k : Int) + 1) 6 := by
      have hlo : -((k + 6 : Nat) : Int) + 1 + ((6 + 2 * k : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hlo]
      apply countSeg_congr; intro i hi
      have hy : -((k + 6 : Nat) : Int) = -(k : Int) - 6 := by omega
      rw [hy, knightPred_shift_y_neg _ (-(k : Int)) (by omega)]
      unfold knightPred; dsimp only
      rw [if_neg (by simp only [shell]; omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    rw [hmid, hleft, hright]; omega
  -- Evaluate the 8 length-6 tile counts!
  have hshift_N : countSeg (fun x => knightT0 (x - 1) (k : Int)) (k : Int) 6 =
                  countSeg (fun x => knightT0 x (k : Int)) ((k : Int) - 1) 6 :=
    countSeg_sub_one (fun x => knightT0 x (k : Int)) (k : Int) 6
  have hshift_W : countSeg (fun y => knightT0 (-(k : Int)) (y - 1)) (-(k : Int) - 6) 6 =
                  countSeg (fun y => knightT0 (-(k : Int)) y) (-(k : Int) - 7) 6 := by
    have h := countSeg_sub_one (fun y => knightT0 (-(k : Int)) y) (-(k : Int) - 6) 6
    have e : -(k : Int) - 6 - 1 = -(k : Int) - 7 := by omega
    rw [e] at h; exact h
  rw [hE, hN, hW, hS, hshift_N, hshift_W,
      count_T0_y6, count_T0_y6, count_T0_x6, count_T0_x6,
      count_T0_y6, count_T0_y6, count_T0_x6, count_T0_x6]
  have hm1 : ((k : Int) % 6) = ((k % 6 : Nat) : Int) := by omega
  have hm2 : (((k : Int) - 1) % 6) = (((k % 6 + 5) % 6 : Nat) : Int) := by omega
  have hm3 : ((-(k : Int)) % 6) = (((6 - k % 6) % 6 : Nat) : Int) := by omega
  have hm4 : ((k : Int) % 3) = (((k % 6) % 3 : Nat) : Int) := by omega
  have hm5 : ((-(k : Int) - 1) % 3) = (((2 - (k % 6) % 3) % 3 : Nat) : Int) := by omega
  have hm6 : ((-(k : Int)) % 3) = (((3 - (k % 6) % 3) % 3 : Nat) : Int) := by omega
  have hk3 : k % 3 = (k % 6) % 3 := by omega
  rw [hm1, hm2, hm3, hm4, hm5, hm6, hk3]
  have hts := tile_step_sum (k % 6) (Nat.mod_lt k (by omega))
  omega

/-- **Theorem E (Exact Period-6 Shell Count Formula for A308885, all `k ≥ 7`):**
Locks in at shell `k = 7` and holds unconditionally for all `k ≥ 7`. -/
theorem knight_shell_count (m : Nat) :
    (m ≥ 2 → knightShellCount (6 * m) = 26 * m - 1) ∧
    (m ≥ 1 → knightShellCount (6 * m + 1) = 11 * m) ∧
    (m ≥ 1 → knightShellCount (6 * m + 2) = 11 * m + 2) ∧
    (m ≥ 1 → knightShellCount (6 * m + 3) = 26 * m + 12) ∧
    (m ≥ 1 → knightShellCount (6 * m + 4) = 11 * m + 8) ∧
    (m ≥ 1 → knightShellCount (6 * m + 5) = 11 * m + 6) := by
  induction m with
  | zero => exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | succ m ih =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hm
      by_cases hm2 : m = 1
      · subst hm2; decide
      · have hstep := knightShellCount_step (6 * m) (by omega)
        have heq : 6 * (m + 1) = 6 * m + 6 := by omega
        rw [heq, hstep, ih.1 (by omega)]
        have h3 : (6 * m) % 3 = 0 := by omega
        rw [h3]; simp; omega
    · intro hm
      by_cases hm1 : m = 0
      · subst hm1; decide
      · have hstep := knightShellCount_step (6 * m + 1) (by omega)
        have heq : 6 * (m + 1) + 1 = (6 * m + 1) + 6 := by omega
        rw [heq, hstep, ih.2.1 (by omega)]
        have h3 : (6 * m + 1) % 3 = 1 := by omega
        rw [h3]; simp; omega
    · intro hm
      by_cases hm1 : m = 0
      · subst hm1; decide
      · have hstep := knightShellCount_step (6 * m + 2) (by omega)
        have heq : 6 * (m + 1) + 2 = (6 * m + 2) + 6 := by omega
        rw [heq, hstep, ih.2.2.1 (by omega)]
        have h3 : (6 * m + 2) % 3 = 2 := by omega
        rw [h3]; simp; omega
    · intro hm
      by_cases hm1 : m = 0
      · subst hm1; decide
      · have hstep := knightShellCount_step (6 * m + 3) (by omega)
        have heq : 6 * (m + 1) + 3 = (6 * m + 3) + 6 := by omega
        rw [heq, hstep, ih.2.2.2.1 (by omega)]
        have h3 : (6 * m + 3) % 3 = 0 := by omega
        rw [h3]; simp; omega
    · intro hm
      by_cases hm1 : m = 0
      · subst hm1; decide
      · have hstep := knightShellCount_step (6 * m + 4) (by omega)
        have heq : 6 * (m + 1) + 4 = (6 * m + 4) + 6 := by omega
        rw [heq, hstep, ih.2.2.2.2.1 (by omega)]
        have h3 : (6 * m + 4) % 3 = 1 := by omega
        rw [h3]; simp; omega
    · intro hm
      by_cases hm1 : m = 0
      · subst hm1; decide
      · have hstep := knightShellCount_step (6 * m + 5) (by omega)
        have heq : 6 * (m + 1) + 5 = (6 * m + 5) + 6 := by omega
        rw [heq, hstep, ih.2.2.2.2.2 (by omega)]
        have h3 : (6 * m + 5) % 3 = 2 := by omega
        rw [h3]; simp; omega

/-- Cumulative knight count in the box `[-k, k]²` (total `(2k + 1)²` cells). -/
def knightBoxCount : Nat → Nat
  | 0 => 1
  | k + 1 => knightBoxCount k + knightShellCount (k + 1)

/-- Exact 6-shell block sum: for every `m ≥ 1`, shells `6m+1` through `6m+6` contain
exactly `96m + 53` knights out of `288m + 168` cells! -/
theorem knightBoxCount_step6 (m : Nat) (hm : m ≥ 1) :
    knightBoxCount (6 * (m + 1)) = knightBoxCount (6 * m) + (96 * m + 53) := by
  have e1 : 6 * (m + 1) = ((((6 * m + 1) + 1) + 1) + 1 + 1) + 1 := by omega
  rw [e1]
  simp only [knightBoxCount]
  have h1 := (knight_shell_count m).2.1 hm
  have h2 := (knight_shell_count m).2.2.1 hm
  have h3 := (knight_shell_count m).2.2.2.1 hm
  have h4 := (knight_shell_count m).2.2.2.2.1 hm
  have h5 := (knight_shell_count m).2.2.2.2.2 hm
  have h6 := (knight_shell_count (m + 1)).1 (by omega)
  have e2 : 6 * m + 1 + 1 = 6 * m + 2 := by omega
  have e3 : 6 * m + 1 + 1 + 1 = 6 * m + 3 := by omega
  have e4 : 6 * m + 1 + 1 + 1 + 1 = 6 * m + 4 := by omega
  have e5 : 6 * m + 1 + 1 + 1 + 1 + 1 = 6 * m + 5 := by omega
  have e6 : 6 * m + 1 + 1 + 1 + 1 + 1 + 1 = 6 * (m + 1) := by omega
  rw [e6, e5, e4, e3, e2, h1, h2, h3, h4, h5, h6]
  omega

/-- **Theorem F (Exact Closed-Form Box Count & Asymptotic Density `1/3` of A308885):**
For every `m ≥ 1`, `knightBoxCount (6 * m) = 48 * m * m + 5 * m`, whereas the box
`[-6m, 6m]²` has `(12m + 1)² = 144m² + 24m + 1` cells. Hence
`3 * knightBoxCount (6 * m) + 9 * m + 1 = (12 * m + 1) * (12 * m + 1)`,
proving exact asymptotic jamming density `lim_{k → ∞} C(k) / (2k + 1)² = 1/3`. -/
theorem knightBoxCount_exact_6m (m : Nat) (hm : m ≥ 1) :
    knightBoxCount (6 * m) = 48 * m * m + 5 * m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · rw [knightBoxCount_step6 m (by omega), ih (by omega)]
      have hsq : 48 * (m + 1) * (m + 1) = 48 * m * m + 96 * m + 48 := by
        rw [Nat.mul_add 48 m 1, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      omega

theorem knight_density_one_third_exact (m : Nat) (hm : m ≥ 1) :
    3 * knightBoxCount (6 * m) + 9 * m + 1 = (2 * (6 * m) + 1) * (2 * (6 * m) + 1) := by
  rw [knightBoxCount_exact_6m m hm]
  have hsq : (2 * (6 * m) + 1) * (2 * (6 * m) + 1) = 144 * m * m + 24 * m + 1 := by
    have h1 : 2 * (6 * m) = 12 * m := by omega
    rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h2 : 12 * m * (12 * m) = 144 * m * m := by
      rw [Nat.mul_assoc, Nat.mul_left_comm m 12 m, ← Nat.mul_assoc]
      have : 12 * 12 = 144 := by decide
      rw [← Nat.mul_assoc, this]
    omega
  have h3 : 3 * (48 * m * m) = 144 * m * m := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hsq, Nat.mul_add, h3]
  omega

end Stendhal
