import Stendhal.LFMIS

/-
Stendhal.BackwardDegree

Exact backward-degree bound for the chess knight `(2, 1)` on the counterclockwise square spiral:
every vertex `u ∈ ℤ × ℤ` has at most 4 knight-neighbors with strictly smaller `spiralIdx`.
This directly explains why the First-Fit Grundy coloring `A308884(n)` satisfies `A308884(n) ≤ 4`
for every `n ≥ 0`.
-/

namespace Stendhal

/-- List of all 8 knight displacements. -/
private def kMoves : List (Int × Int) :=
  [(2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)]

/-- Number of knight neighbors of `p` with strictly smaller `spiralIdx`. -/
def backwardKnightDeg (p : Int × Int) : Nat :=
  (kMoves.filter fun m => decide (spiralIdx (p.1 + m.1, p.2 + m.2) < spiralIdx p)).length

/-- For any two opposite displacements `m` and `-m`, at least one of `p + m` and `p - m`
has shell ≥ `shell p` (actually, if `shell (p + m) < shell p` and `shell (p - m) < shell p`,
that violates the triangle inequality `2 * shell p ≤ shell (p + m) + shell (p - m)`!). -/
private theorem not_both_shell_lt (p m : Int × Int) :
    ¬(shell (p.1 + m.1, p.2 + m.2) < shell p ∧ shell (p.1 - m.1, p.2 - m.2) < shell p) := by
  intro ⟨h1, h2⟩
  simp only [shell] at h1 h2
  omega

/-- Even stronger: for EVERY `p ∈ ℤ × ℤ` and EVERY nonzero displacement `m`, it is impossible
for BOTH `p + m` and `p - m` to have strictly smaller `spiralIdx` than `p`! -/
theorem not_both_earlier (p m : Int × Int) :
    ¬(spiralIdx (p.1 + m.1, p.2 + m.2) < spiralIdx p ∧
      spiralIdx (p.1 - m.1, p.2 - m.2) < spiralIdx p) := by
  intro ⟨h1, h2⟩
  -- Neither neighbor can have strictly larger shell than p
  have hle1 : shell (p.1 + m.1, p.2 + m.2) ≤ shell p := by
    by_cases hgt : shell p < shell (p.1 + m.1, p.2 + m.2)
    · exfalso; exact Nat.not_lt.mpr (Nat.le_of_lt (spiralIdx_lt_of_shell_lt _ _ hgt)) h1
    · omega
  have hle2 : shell (p.1 - m.1, p.2 - m.2) ≤ shell p := by
    by_cases hgt : shell p < shell (p.1 - m.1, p.2 - m.2)
    · exfalso; exact Nat.not_lt.mpr (Nat.le_of_lt (spiralIdx_lt_of_shell_lt _ _ hgt)) h2
    · omega
  -- If shell p = 0, spiralIdx p = 0 so h1 is impossible
  by_cases hk0 : shell p = 0
  · have hp0 : p = (0, 0) := (shell_zero_iff p).mp hk0
    subst hp0; simp [spiralIdx, shell] at h1
  · rcases p with ⟨x, y⟩
    rcases m with ⟨dx, dy⟩
    generalize hkeq : shell (x, y) = k at hk0 hle1 hle2
    have hk1 : k ≥ 1 := by omega
    have hx_le : -(k : Int) ≤ x ∧ x ≤ (k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
    have hy_le : -(k : Int) ≤ y ∧ y ≤ (k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
    have hside : x = (k : Int) ∨ x = -(k : Int) ∨ y = (k : Int) ∨ y = -(k : Int) := by
      have : max x.natAbs y.natAbs = k := hkeq; omega
    have h1b : -(k : Int) ≤ x + dx ∧ x + dx ≤ (k : Int) ∧ -(k : Int) ≤ y + dy ∧ y + dy ≤ (k : Int) := by
      simp only [shell] at hle1; omega
    have h2b : -(k : Int) ≤ x - dx ∧ x - dx ≤ (k : Int) ∧ -(k : Int) ≤ y - dy ∧ y - dy ≤ (k : Int) := by
      simp only [shell] at hle2; omega
    have hsq1 := sq_two_k_minus_one k hk1
    have hge := sq_two_k_ge k hk1
    -- Key geometric fact: since both x ± dx ∈ [-k, k] and y ± dy ∈ [-k, k]:
    --   if x = k or x = -k, then dx = 0!
    --   if y = k or y = -k, then dy = 0!
    -- So (x + dx, y + dy) and (x - dx, y - dy) lie on the SAME straight line along the SAME edge of shell k,
    -- symmetric around (x, y), so one of them has LARGER spiralIdx than (x, y)!!
    by_cases he : x = (k : Int) ∧ y > -(k : Int)
    · have hdx0 : dx = 0 := by omega
      subst hdx0
      rw [spiralIdx_east hkeq hk1 he] at h1 h2
      have hsh1 : shell (x + 0, y + dy) = k := by simp only [shell]; omega
      have hsh2 : shell (x - 0, y - dy) = k := by simp only [shell]; omega
      by_cases hy1 : y + dy > -(k : Int)
      · rw [spiralIdx_east hsh1 hk1 ⟨by omega, hy1⟩] at h1
        by_cases hy2 : y - dy > -(k : Int)
        · rw [spiralIdx_east hsh2 hk1 ⟨by omega, hy2⟩] at h2; omega
        · rw [spiralIdx_south hsh2 hk1 (by omega) (by omega) (by omega)] at h2; omega
      · rw [spiralIdx_south hsh1 hk1 (by omega) (by omega) (by omega)] at h1; omega
    · by_cases hn : y = (k : Int)
      · have hdy0 : dy = 0 := by omega
        subst hdy0
        rw [spiralIdx_north hkeq hk1 he hn] at h1 h2
        have hsh1 : shell (x + dx, y + 0) = k := by simp only [shell]; omega
        have hsh2 : shell (x - dx, y - 0) = k := by simp only [shell]; omega
        -- Notice: x < k (since ¬he and y = k > -k), so x + dx and x - dx cannot both be > x!
        by_cases h1e : x + dx = (k : Int) ∧ y + 0 > -(k : Int)
        · -- Then dx > 0, so x - dx < x -> North edge with smaller x -> LARGER spiralIdx!
          rw [spiralIdx_north hsh2 hk1 (by omega) (by omega)] at h2; omega
        · rw [spiralIdx_north hsh1 hk1 h1e (by omega)] at h1
          by_cases h2e : x - dx = (k : Int) ∧ y - 0 > -(k : Int)
          · omega
          · rw [spiralIdx_north hsh2 hk1 h2e (by omega)] at h2; omega
      · by_cases hw : x = -(k : Int)
        · have hdx0 : dx = 0 := by omega
          subst hdx0
          rw [spiralIdx_west hkeq hk1 he hn hw] at h1 h2
          have hsh1 : shell (x + 0, y + dy) = k := by simp only [shell]; omega
          have hsh2 : shell (x - 0, y - dy) = k := by simp only [shell]; omega
          by_cases h1n : y + dy = (k : Int)
          · -- Then dy > 0, so y - dy < y -> West edge with smaller y -> LARGER spiralIdx!
            rw [spiralIdx_west hsh2 hk1 (by omega) (by omega) (by omega)] at h2; omega
          · rw [spiralIdx_west hsh1 hk1 (by omega) h1n (by omega)] at h1
            by_cases h2n : y - dy = (k : Int)
            · omega
            · rw [spiralIdx_west hsh2 hk1 (by omega) h2n (by omega)] at h2; omega
        · have hs : y = -(k : Int) := by omega
          have hdy0 : dy = 0 := by omega
          subst hdy0
          rw [spiralIdx_south hkeq hk1 he hn hw] at h1 h2
          have hsh1 : shell (x + dx, y + 0) = k := by simp only [shell]; omega
          have hsh2 : shell (x - dx, y - 0) = k := by simp only [shell]; omega
          by_cases h1w : x + dx = -(k : Int)
          · -- Then dx < 0, so x - dx > x -> South edge with larger x -> LARGER spiralIdx!
            rw [spiralIdx_south hsh2 hk1 (by omega) (by omega) (by omega)] at h2; omega
          · rw [spiralIdx_south hsh1 hk1 (by omega) (by omega) h1w] at h1
            by_cases h2w : x - dx = -(k : Int)
            · omega
            · rw [spiralIdx_south hsh2 hk1 (by omega) (by omega) h2w] at h2; omega

/-- **Theorem G (Universal Backward-Degree Bound for Any Symmetric Leaper / `A308884`):**
Pairing the 8 knight moves into 4 antipodal pairs `{m, -m}`, at most one move in each pair
can have strictly smaller `spiralIdx` than `p`. Hence `backwardKnightDeg p ≤ 4` for all `p ∈ ℤ × ℤ`. -/
theorem backwardKnightDeg_le_four (p : Int × Int) : backwardKnightDeg p ≤ 4 := by
  have hpair : ∀ dx dy : Int,
      (if decide (spiralIdx (p.1 + dx, p.2 + dy) < spiralIdx p) then 1 else 0) +
      (if decide (spiralIdx (p.1 + (-dx), p.2 + (-dy)) < spiralIdx p) then 1 else 0) ≤ 1 := by
    intro dx dy
    have hnb := not_both_earlier p (dx, dy)
    have e1 : p.1 + (-dx) = p.1 - dx := by omega
    have e2 : p.2 + (-dy) = p.2 - dy := by omega
    rw [e1, e2]
    by_cases h1 : spiralIdx (p.1 + dx, p.2 + dy) < spiralIdx p <;>
    by_cases h2 : spiralIdx (p.1 - dx, p.2 - dy) < spiralIdx p <;>
    simp [h1, h2] at hnb ⊢
  have p1 := hpair 2 1
  have p2 := hpair 2 (-1)
  have p3 := hpair 1 2
  have p4 := hpair 1 (-2)
  simp only [Int.neg_neg] at p2 p4
  unfold backwardKnightDeg kMoves
  simp only [List.filter_cons, List.filter_nil]
  have hlen : ∀ (b : Bool) (x : Int × Int) (l : List (Int × Int)),
      (if b then x :: l else l).length = (if b then 1 else 0) + l.length := by
    intro b x l; cases b <;> simp [Nat.add_comm]
  repeat rw [hlen]
  simp only [List.length_nil]
  omega

end Stendhal
