import Stendhal.Spiral
import Stendhal.LFMIS
import Stendhal.FirstQuadrant

/-
Stendhal.Tolerance

Exact classification of `r`-Tolerance / Threshold Stendhal (defective LFMIS: place a piece
at `u` iff strictly fewer than `r` earlier adjacent cells are occupied) on `ℤ × ℤ` and `ℕ × ℕ`:

1. Universal Antipodal Backward-Degree & Saturation Threshold (`z2_not_both_earlier_gen`,
   `z2_backwardDeg_le_half`, `z2_tolLfmis_saturates`, `fq_not_both_earlier_gen`,
   `fq_tolLfmis_saturates`): for EVERY finite symmetric move set `L = -L` (`(0,0) ∉ L`),
   every vertex has at most `|L|/2` strictly earlier neighbors on BOTH `ℤ²` (`spiralIdx`)
   and `ℕ²` (`fqIdx`); hence for every `r > |L|/2`, `r`-tolerance Stendhal occupies every
   lattice point (exact density `1`).
2. Tolerance-Induced Domain-Wall Nucleation for Vazir `(1, 0)` at `r = 2` on `ℤ²`
   (`z2_vazir_tol2_eq`): exact closed-form `if x > |y| then (x + y) % 2 == 1 else (x + y) % 2 == 0`
   on all of `ℤ²` (density `1/2`, zero density gain from `r = 1` to `r = 2`).
3. Exact `r = 2` First-Quadrant Classifications on `ℕ²`:
   - `fq_vazir_tol2_eq`: Vazir `(1, 0)`, `r = 2` is identically `y == 0 || (x + y) % 2 == 0`.
   - `fq_fers_tol2_eq`: Fers `(1, 1)`, `r = 2` is identically `y % 2 == 0 || x == 0 || x == y`.
4. Parity-Inverted Self-Healing of First-Quadrant Knights at `r = 2` on `ℕ²`
   (`fq_knight_tol2_eq`, `fq_knight_tol2_self_healing`, `fq_knight_tol2_shell_count`,
   `fq_knight_tol2_box_count_exact`): differs from the ODD checkerboard `(x + y) % 2 == 1`
   at exactly 14 coordinates inside `[0, 6]²`, self-heals at shell `k = 7` into the opposite
   checkerboard from `A392181` (`r = 1`), and satisfies `2 * C₂(k) = (k + 1)² - (k + 1) % 2 + 8`
   for all `k ≥ 6` (exact density `1/2`).
-/

namespace Stendhal

-- ============================================================================
-- 1. General r-Tolerance Stendhal Definition & Uniqueness on ℤ² and ℕ²
-- ============================================================================

/-- Count how many moves `m ∈ L` land on a strictly earlier `ℤ²` cell where `f` is true. -/
def z2EarlierAttackCount (L : List (Int × Int)) (n : Nat) (f : ∀ m < n, Bool) : Nat :=
  let u := spiralCoord n
  L.foldl (fun acc d =>
    let v := (u.1 + d.1, u.2 + d.2)
    let j := spiralIdx v
    if h : j < n then if f j h then acc + 1 else acc else acc) 0

/-- Exact `r`-tolerance Stendhal placement on `ℤ²` indexed by `spiralIdx`. -/
noncomputable def z2TolLfmisIdx (L : List (Int × Int)) (r : Nat) : Nat → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n rec => decide (z2EarlierAttackCount L n rec < r))

noncomputable def z2TolLfmis (L : List (Int × Int)) (r : Nat) (p : Int × Int) : Bool :=
  z2TolLfmisIdx L r (spiralIdx p)

/-- Count how many moves `m ∈ L` land on a strictly earlier `ℤ²` cell satisfying `P`. -/
def z2EarlierPredCount (L : List (Int × Int)) (P : Int × Int → Bool) (u : Int × Int) : Nat :=
  L.foldl (fun acc d =>
    let v := (u.1 + d.1, u.2 + d.2)
    if spiralIdx v < spiralIdx u && P v then acc + 1 else acc) 0

private theorem z2EarlierAttackCount_eq_pred (L : List (Int × Int)) (n : Nat)
    (f : ∀ m < n, Bool) (P : Int × Int → Bool)
    (hagree : ∀ (m : Nat) (hm : m < n), f m hm = P (spiralCoord m)) :
    z2EarlierAttackCount L n f = z2EarlierPredCount L P (spiralCoord n) := by
  unfold z2EarlierAttackCount z2EarlierPredCount
  rw [spiralIdx_spiralCoord]
  have hgen : ∀ (M : List (Int × Int)) (acc : Nat),
      M.foldl (fun a d =>
        let v := ((spiralCoord n).1 + d.1, (spiralCoord n).2 + d.2)
        let j := spiralIdx v
        if h : j < n then if f j h then a + 1 else a else a) acc =
      M.foldl (fun a d =>
        let v := ((spiralCoord n).1 + d.1, (spiralCoord n).2 + d.2)
        if spiralIdx v < n && P v then a + 1 else a) acc := by
    intro M
    induction M with
    | nil => intro acc; rfl
    | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hlt : spiralIdx ((spiralCoord n).1 + d.1, (spiralCoord n).2 + d.2) < n
      · rw [dif_pos hlt]
        have hf : f _ hlt = P ((spiralCoord n).1 + d.1, (spiralCoord n).2 + d.2) := by
          rw [hagree _ hlt, spiralCoord_spiralIdx]
        rw [hf]
        cases hP : P ((spiralCoord n).1 + d.1, (spiralCoord n).2 + d.2)
        · simp only [hlt, decide_true, Bool.true_and]; exact ih acc
        · simp only [hlt, decide_true, Bool.true_and, ite_true]; exact ih (acc + 1)
      · rw [dif_neg hlt]
        simp only [hlt, decide_false, Bool.false_and]; exact ih acc
  exact hgen L 0

/-- Universal uniqueness characterization of `z2TolLfmis` on `ℤ²`. -/
theorem z2TolLfmis_unique (L : List (Int × Int)) (r : Nat) (P : Int × Int → Bool)
    (hspec : ∀ u : Int × Int, P u = decide (z2EarlierPredCount L P u < r)) :
    ∀ p : Int × Int, z2TolLfmis L r p = P p := by
  have hIdx : ∀ n : Nat, z2TolLfmisIdx L r n = P (spiralCoord n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have heq : z2TolLfmisIdx L r n =
          decide (z2EarlierAttackCount L n (fun m _ => z2TolLfmisIdx L r m) < r) :=
        WellFounded.fix_eq Nat.lt_wfRel.wf _ n
      rw [heq, z2EarlierAttackCount_eq_pred L n _ P ih, ← hspec (spiralCoord n)]
  intro p
  unfold z2TolLfmis
  rw [hIdx (spiralIdx p), spiralCoord_spiralIdx]

-- First-quadrant `r`-tolerance Stendhal on `ℕ × ℕ`
def fqEarlierAttackCount (L : List (Int × Int)) (n : Nat) (f : ∀ m < n, Bool) : Nat :=
  let u := fqCoord n
  L.foldl (fun acc d =>
    let nx : Int := (u.1 : Int) + d.1
    let ny : Int := (u.2 : Int) + d.2
    if nx < 0 || ny < 0 then acc
    else
      let v := (nx.toNat, ny.toNat)
      let j := fqIdx v
      if h : j < n then if f j h then acc + 1 else acc else acc) 0

noncomputable def fqTolLfmisIdx (L : List (Int × Int)) (r : Nat) : Nat → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n rec => decide (fqEarlierAttackCount L n rec < r))

noncomputable def fqTolLfmis (L : List (Int × Int)) (r : Nat) (p : Nat × Nat) : Bool :=
  fqTolLfmisIdx L r (fqIdx p)

def fqEarlierPredCount (L : List (Int × Int)) (P : Nat × Nat → Bool) (u : Nat × Nat) : Nat :=
  L.foldl (fun acc d =>
    let nx : Int := (u.1 : Int) + d.1
    let ny : Int := (u.2 : Int) + d.2
    if nx < 0 || ny < 0 then acc
    else
      let v := (nx.toNat, ny.toNat)
      if fqIdx v < fqIdx u && P v then acc + 1 else acc) 0

private theorem fqEarlierAttackCount_eq_pred (L : List (Int × Int)) (n : Nat)
    (f : ∀ m < n, Bool) (P : Nat × Nat → Bool)
    (hagree : ∀ (m : Nat) (hm : m < n), f m hm = P (fqCoord m)) :
    fqEarlierAttackCount L n f = fqEarlierPredCount L P (fqCoord n) := by
  unfold fqEarlierAttackCount fqEarlierPredCount
  rw [fqIdx_fqCoord]
  have hgen : ∀ (M : List (Int × Int)) (acc : Nat),
      M.foldl (fun a d =>
        let nx : Int := ((fqCoord n).1 : Int) + d.1
        let ny : Int := ((fqCoord n).2 : Int) + d.2
        if nx < 0 || ny < 0 then a
        else
          let v := (nx.toNat, ny.toNat)
          let j := fqIdx v
          if h : j < n then if f j h then a + 1 else a else a) acc =
      M.foldl (fun a d =>
        let nx : Int := ((fqCoord n).1 : Int) + d.1
        let ny : Int := ((fqCoord n).2 : Int) + d.2
        if nx < 0 || ny < 0 then a
        else
          let v := (nx.toNat, ny.toNat)
          if fqIdx v < n && P v then a + 1 else a) acc := by
    intro M
    induction M with
    | nil => intro acc; rfl
    | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hneg : (decide (((fqCoord n).1 : Int) + d.1 < 0) ||
                       decide (((fqCoord n).2 : Int) + d.2 < 0)) = true
      · rw [if_pos hneg, if_pos hneg]; exact ih acc
      · rw [if_neg hneg, if_neg hneg]
        by_cases hlt : fqIdx ((((fqCoord n).1 : Int) + d.1).toNat,
                              (((fqCoord n).2 : Int) + d.2).toNat) < n
        · rw [dif_pos hlt]
          have hf : f _ hlt = P ((((fqCoord n).1 : Int) + d.1).toNat,
                                 (((fqCoord n).2 : Int) + d.2).toNat) := by
            rw [hagree _ hlt, fqCoord_fqIdx]
          rw [hf]
          cases hP : P ((((fqCoord n).1 : Int) + d.1).toNat,
                        (((fqCoord n).2 : Int) + d.2).toNat)
          · simp only [hlt, decide_true, Bool.true_and]; exact ih acc
          · simp only [hlt, decide_true, Bool.true_and, ite_true]; exact ih (acc + 1)
        · rw [dif_neg hlt]
          simp only [hlt, decide_false, Bool.false_and]; exact ih acc
  exact hgen L 0

/-- Universal uniqueness characterization of `fqTolLfmis` on `ℕ²`. -/
theorem fqTolLfmis_unique (L : List (Int × Int)) (r : Nat) (P : Nat × Nat → Bool)
    (hspec : ∀ u : Nat × Nat, P u = decide (fqEarlierPredCount L P u < r)) :
    ∀ p : Nat × Nat, fqTolLfmis L r p = P p := by
  have hIdx : ∀ n : Nat, fqTolLfmisIdx L r n = P (fqCoord n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have heq : fqTolLfmisIdx L r n =
          decide (fqEarlierAttackCount L n (fun m _ => fqTolLfmisIdx L r m) < r) :=
        WellFounded.fix_eq Nat.lt_wfRel.wf _ n
      rw [heq, fqEarlierAttackCount_eq_pred L n _ P ih, ← hspec (fqCoord n)]
  intro p
  unfold fqTolLfmis
  rw [hIdx (fqIdx p), fqCoord_fqIdx]

-- ============================================================================
-- 2. Theorem 1: Universal Antipodal Backward-Degree & Saturation Threshold
-- ============================================================================

/-- **General Antipodal Lemma on `ℤ²`:** For EVERY `u ∈ ℤ²` and EVERY vector `d ∈ ℤ²`,
it is IMPOSSIBLE for both `u + d` and `u - d` to have strictly smaller `spiralIdx` than `u`! -/
theorem z2_not_both_earlier_gen (u d : Int × Int) :
    ¬(spiralIdx (u.1 + d.1, u.2 + d.2) < spiralIdx u ∧
      spiralIdx (u.1 - d.1, u.2 - d.2) < spiralIdx u) := by
  rintro ⟨h1, h2⟩
  rcases u with ⟨x, y⟩; rcases d with ⟨dx, dy⟩
  dsimp only at h1 h2
  have hle1 : shell (x + dx, y + dy) ≤ shell (x, y) := by
    by_cases hgt : shell (x, y) < shell (x + dx, y + dy)
    · exfalso; have := spiralIdx_lt_of_shell_lt _ _ hgt; omega
    · omega
  have hle2 : shell (x - dx, y - dy) ≤ shell (x, y) := by
    by_cases hgt : shell (x, y) < shell (x - dx, y - dy)
    · exfalso; have := spiralIdx_lt_of_shell_lt _ _ hgt; omega
    · omega
  generalize hkeq : shell (x, y) = k at hle1 hle2
  by_cases hk0 : k = 0
  · subst hk0
    have hu0 : (x, y) = (0, 0) := (shell_zero_iff _).mp hkeq
    rw [hu0] at h1; simp [spiralIdx, shell] at h1
  · have hk1 : k ≥ 1 := by omega
    have hsq := sq_two_k_minus_one k hk1
    have hge := sq_two_k_ge k hk1
    have hx : -(k : Int) ≤ x ∧ x ≤ (k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
    have hy : -(k : Int) ≤ y ∧ y ≤ (k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
    have hxp : -(k : Int) ≤ x + dx ∧ x + dx ≤ (k : Int) := by unfold shell at hle1; omega
    have hyp : -(k : Int) ≤ y + dy ∧ y + dy ≤ (k : Int) := by unfold shell at hle1; omega
    have hxm : -(k : Int) ≤ x - dx ∧ x - dx ≤ (k : Int) := by unfold shell at hle2; omega
    have hym : -(k : Int) ≤ y - dy ∧ y - dy ≤ (k : Int) := by unfold shell at hle2; omega
    have hsh_p : shell (x + dx, y + dy) = k := by
      unfold shell at hle1 ⊢; have : max x.natAbs y.natAbs = k := hkeq; omega
    have hsh_m : shell (x - dx, y - dy) = k := by
      unfold shell at hle2 ⊢; have : max x.natAbs y.natAbs = k := hkeq; omega
    by_cases he : x = (k : Int) ∧ y > -(k : Int)
    · have hdx0 : dx = 0 := by omega
      subst hdx0
      rw [spiralIdx_east hkeq hk1 he] at h1 h2
      by_cases hp1 : y + dy > -(k : Int)
      · rw [spiralIdx_east hsh_p hk1 ⟨by omega, hp1⟩] at h1
        by_cases hm1 : y - dy > -(k : Int)
        · rw [spiralIdx_east hsh_m hk1 ⟨by omega, hm1⟩] at h2; omega
        · rw [spiralIdx_south hsh_m hk1 (by omega) (by omega) (by omega)] at h2; omega
      · rw [spiralIdx_south hsh_p hk1 (by omega) (by omega) (by omega)] at h1; omega
    · by_cases hn : y = (k : Int)
      · have hdy0 : dy = 0 := by omega
        subst hdy0
        rw [spiralIdx_north hkeq hk1 he hn] at h1 h2
        by_cases hp1 : x + dx = (k : Int) ∧ y + 0 > -(k : Int)
        · rw [spiralIdx_north hsh_m hk1 (by omega) (by omega)] at h2; omega
        · rw [spiralIdx_north hsh_p hk1 hp1 (by omega)] at h1
          by_cases hm1 : x - dx = (k : Int) ∧ y - 0 > -(k : Int)
          · omega
          · rw [spiralIdx_north hsh_m hk1 hm1 (by omega)] at h2; omega
      · by_cases hw : x = -(k : Int)
        · have hdx0 : dx = 0 := by omega
          subst hdx0
          rw [spiralIdx_west hkeq hk1 he hn hw] at h1 h2
          by_cases hp1 : y + dy = (k : Int)
          · rw [spiralIdx_west hsh_m hk1 (by omega) (by omega) (by omega)] at h2; omega
          · rw [spiralIdx_west hsh_p hk1 (by omega) hp1 (by omega)] at h1
            by_cases hm1 : y - dy = (k : Int)
            · omega
            · rw [spiralIdx_west hsh_m hk1 (by omega) hm1 (by omega)] at h2; omega
        · have hs : y = -(k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
          have hdy0 : dy = 0 := by omega
          subst hdy0
          rw [spiralIdx_south hkeq hk1 he hn hw] at h1 h2
          by_cases hp1 : x + dx = -(k : Int)
          · rw [spiralIdx_south hsh_m hk1 (by omega) (by omega) (by omega)] at h2; omega
          · rw [spiralIdx_south hsh_p hk1 (by omega) (by omega) hp1] at h1
            by_cases hm1 : x - dx = -(k : Int)
            · omega
            · rw [spiralIdx_south hsh_m hk1 (by omega) (by omega) hm1] at h2; omega

/-- Helper: counting earlier neighbors over a list of antipodal pairs `H` (`L = H ++ -H`) is `≤ H.length`. -/
def symMoveList (H : List (Int × Int)) : List (Int × Int) :=
  H.flatMap (fun d => [d, (-d.1, -d.2)])

private theorem z2EarlierPredCount_foldl_add (M : List (Int × Int)) (P : Int × Int → Bool)
    (u : Int × Int) (acc : Nat) :
    M.foldl (fun a d =>
      let v := (u.1 + d.1, u.2 + d.2)
      if spiralIdx v < spiralIdx u && P v then a + 1 else a) acc =
    acc + z2EarlierPredCount M P u := by
  unfold z2EarlierPredCount
  induction M generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    by_cases hc : (decide (spiralIdx (u.1 + d.1, u.2 + d.2) < spiralIdx u) &&
                   P (u.1 + d.1, u.2 + d.2)) = true
    · rw [if_pos hc, if_pos hc, ih (acc + 1), ih 1]; omega
    · rw [if_neg hc, if_neg hc, ih acc, ih 0]; try omega

/-- **Theorem 1A (Universal Antipodal Backward-Degree Bound on `ℤ²`):**
For EVERY finite half-move list `H` (symmetric move set `L = symMoveList H`, size `2 * H.length`),
EVERY predicate `P`, and EVERY `u ∈ ℤ²`, the number of earlier `P`-occupied neighbors is `≤ H.length`. -/
theorem z2_backwardDeg_le_half (H : List (Int × Int)) (P : Int × Int → Bool) (u : Int × Int) :
    z2EarlierPredCount (symMoveList H) P u ≤ H.length := by
  induction H with
  | nil => simp [symMoveList, z2EarlierPredCount]
  | cons d ds ih =>
    unfold symMoveList z2EarlierPredCount at ih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons, List.length_cons]
    have hnot := z2_not_both_earlier_gen u d
    have hsub1 : u.1 + -d.1 = u.1 - d.1 := by omega
    have hsub2 : u.2 + -d.2 = u.2 - d.2 := by omega
    rw [hsub1, hsub2]
    by_cases h1 : (decide (spiralIdx (u.1 + d.1, u.2 + d.2) < spiralIdx u) &&
                   P (u.1 + d.1, u.2 + d.2)) = true
    · rw [if_pos h1]
      have h1lt : spiralIdx (u.1 + d.1, u.2 + d.2) < spiralIdx u := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
      have h2not : ¬(spiralIdx (u.1 - d.1, u.2 - d.2) < spiralIdx u) :=
        fun h2 => hnot ⟨h1lt, h2⟩
      have h2f : (decide (spiralIdx (u.1 - d.1, u.2 - d.2) < spiralIdx u) &&
                  P (u.1 - d.1, u.2 - d.2)) = false := by simp [h2not]
      rw [if_neg (by rw [h2f]; decide), z2EarlierPredCount_foldl_add]
      unfold z2EarlierPredCount; omega
    · rw [if_neg h1]
      by_cases h2 : (decide (spiralIdx (u.1 - d.1, u.2 - d.2) < spiralIdx u) &&
                     P (u.1 - d.1, u.2 - d.2)) = true
      · rw [if_pos h2, z2EarlierPredCount_foldl_add]; unfold z2EarlierPredCount; omega
      · rw [if_neg h2, z2EarlierPredCount_foldl_add]; unfold z2EarlierPredCount; omega

/-- **Theorem 1B (Universal Saturation Threshold on `ℤ²`):** -/
theorem z2_tolLfmis_saturates (H : List (Int × Int)) (r : Nat) (hr : r > H.length) :
    ∀ p : Int × Int, z2TolLfmis (symMoveList H) r p = true := by
  apply z2TolLfmis_unique (symMoveList H) r (fun _ => true)
  intro u
  have hle := z2_backwardDeg_le_half H (fun _ => true) u
  symm; simp only [decide_eq_true_eq]; omega

/-- **General Antipodal Lemma on `ℕ²` (`fqIdx`):** -/
theorem fq_not_both_earlier_gen (u : Nat × Nat) (d : Int × Int) :
    ¬(0 ≤ (u.1 : Int) + d.1 ∧ 0 ≤ (u.2 : Int) + d.2 ∧
      0 ≤ (u.1 : Int) - d.1 ∧ 0 ≤ (u.2 : Int) - d.2 ∧
      fqIdx (((u.1 : Int) + d.1).toNat, ((u.2 : Int) + d.2).toNat) < fqIdx u ∧
      fqIdx (((u.1 : Int) - d.1).toNat, ((u.2 : Int) - d.2).toNat) < fqIdx u) := by
  rintro ⟨hp1, hp2, hm1, hm2, h1, h2⟩
  rcases u with ⟨x, y⟩; rcases d with ⟨dx, dy⟩
  dsimp only at hp1 hp2 hm1 hm2 h1 h2
  have hpx : (((x : Int) + dx).toNat : Int) = (x : Int) + dx := Int.toNat_of_nonneg hp1
  have hpy : (((y : Int) + dy).toNat : Int) = (y : Int) + dy := Int.toNat_of_nonneg hp2
  have hmx : (((x : Int) - dx).toNat : Int) = (x : Int) - dx := Int.toNat_of_nonneg hm1
  have hmy : (((y : Int) - dy).toNat : Int) = (y : Int) - dy := Int.toNat_of_nonneg hm2
  have hle1 : fqShell (((x : Int) + dx).toNat, ((y : Int) + dy).toNat) ≤ fqShell (x, y) := by
    by_cases hgt : fqShell (x, y) < fqShell (((x : Int) + dx).toNat, ((y : Int) + dy).toNat)
    · exfalso; have := fqIdx_lt_of_shell_lt _ _ hgt; omega
    · omega
  have hle2 : fqShell (((x : Int) - dx).toNat, ((y : Int) - dy).toNat) ≤ fqShell (x, y) := by
    by_cases hgt : fqShell (x, y) < fqShell (((x : Int) - dx).toNat, ((y : Int) - dy).toNat)
    · exfalso; have := fqIdx_lt_of_shell_lt _ _ hgt; omega
    · omega
  generalize hkeq : fqShell (x, y) = k at hle1 hle2
  have hx : x ≤ k := by have : max x y = k := hkeq; omega
  have hy : y ≤ k := by have : max x y = k := hkeq; omega
  have hsh_p : fqShell (((x : Int) + dx).toNat, ((y : Int) + dy).toNat) = k := by
    unfold fqShell at hle1 hle2 ⊢; have : max x y = k := hkeq; omega
  have hsh_m : fqShell (((x : Int) - dx).toNat, ((y : Int) - dy).toNat) = k := by
    unfold fqShell at hle1 hle2 ⊢; have : max x y = k := hkeq; omega
  unfold fqIdx at h1 h2; dsimp only at h1 h2
  rw [hkeq, hsh_p] at h1; rw [hkeq, hsh_m] at h2
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte] at h1 h2
    by_cases hxk : x = k
    · have hdx0 : dx = 0 := by unfold fqShell at hle1 hle2; omega
      subst hdx0
      simp only [hxk, show ((k : Int) + 0).toNat = k by omega, show ((k : Int) - 0).toNat = k by omega, ↓reduceIte] at h1 h2
      omega
    · have hyk : y = k := by have : max x y = k := hkeq; omega
      have hdy0 : dy = 0 := by unfold fqShell at hle1 hle2; omega
      subst hdy0
      simp only [hxk, ↓reduceIte] at h1 h2
      by_cases hpxk : ((x : Int) + dx).toNat = k
      · simp only [hpxk, show ((x : Int) - dx).toNat ≠ k by omega, ↓reduceIte] at h1 h2; omega
      · simp only [hpxk, ↓reduceIte] at h1
        by_cases hmxk : ((x : Int) - dx).toNat = k
        · simp only [hmxk, ↓reduceIte] at h2; omega
        · simp only [hmxk, ↓reduceIte] at h2; omega
  · simp only [hodd, ↓reduceIte] at h1 h2
    by_cases hyk : y = k
    · have hdy0 : dy = 0 := by unfold fqShell at hle1 hle2; omega
      subst hdy0
      simp only [hyk, show ((k : Int) + 0).toNat = k by omega, show ((k : Int) - 0).toNat = k by omega, ↓reduceIte] at h1 h2
      omega
    · have hxk : x = k := by have : max x y = k := hkeq; omega
      have hdx0 : dx = 0 := by unfold fqShell at hle1 hle2; omega
      subst hdx0
      simp only [hyk, ↓reduceIte] at h1 h2
      by_cases hpyk : ((y : Int) + dy).toNat = k
      · simp only [hpyk, show ((y : Int) - dy).toNat ≠ k by omega, ↓reduceIte] at h1 h2; omega
      · simp only [hpyk, ↓reduceIte] at h1
        by_cases hmyk : ((y : Int) - dy).toNat = k
        · simp only [hmyk, ↓reduceIte] at h2; omega
        · simp only [hmyk, ↓reduceIte] at h2; omega

private theorem fqEarlierPredCount_foldl_add (M : List (Int × Int)) (P : Nat × Nat → Bool)
    (u : Nat × Nat) (acc : Nat) :
    M.foldl (fun a d =>
      let nx : Int := (u.1 : Int) + d.1
      let ny : Int := (u.2 : Int) + d.2
      if nx < 0 || ny < 0 then a
      else
        let v := (nx.toNat, ny.toNat)
        if fqIdx v < fqIdx u && P v then a + 1 else a) acc =
    acc + fqEarlierPredCount M P u := by
  unfold fqEarlierPredCount
  induction M generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    by_cases hneg : (decide ((u.1 : Int) + d.1 < 0) || decide ((u.2 : Int) + d.2 < 0)) = true
    · rw [if_pos hneg, if_pos hneg, ih acc, ih 0]; try omega
    · rw [if_neg hneg, if_neg hneg]
      by_cases hc : (decide (fqIdx (((u.1 : Int) + d.1).toNat, ((u.2 : Int) + d.2).toNat) < fqIdx u) &&
                     P (((u.1 : Int) + d.1).toNat, ((u.2 : Int) + d.2).toNat)) = true
      · rw [if_pos hc, if_pos hc, ih (acc + 1), ih 1]; omega
      · rw [if_neg hc, if_neg hc, ih acc, ih 0]; try omega

/-- **Theorem 1C (Universal Antipodal Backward-Degree Bound on `ℕ²`):** -/
theorem fq_backwardDeg_le_half (H : List (Int × Int)) (P : Nat × Nat → Bool) (u : Nat × Nat) :
    fqEarlierPredCount (symMoveList H) P u ≤ H.length := by
  induction H with
  | nil => simp [symMoveList, fqEarlierPredCount]
  | cons d ds ih =>
    unfold symMoveList fqEarlierPredCount at ih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons, List.length_cons]
    have hnot := fq_not_both_earlier_gen u d
    have hsub1 : (u.1 : Int) + -d.1 = (u.1 : Int) - d.1 := by omega
    have hsub2 : (u.2 : Int) + -d.2 = (u.2 : Int) - d.2 := by omega
    rw [hsub1, hsub2]
    by_cases hneg1 : (decide ((u.1 : Int) + d.1 < 0) || decide ((u.2 : Int) + d.2 < 0)) = true
    · rw [if_pos hneg1]
      by_cases hneg2 : (decide ((u.1 : Int) - d.1 < 0) || decide ((u.2 : Int) - d.2 < 0)) = true
      · rw [if_pos hneg2, fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
      · rw [if_neg hneg2]
        split
        · rw [fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
        · rw [fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
    · rw [if_neg hneg1]
      by_cases h1 : (decide (fqIdx (((u.1 : Int) + d.1).toNat, ((u.2 : Int) + d.2).toNat) < fqIdx u) &&
                     P (((u.1 : Int) + d.1).toNat, ((u.2 : Int) + d.2).toNat)) = true
      · rw [if_pos h1]
        by_cases hneg2 : (decide ((u.1 : Int) - d.1 < 0) || decide ((u.2 : Int) - d.2 < 0)) = true
        · rw [if_pos hneg2, fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
        · rw [if_neg hneg2]
          have hp : 0 ≤ (u.1 : Int) + d.1 ∧ 0 ≤ (u.2 : Int) + d.2 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hneg1; omega
          have hm : 0 ≤ (u.1 : Int) - d.1 ∧ 0 ≤ (u.2 : Int) - d.2 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hneg2; omega
          have h1lt : fqIdx (((u.1 : Int) + d.1).toNat, ((u.2 : Int) + d.2).toNat) < fqIdx u := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
          have h2not : ¬(fqIdx (((u.1 : Int) - d.1).toNat, ((u.2 : Int) - d.2).toNat) < fqIdx u) :=
            fun h2 => hnot ⟨hp.1, hp.2, hm.1, hm.2, h1lt, h2⟩
          have h2f : (decide (fqIdx (((u.1 : Int) - d.1).toNat, ((u.2 : Int) - d.2).toNat) < fqIdx u) &&
                      P (((u.1 : Int) - d.1).toNat, ((u.2 : Int) - d.2).toNat)) = false := by simp [h2not]
          rw [if_neg (by rw [h2f]; decide), fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
      · rw [if_neg h1]
        by_cases hneg2 : (decide ((u.1 : Int) - d.1 < 0) || decide ((u.2 : Int) - d.2 < 0)) = true
        · rw [if_pos hneg2, fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
        · rw [if_neg hneg2]
          split
          · rw [fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega
          · rw [fqEarlierPredCount_foldl_add]; unfold fqEarlierPredCount; omega

/-- **Theorem 1D (Universal Saturation Threshold on `ℕ²`):** -/
theorem fq_tolLfmis_saturates (H : List (Int × Int)) (r : Nat) (hr : r > H.length) :
    ∀ p : Nat × Nat, fqTolLfmis (symMoveList H) r p = true := by
  apply fqTolLfmis_unique (symMoveList H) r (fun _ => true)
  intro u
  have hle := fq_backwardDeg_le_half H (fun _ => true) u
  symm; simp only [decide_eq_true_eq]; omega

-- ============================================================================
-- 3. Theorem 2: Tolerance-Induced Domain-Wall Nucleation (Vazir r = 2 on ℤ²)
-- ============================================================================

def tolVazirMoves : List (Int × Int) := [(1, 0), (-1, 0), (0, 1), (0, -1)]
def tolFersMoves : List (Int × Int) := [(1, 1), (-1, -1), (1, -1), (-1, 1)]
def tolKnightMoves : List (Int × Int) :=
  [(2, 1), (-2, -1), (2, -1), (-2, 1), (1, 2), (-1, -2), (1, -2), (-1, 2)]

private theorem decide_ite_lt2 (b : Bool) :
    decide ((if b = true then 1 else 0) < 2) = true := by
  cases b <;> decide

private theorem decide_ite_zero_lt2 (b : Bool) :
    decide ((if b = true then 0 + 1 else 0) < 2) = true := by
  cases b <;> decide

private theorem decide_ite2_lt2 (b1 b2 : Bool) :
    decide ((if b2 = true then (if b1 = true then 0 + 1 else 0) + 1
             else (if b1 = true then 0 + 1 else 0)) < 2) = !(b1 && b2) := by
  cases b1 <;> cases b2 <;> decide

/-- Exact predicate for `r = 2` Vazir `(1, 0)` on `ℤ²`: East quadrant `x > |y|` has
inverted checkerboard parity, separated by a double-occupied domain wall along `x = |y|`. -/
def z2VazirTol2Pred (p : Int × Int) : Bool :=
  if p.1 > (p.2.natAbs : Int) then (p.1 + p.2) % 2 == 1
  else (p.1 + p.2) % 2 == 0

private theorem z2VazirTol2Pred_pos {x y : Int} (h : x > (y.natAbs : Int)) :
    z2VazirTol2Pred (x, y) = ((x + y) % 2 == 1) := by
  unfold z2VazirTol2Pred; dsimp only; rw [if_pos h]

private theorem z2VazirTol2Pred_neg {x y : Int} (h : ¬(x > (y.natAbs : Int))) :
    z2VazirTol2Pred (x, y) = ((x + y) % 2 == 0) := by
  unfold z2VazirTol2Pred; dsimp only; rw [if_neg h]

/-- **Theorem 2 (Domain-Wall Nucleation for Vazir `(1, 0)` at `r = 2` on `ℤ²`):** -/
theorem z2_vazir_tol2_eq :
    ∀ p : Int × Int, z2TolLfmis tolVazirMoves 2 p = z2VazirTol2Pred p := by
  apply z2TolLfmis_unique tolVazirMoves 2 z2VazirTol2Pred
  intro ⟨x, y⟩
  -- Helper: evaluate z2EarlierPredCount on the 4 Vazir moves explicitly!
  unfold z2EarlierPredCount tolVazirMoves
  simp only [List.foldl_cons, List.foldl_nil]
  -- Every neighbor is either strictly smaller shell, same shell earlier/later, or strictly larger shell.
  by_cases hsmall : shell (x, y) ≤ 2
  · -- Check [-2, 2]^2 by direct case split
    have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by unfold shell at hsmall; omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by unfold shell at hsmall; omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
  · -- shell (x, y) ≥ 3: clean 4-edge + 4-corner analysis!
    generalize hkeq : shell (x, y) = k at hsmall
    have hk3 : k ≥ 3 := by omega
    have hsq := sq_two_k_minus_one k (by omega)
    have hge := sq_two_k_ge k (by omega)
    have hlt_sh : ∀ a b : Int × Int, shell a < shell b → spiralIdx a < spiralIdx b :=
      spiralIdx_lt_of_shell_lt
    have hgt_sh : ∀ a b : Int × Int, shell b < shell a → ¬(spiralIdx a < spiralIdx b) :=
      fun a b h => Nat.not_lt_of_ge (Nat.le_of_lt (spiralIdx_lt_of_shell_lt b a h))
    have hidx_e : ∀ (y1 y2 : Int), -(k : Int) < y1 → y1 < y2 → y2 ≤ (k : Int) →
        spiralIdx ((k : Int), y1) < spiralIdx ((k : Int), y2) := by
      intro y1 y2 h1 h2 h3
      rw [spiralIdx_east (by unfold shell; omega) (by omega) ⟨rfl, h1⟩,
          spiralIdx_east (by unfold shell; omega) (by omega) ⟨rfl, by omega⟩]; omega
    have hidx_n : ∀ (x1 x2 : Int), -(k : Int) ≤ x2 → x2 < x1 → x1 ≤ (k : Int) →
        spiralIdx (x1, (k : Int)) < spiralIdx (x2, (k : Int)) := by
      intro x1 x2 h1 h2 h3
      by_cases hx1 : x1 = (k : Int)
      · subst hx1
        rw [spiralIdx_east (by unfold shell; omega) (by omega) ⟨rfl, by omega⟩,
            spiralIdx_north (by unfold shell; omega) (by omega) (by omega) rfl]; omega
      · rw [spiralIdx_north (by unfold shell; omega) (by omega) (by omega) rfl,
            spiralIdx_north (by unfold shell; omega) (by omega) (by omega) rfl]; omega
    have hidx_w : ∀ (y1 y2 : Int), -(k : Int) ≤ y2 → y2 < y1 → y1 ≤ (k : Int) →
        spiralIdx (-(k : Int), y1) < spiralIdx (-(k : Int), y2) := by
      intro y1 y2 h1 h2 h3
      by_cases hy1 : y1 = (k : Int)
      · subst hy1
        rw [spiralIdx_north (by unfold shell; omega) (by omega) (by omega) rfl,
            spiralIdx_west (by unfold shell; omega) (by omega) (by omega) (by omega) rfl]; omega
      · rw [spiralIdx_west (by unfold shell; omega) (by omega) (by omega) (by omega) rfl,
            spiralIdx_west (by unfold shell; omega) (by omega) (by omega) (by omega) rfl]; omega
    have hidx_s : ∀ (x1 x2 : Int), -(k : Int) ≤ x1 → x1 < x2 → x2 ≤ (k : Int) →
        spiralIdx (x1, -(k : Int)) < spiralIdx (x2, -(k : Int)) := by
      intro x1 x2 h1 h2 h3
      have hs1 : shell (x1, -(k : Int)) = k := by unfold shell; omega
      have hs2 : shell (x2, -(k : Int)) = k := by unfold shell; omega
      by_cases hx1 : x1 = -(k : Int)
      · subst hx1
        rw [spiralIdx_west hs1 (by omega) (by omega) (by omega) rfl,
            spiralIdx_south hs2 (by omega) (by omega) (by omega) (by omega)]; omega
      · rw [spiralIdx_south hs1 (by omega) (by omega) (by omega) (by omega),
            spiralIdx_south hs2 (by omega) (by omega) (by omega) (by omega)]; omega
    have hx_le : -(k : Int) ≤ x ∧ x ≤ (k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
    have hy_le : -(k : Int) ≤ y ∧ y ≤ (k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
    by_cases he : x = (k : Int) ∧ y > -(k : Int)
    · rcases he with ⟨rfl, hygt⟩
      simp only [Int.add_zero]
      have hl1 : ¬(spiralIdx ((k : Int) + 1, y) < spiralIdx ((k : Int), y)) :=
        hgt_sh _ _ (by unfold shell; omega)
      have hl3 : ¬(spiralIdx ((k : Int), y + 1) < spiralIdx ((k : Int), y)) := by
        by_cases hyk : y = (k : Int)
        · exact hgt_sh _ _ (by unfold shell; omega)
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (hidx_e y (y + 1) hygt (by omega) (by omega)))
      by_cases hyk : y = (k : Int)
      · subst hyk
        have hl2 : ¬(spiralIdx ((k : Int) + -1, (k : Int)) < spiralIdx ((k : Int), (k : Int))) := by
          have : spiralIdx ((k : Int), (k : Int)) < spiralIdx ((k : Int) + -1, (k : Int)) :=
            hidx_n (k : Int) ((k : Int) + -1) (by omega) (by omega) (by omega)
          omega
        simp only [hl1, hl2, hl3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [z2VazirTol2Pred_neg (by omega), decide_ite_zero_lt2]
        simp; omega
      · have hl2 : spiralIdx ((k : Int) + -1, y) < spiralIdx ((k : Int), y) :=
          hlt_sh _ _ (by unfold shell; omega)
        by_cases hy_bot : y = -(k : Int) + 1
        · have hl4 : ¬(spiralIdx ((k : Int), y + -1) < spiralIdx ((k : Int), y)) := by
            have hs1 : shell ((k : Int), y) = k := by unfold shell; omega
            have hs2 : shell ((k : Int), y + -1) = k := by unfold shell; omega
            have : spiralIdx ((k : Int), y) < spiralIdx ((k : Int), y + -1) := by
              rw [spiralIdx_east hs1 (by omega) ⟨rfl, hygt⟩,
                  spiralIdx_south hs2 (by omega) (by omega) (by omega) (by omega)]; omega
            omega
          simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [z2VazirTol2Pred_pos (by omega), decide_ite_zero_lt2]
          simp; omega
        · have hl4 : spiralIdx ((k : Int), y + -1) < spiralIdx ((k : Int), y) :=
            hidx_e (y + -1) y (by omega) (by omega) hy_le.2
          simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [decide_ite2_lt2]
          by_cases hdiag : y = (k : Int) - 1
          · rw [z2VazirTol2Pred_pos (by omega), z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_pos (by omega)]
            have h1' : (((k : Int) + -1 + y) % 2 == 0) = true := by simp; omega
            have h2' : (((k : Int) + (y + -1)) % 2 == 1) = false := by simp; omega
            have h0' : (((k : Int) + y) % 2 == 1) = true := by simp; omega
            rw [h1', h2', h0']; decide
          · rw [z2VazirTol2Pred_pos (by omega), z2VazirTol2Pred_pos (by omega), z2VazirTol2Pred_pos (by omega)]
            by_cases hp : ((k : Int) + y) % 2 = 1
            · have h1' : (((k : Int) + -1 + y) % 2 == 1) = false := by simp; omega
              have h2' : (((k : Int) + (y + -1)) % 2 == 1) = false := by simp; omega
              have h0' : (((k : Int) + y) % 2 == 1) = true := by simp; omega
              rw [h1', h2', h0']; decide
            · have h1' : (((k : Int) + -1 + y) % 2 == 1) = true := by simp; omega
              have h2' : (((k : Int) + (y + -1)) % 2 == 1) = true := by simp; omega
              have h0' : (((k : Int) + y) % 2 == 1) = false := by simp; omega
              rw [h1', h2', h0']; decide
    · by_cases hn : y = (k : Int)
      · subst hn
        simp only [Int.add_zero]
        have hxlt : x < (k : Int) := by omega
        have hl1 : spiralIdx (x + 1, (k : Int)) < spiralIdx (x, (k : Int)) :=
          hidx_n (x + 1) x hx_le.1 (by omega) (by omega)
        have hl2 : ¬(spiralIdx (x + -1, (k : Int)) < spiralIdx (x, (k : Int))) := by
          by_cases hxw : x = -(k : Int)
          · exact hgt_sh _ _ (by unfold shell; omega)
          · exact Nat.not_lt_of_ge (Nat.le_of_lt (hidx_n x (x + -1) (by omega) (by omega) (by omega)))
        have hl3 : ¬(spiralIdx (x, (k : Int) + 1) < spiralIdx (x, (k : Int))) :=
          hgt_sh _ _ (by unfold shell; omega)
        by_cases hxw : x = -(k : Int)
        · subst hxw
          have hl4 : ¬(spiralIdx (-(k : Int), (k : Int) + -1) < spiralIdx (-(k : Int), (k : Int))) := by
            have := hidx_w (k : Int) ((k : Int) + -1) (by omega) (by omega) (by omega)
            omega
          simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [z2VazirTol2Pred_neg (by omega), decide_ite_zero_lt2]
          simp; omega
        · have hl4 : spiralIdx (x, (k : Int) + -1) < spiralIdx (x, (k : Int)) :=
            hlt_sh _ _ (by unfold shell; omega)
          simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [decide_ite2_lt2, z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega)]
          by_cases hp : (x + (k : Int)) % 2 = 0
          · have h1' : ((x + 1 + (k : Int)) % 2 == 0) = false := by simp; omega
            have h2' : ((x + ((k : Int) + -1)) % 2 == 0) = false := by simp; omega
            have h0' : ((x + (k : Int)) % 2 == 0) = true := by simp; omega
            rw [h1', h2', h0']; decide
          · have h1' : ((x + 1 + (k : Int)) % 2 == 0) = true := by simp; omega
            have h2' : ((x + ((k : Int) + -1)) % 2 == 0) = true := by simp; omega
            have h0' : ((x + (k : Int)) % 2 == 0) = false := by simp; omega
            rw [h1', h2', h0']; decide
      · by_cases hw : x = -(k : Int)
        · subst hw
          simp only [Int.add_zero]
          have hylt : y < (k : Int) := by omega
          have hl2 : ¬(spiralIdx (-(k : Int) + -1, y) < spiralIdx (-(k : Int), y)) :=
            hgt_sh _ _ (by unfold shell; omega)
          have hl3 : spiralIdx (-(k : Int), y + 1) < spiralIdx (-(k : Int), y) :=
            hidx_w (y + 1) y hy_le.1 (by omega) (by omega)
          have hl4 : ¬(spiralIdx (-(k : Int), y + -1) < spiralIdx (-(k : Int), y)) := by
            by_cases hys : y = -(k : Int)
            · exact hgt_sh _ _ (by unfold shell; omega)
            · exact Nat.not_lt_of_ge (Nat.le_of_lt (hidx_w y (y + -1) (by omega) (by omega) (by omega)))
          by_cases hys : y = -(k : Int)
          · subst hys
            have hl1 : ¬(spiralIdx (-(k : Int) + 1, -(k : Int)) < spiralIdx (-(k : Int), -(k : Int))) := by
              have := hidx_s (-(k : Int)) (-(k : Int) + 1) (by omega) (by omega) (by omega)
              omega
            simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            rw [z2VazirTol2Pred_neg (by omega), decide_ite_zero_lt2]
            simp; omega
          · have hl1 : spiralIdx (-(k : Int) + 1, y) < spiralIdx (-(k : Int), y) :=
              hlt_sh _ _ (by unfold shell; omega)
            simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            rw [decide_ite2_lt2, z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega)]
            by_cases hp : (-(k : Int) + y) % 2 = 0
            · have h1' : ((-(k : Int) + 1 + y) % 2 == 0) = false := by simp; omega
              have h2' : ((-(k : Int) + (y + 1)) % 2 == 0) = false := by simp; omega
              have h0' : ((-(k : Int) + y) % 2 == 0) = true := by simp; omega
              rw [h1', h2', h0']; decide
            · have h1' : ((-(k : Int) + 1 + y) % 2 == 0) = true := by simp; omega
              have h2' : ((-(k : Int) + (y + 1)) % 2 == 0) = true := by simp; omega
              have h0' : ((-(k : Int) + y) % 2 == 0) = false := by simp; omega
              rw [h1', h2', h0']; decide
        · have hs : y = -(k : Int) := by have : max x.natAbs y.natAbs = k := hkeq; omega
          subst hs
          simp only [Int.add_zero]
          have hxgt : x > -(k : Int) := by omega
          have hl2 : spiralIdx (x + -1, -(k : Int)) < spiralIdx (x, -(k : Int)) :=
            hidx_s (x + -1) x (by omega) (by omega) hx_le.2
          have hl4 : ¬(spiralIdx (x, -(k : Int) + -1) < spiralIdx (x, -(k : Int))) :=
            hgt_sh _ _ (by unfold shell; omega)
          have hl1 : ¬(spiralIdx (x + 1, -(k : Int)) < spiralIdx (x, -(k : Int))) := by
            by_cases hxe : x = (k : Int)
            · exact hgt_sh _ _ (by unfold shell; omega)
            · exact Nat.not_lt_of_ge (Nat.le_of_lt (hidx_s x (x + 1) (by omega) (by omega) (by omega)))
          have hl3 : spiralIdx (x, -(k : Int) + 1) < spiralIdx (x, -(k : Int)) := by
            by_cases hxe : x = (k : Int)
            · subst hxe
              have hs1 : shell ((k : Int), -(k : Int) + 1) = k := by unfold shell; omega
              have hs2 : shell ((k : Int), -(k : Int)) = k := by unfold shell; omega
              rw [spiralIdx_east hs1 (by omega) ⟨rfl, by omega⟩,
                  spiralIdx_south hs2 (by omega) (by omega) (by omega) (by omega)]
              omega
            · exact hlt_sh _ _ (by unfold shell; omega)
          simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [decide_ite2_lt2]
          by_cases hxe : x = (k : Int)
          · subst hxe
            rw [z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_pos (by omega)]
            have h1' : (((k : Int) + -1 + -(k : Int)) % 2 == 0) = false := by simp; omega
            have h2' : (((k : Int) + (-(k : Int) + 1)) % 2 == 1) = true := by simp; omega
            have h0' : (((k : Int) + -(k : Int)) % 2 == 0) = true := by simp; omega
            rw [h1', h2', h0']; decide
          · rw [z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega), z2VazirTol2Pred_neg (by omega)]
            by_cases hp : (x + -(k : Int)) % 2 = 0
            · have h1' : ((x + -1 + -(k : Int)) % 2 == 0) = false := by simp; omega
              have h2' : ((x + (-(k : Int) + 1)) % 2 == 0) = false := by simp; omega
              have h0' : ((x + -(k : Int)) % 2 == 0) = true := by simp; omega
              rw [h1', h2', h0']; decide
            · have h1' : ((x + -1 + -(k : Int)) % 2 == 0) = true := by simp; omega
              have h2' : ((x + (-(k : Int) + 1)) % 2 == 0) = true := by simp; omega
              have h0' : ((x + -(k : Int)) % 2 == 0) = false := by simp; omega
              rw [h1', h2', h0']; decide

-- ============================================================================
-- 4. Theorem 3: Exact r = 2 First-Quadrant Classifications (Vazir & Fers)
-- ============================================================================

def fqVazirTol2Pred (p : Nat × Nat) : Bool :=
  (p.2 == 0) || ((p.1 + p.2) % 2 == 0)

def fqFersTol2Pred (p : Nat × Nat) : Bool :=
  (p.2 % 2 == 0) || (p.1 == 0) || (p.1 == p.2)

/-- **Theorem 3A (First-Quadrant Vazir `(1, 0)` at `r = 2`):**
Identically `y == 0 || (x + y) % 2 == 0` on all of `ℕ²` (density `1/2`). -/
theorem fq_vazir_tol2_eq :
    ∀ p : Nat × Nat, fqTolLfmis tolVazirMoves 2 p = fqVazirTol2Pred p := by
  apply fqTolLfmis_unique tolVazirMoves 2 fqVazirTol2Pred
  intro ⟨x, y⟩
  unfold fqEarlierPredCount tolVazirMoves
  simp only [List.foldl_cons, List.foldl_nil]
  by_cases hsmall : fqShell (x, y) ≤ 2
  · have hx : x = 0 ∨ x = 1 ∨ x = 2 := by unfold fqShell at hsmall; omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by unfold fqShell at hsmall; omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  · generalize hkeq : fqShell (x, y) = k at hsmall
    have hk3 : k ≥ 3 := by omega
    have hx_le : x ≤ k := by have : max x y = k := hkeq; omega
    have hy_le : y ≤ k := by have : max x y = k := hkeq; omega
    have hlt_sh : ∀ a b : Nat × Nat, fqShell a < fqShell b → fqIdx a < fqIdx b := fqIdx_lt_of_shell_lt
    have hgt_sh : ∀ a b : Nat × Nat, fqShell b < fqShell a → ¬(fqIdx a < fqIdx b) :=
      fun a b h => Nat.not_lt_of_ge (Nat.le_of_lt (fqIdx_lt_of_shell_lt b a h))
    -- Note: if y = 0, then x = k ≥ 3, and (k, 0) has at most 1 earlier neighbor among {(k-1,0), (k,1)}!
    -- Actually (k-1, 0) is earlier, (k+1, 0) is later, (k, -1) is out-of-bounds, and (k, 1) is earlier iff k even!
    -- WAIT: when k is even, (k, 1) has parity k+1 (ODD!), so fqVazirTol2Pred (k, 1) = FALSE!
    -- So (k, 0) ALWAYS has AT MOST 1 earlier occupied neighbor -> ALWAYS TRUE!!
    by_cases hy0 : y = 0
    · subst hy0
      have hxk : x = k := by have : max x 0 = k := hkeq; omega
      subst x
      have hnn1 : (decide (((k : Int) + 1) < 0) || decide (((0 : Nat) : Int) + 0 < 0)) = false := by simp; omega
      have hnn2 : (decide (((k : Int) + -1) < 0) || decide (((0 : Nat) : Int) + 0 < 0)) = false := by simp; omega
      have hnn3 : (decide (((k : Int) + 0) < 0) || decide (((0 : Nat) : Int) + 1 < 0)) = false := by simp
      have hnn4 : (decide (((k : Int) + 0) < 0) || decide (((0 : Nat) : Int) + -1 < 0)) = true := by simp
      simp only [hnn1, hnn2, hnn3, hnn4, Bool.false_eq_true, ↓reduceIte]
      have hl1 : ¬(fqIdx (((k : Int) + 1).toNat, (((0 : Nat) : Int) + 0).toNat) < fqIdx (k, 0)) :=
        hgt_sh _ _ (by unfold fqShell; omega)
      have hl2 : fqIdx (((k : Int) + -1).toNat, (((0 : Nat) : Int) + 0).toNat) < fqIdx (k, 0) :=
        hlt_sh _ _ (by unfold fqShell; omega)
      simp only [hl1, hl2, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : k % 2 = 1
      · have hl3 : ¬(fqIdx (((k : Int) + 0).toNat, (((0 : Nat) : Int) + 1).toNat) < fqIdx (k, 0)) := by
          unfold fqIdx fqShell
          have hm1 : max ((k : Int) + 0).toNat (((0 : Nat) : Int) + 1).toNat = k := by omega
          have hm2 : max k 0 = k := by omega
          rw [hm1, hm2]; simp only [hodd, show ((k : Int) + 0).toNat = k by omega, ↓reduceIte]; omega
        simp only [hl3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [decide_ite_zero_lt2]; unfold fqVazirTol2Pred; simp
      · have hp3 : fqVazirTol2Pred (((k : Int) + 0).toNat, (((0 : Nat) : Int) + 1).toNat) = false := by
          unfold fqVazirTol2Pred; simp; omega
        simp only [hp3, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [decide_ite_zero_lt2]; unfold fqVazirTol2Pred; simp
    · -- y ≥ 1
      by_cases hx0 : x = 0
      · subst hx0
        have hyk : y = k := by have : max 0 y = k := hkeq; omega
        subst y
        have hnn1 : (decide (((0 : Nat) : Int) + 1 < 0) || decide (((k : Int) + 0) < 0)) = false := by simp
        have hnn2 : (decide (((0 : Nat) : Int) + -1 < 0) || decide (((k : Int) + 0) < 0)) = true := by simp
        have hnn3 : (decide (((0 : Nat) : Int) + 0 < 0) || decide (((k : Int) + 1) < 0)) = false := by simp; omega
        have hnn4 : (decide (((0 : Nat) : Int) + 0 < 0) || decide (((k : Int) + -1) < 0)) = false := by simp; omega
        simp only [hnn1, hnn2, hnn3, hnn4, Bool.false_eq_true, ↓reduceIte]
        have hl3 : ¬(fqIdx ((((0 : Nat) : Int) + 0).toNat, ((k : Int) + 1).toNat) < fqIdx (0, k)) :=
          hgt_sh _ _ (by unfold fqShell; omega)
        have hl4 : fqIdx ((((0 : Nat) : Int) + 0).toNat, ((k : Int) + -1).toNat) < fqIdx (0, k) :=
          hlt_sh _ _ (by unfold fqShell; omega)
        by_cases hodd : k % 2 = 1
        · have hl1 : fqIdx ((((0 : Nat) : Int) + 1).toNat, ((k : Int) + 0).toNat) < fqIdx (0, k) := by
            unfold fqIdx fqShell
            have hm1 : max (((0 : Nat) : Int) + 1).toNat ((k : Int) + 0).toNat = k := by omega
            have hm2 : max 0 k = k := by omega
            simp only [hm1, hm2, hodd, show (((0 : Nat) : Int) + 1).toNat ≠ k by omega,
                       show (0 : Nat) ≠ k by omega, ↓reduceIte]; omega
          have hp1 : fqVazirTol2Pred ((((0 : Nat) : Int) + 1).toNat, ((k : Int) + 0).toNat) = true := by
            unfold fqVazirTol2Pred; simp; omega
          have hp4 : fqVazirTol2Pred ((((0 : Nat) : Int) + 0).toNat, ((k : Int) + -1).toNat) = true := by
            unfold fqVazirTol2Pred; simp; omega
          have hp0 : fqVazirTol2Pred (0, k) = false := by unfold fqVazirTol2Pred; simp; omega
          simp only [hl1, hl3, hl4, hp1, hp4, hp0, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          decide
        · have hl1 : ¬(fqIdx ((((0 : Nat) : Int) + 1).toNat, ((k : Int) + 0).toNat) < fqIdx (0, k)) := by
            unfold fqIdx fqShell
            have hm1 : max (((0 : Nat) : Int) + 1).toNat ((k : Int) + 0).toNat = k := by omega
            have hm2 : max 0 k = k := by omega
            rw [hm1, hm2]; simp only [hodd, show ((k : Int) + 0).toNat = k by omega, ↓reduceIte]; omega
          have hp0 : fqVazirTol2Pred (0, k) = true := by unfold fqVazirTol2Pred; simp; omega
          simp only [hl1, hl3, hl4, hp0, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [decide_ite_zero_lt2]
      · -- Interior x ≥ 1, y ≥ 1! All 4 neighbors are in ℕ²!
        have hnn1 : (decide ((x : Int) + 1 < 0) || decide ((y : Int) + 0 < 0)) = false := by simp; omega
        have hnn2 : (decide ((x : Int) + -1 < 0) || decide ((y : Int) + 0 < 0)) = false := by simp; omega
        have hnn3 : (decide ((x : Int) + 0 < 0) || decide ((y : Int) + 1 < 0)) = false := by simp; omega
        have hnn4 : (decide ((x : Int) + 0 < 0) || decide ((y : Int) + -1 < 0)) = false := by simp; omega
        simp only [hnn1, hnn2, hnn3, hnn4, Bool.false_eq_true, ↓reduceIte]
        have hp_eq : ∀ (a b : Nat), b ≥ 1 → fqVazirTol2Pred (a, b) = ((a + b) % 2 == 0) := by
          intro a b hb; unfold fqVazirTol2Pred; simp [show b ≠ 0 by omega]
        by_cases hodd : k % 2 = 1
        · by_cases hxk : x = k
          · subst x
            by_cases hyk : y = k
            · subst y
              have hl1 : ¬(fqIdx (((k : Int) + 1).toNat, ((k : Int) + 0).toNat) < fqIdx (k, k)) :=
                hgt_sh _ _ (by unfold fqShell; omega)
              have hl2 : ¬(fqIdx (((k : Int) + -1).toNat, ((k : Int) + 0).toNat) < fqIdx (k, k)) := by
                unfold fqIdx fqShell
                have hm1 : max ((k : Int) + -1).toNat ((k : Int) + 0).toNat = k := by omega
                have hm2 : max k k = k := by omega
                simp only [hm1, hm2, hodd, show ((k : Int) + -1).toNat ≠ k by omega, ↓reduceIte]; omega
              have hl3 : ¬(fqIdx (((k : Int) + 0).toNat, ((k : Int) + 1).toNat) < fqIdx (k, k)) :=
                hgt_sh _ _ (by unfold fqShell; omega)
              simp only [hl1, hl2, hl3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hp0 : fqVazirTol2Pred (k, k) = true := by unfold fqVazirTol2Pred; simp; omega
              rw [hp0, decide_ite_zero_lt2]
            · have hl1 : ¬(fqIdx (((k : Int) + 1).toNat, ((y : Int) + 0).toNat) < fqIdx (k, y)) :=
                hgt_sh _ _ (by unfold fqShell; omega)
              have hl2 : fqIdx (((k : Int) + -1).toNat, ((y : Int) + 0).toNat) < fqIdx (k, y) :=
                hlt_sh _ _ (by unfold fqShell; omega)
              have hl3 : ¬(fqIdx (((k : Int) + 0).toNat, ((y : Int) + 1).toNat) < fqIdx (k, y)) := by
                unfold fqIdx fqShell
                have hm1 : max ((k : Int) + 0).toNat ((y : Int) + 1).toNat = k := by omega
                have hm2 : max k y = k := by omega
                rw [hm1, hm2]; simp only [hodd, show ((k : Int) + 0).toNat = k by omega, ↓reduceIte]; omega
              have hl4 : fqIdx (((k : Int) + 0).toNat, ((y : Int) + -1).toNat) < fqIdx (k, y) := by
                unfold fqIdx fqShell
                have hm1 : max ((k : Int) + 0).toNat ((y : Int) + -1).toNat = k := by omega
                have hm2 : max k y = k := by omega
                rw [hm1, hm2]; simp only [hodd, show ((k : Int) + 0).toNat = k by omega, ↓reduceIte]; omega
              simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              rw [decide_ite2_lt2]
              by_cases hy1 : y = 1
              · subst hy1
                have hp2 : fqVazirTol2Pred (((k : Int) + -1).toNat, (((1 : Nat) : Int) + 0).toNat) = false := by
                  unfold fqVazirTol2Pred; simp; omega
                have hp4 : fqVazirTol2Pred (((k : Int) + 0).toNat, (((1 : Nat) : Int) + -1).toNat) = true := by
                  unfold fqVazirTol2Pred; simp
                have hp0 : fqVazirTol2Pred (k, 1) = true := by unfold fqVazirTol2Pred; simp; omega
                rw [hp2, hp4, hp0]; decide
              · rw [hp_eq _ _ (by omega), hp_eq _ _ (by omega), hp_eq _ _ (by omega)]
                by_cases hpar : (k + y) % 2 = 0
                · have h2' : ((((k : Int) + -1).toNat + ((y : Int) + 0).toNat) % 2 == 0) = false := by simp; omega
                  have h4' : ((((k : Int) + 0).toNat + ((y : Int) + -1).toNat) % 2 == 0) = false := by simp; omega
                  have h0' : ((k + y) % 2 == 0) = true := by simp; omega
                  rw [h2', h4', h0']; decide
                · have h2' : ((((k : Int) + -1).toNat + ((y : Int) + 0).toNat) % 2 == 0) = true := by simp; omega
                  have h4' : ((((k : Int) + 0).toNat + ((y : Int) + -1).toNat) % 2 == 0) = true := by simp; omega
                  have h0' : ((k + y) % 2 == 0) = false := by simp; omega
                  rw [h2', h4', h0']; decide
          · have hyk : y = k := by have : max x y = k := hkeq; omega
            subst y
            have hl1 : fqIdx (((x : Int) + 1).toNat, ((k : Int) + 0).toNat) < fqIdx (x, k) := by
              unfold fqIdx fqShell
              have hm1 : max ((x : Int) + 1).toNat ((k : Int) + 0).toNat = k := by omega
              have hm2 : max x k = k := by omega
              simp only [hm1, hm2, hodd, hxk, ↓reduceIte]
              by_cases hx1 : ((x : Int) + 1).toNat = k
              · simp only [hx1, ↓reduceIte]; omega
              · simp only [hx1, ↓reduceIte]; omega
            have hl2 : ¬(fqIdx (((x : Int) + -1).toNat, ((k : Int) + 0).toNat) < fqIdx (x, k)) := by
              unfold fqIdx fqShell
              have hm1 : max ((x : Int) + -1).toNat ((k : Int) + 0).toNat = k := by omega
              have hm2 : max x k = k := by omega
              simp only [hm1, hm2, hodd, hxk, show ((x : Int) + -1).toNat ≠ k by omega, ↓reduceIte]; omega
            have hl3 : ¬(fqIdx (((x : Int) + 0).toNat, ((k : Int) + 1).toNat) < fqIdx (x, k)) :=
              hgt_sh _ _ (by unfold fqShell; omega)
            have hl4 : fqIdx (((x : Int) + 0).toNat, ((k : Int) + -1).toNat) < fqIdx (x, k) :=
              hlt_sh _ _ (by unfold fqShell; omega)
            simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            rw [decide_ite2_lt2, hp_eq _ _ (by omega), hp_eq _ _ (by omega), hp_eq _ _ (by omega)]
            by_cases hpar : (x + k) % 2 = 0
            · have h1' : ((((x : Int) + 1).toNat + ((k : Int) + 0).toNat) % 2 == 0) = false := by simp; omega
              have h4' : ((((x : Int) + 0).toNat + ((k : Int) + -1).toNat) % 2 == 0) = false := by simp; omega
              have h0' : ((x + k) % 2 == 0) = true := by simp; omega
              rw [h1', h4', h0']; decide
            · have h1' : ((((x : Int) + 1).toNat + ((k : Int) + 0).toNat) % 2 == 0) = true := by simp; omega
              have h4' : ((((x : Int) + 0).toNat + ((k : Int) + -1).toNat) % 2 == 0) = true := by simp; omega
              have h0' : ((x + k) % 2 == 0) = false := by simp; omega
              rw [h1', h4', h0']; decide
        · -- Even shell k (k ≥ 4)
          by_cases hyk : y = k
          · subst y
            by_cases hxk : x = k
            · subst x
              have hl1 : ¬(fqIdx (((k : Int) + 1).toNat, ((k : Int) + 0).toNat) < fqIdx (k, k)) :=
                hgt_sh _ _ (by unfold fqShell; omega)
              have hl3 : ¬(fqIdx (((k : Int) + 0).toNat, ((k : Int) + 1).toNat) < fqIdx (k, k)) :=
                hgt_sh _ _ (by unfold fqShell; omega)
              have hl4 : ¬(fqIdx (((k : Int) + 0).toNat, ((k : Int) + -1).toNat) < fqIdx (k, k)) := by
                unfold fqIdx fqShell
                have hm1 : max ((k : Int) + 0).toNat ((k : Int) + -1).toNat = k := by omega
                have hm2 : max k k = k := by omega
                simp only [hm1, hm2, hodd, show ((k : Int) + -1).toNat ≠ k by omega, ↓reduceIte]; omega
              simp only [hl1, hl3, hl4, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hp0 : fqVazirTol2Pred (k, k) = true := by unfold fqVazirTol2Pred; simp; omega
              rw [hp0, decide_ite_zero_lt2]
            · have hl1 : ¬(fqIdx (((x : Int) + 1).toNat, ((k : Int) + 0).toNat) < fqIdx (x, k)) := by
                unfold fqIdx fqShell
                have hm1 : max ((x : Int) + 1).toNat ((k : Int) + 0).toNat = k := by omega
                have hm2 : max x k = k := by omega
                rw [hm1, hm2]; simp only [hodd, show ((k : Int) + 0).toNat = k by omega, ↓reduceIte]; omega
              have hl2 : fqIdx (((x : Int) + -1).toNat, ((k : Int) + 0).toNat) < fqIdx (x, k) := by
                unfold fqIdx fqShell
                have hm1 : max ((x : Int) + -1).toNat ((k : Int) + 0).toNat = k := by omega
                have hm2 : max x k = k := by omega
                rw [hm1, hm2]; simp only [hodd, show ((k : Int) + 0).toNat = k by omega, ↓reduceIte]; omega
              have hl3 : ¬(fqIdx (((x : Int) + 0).toNat, ((k : Int) + 1).toNat) < fqIdx (x, k)) :=
                hgt_sh _ _ (by unfold fqShell; omega)
              have hl4 : fqIdx (((x : Int) + 0).toNat, ((k : Int) + -1).toNat) < fqIdx (x, k) :=
                hlt_sh _ _ (by unfold fqShell; omega)
              simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              rw [decide_ite2_lt2, hp_eq _ _ (by omega), hp_eq _ _ (by omega), hp_eq _ _ (by omega)]
              by_cases hpar : (x + k) % 2 = 0
              · have h2' : ((((x : Int) + -1).toNat + ((k : Int) + 0).toNat) % 2 == 0) = false := by simp; omega
                have h4' : ((((x : Int) + 0).toNat + ((k : Int) + -1).toNat) % 2 == 0) = false := by simp; omega
                have h0' : ((x + k) % 2 == 0) = true := by simp; omega
                rw [h2', h4', h0']; decide
              · have h2' : ((((x : Int) + -1).toNat + ((k : Int) + 0).toNat) % 2 == 0) = true := by simp; omega
                have h4' : ((((x : Int) + 0).toNat + ((k : Int) + -1).toNat) % 2 == 0) = true := by simp; omega
                have h0' : ((x + k) % 2 == 0) = false := by simp; omega
                rw [h2', h4', h0']; decide
          · have hxk : x = k := by have : max x y = k := hkeq; omega
            subst x
            have hl1 : ¬(fqIdx (((k : Int) + 1).toNat, ((y : Int) + 0).toNat) < fqIdx (k, y)) :=
              hgt_sh _ _ (by unfold fqShell; omega)
            have hl2 : fqIdx (((k : Int) + -1).toNat, ((y : Int) + 0).toNat) < fqIdx (k, y) :=
              hlt_sh _ _ (by unfold fqShell; omega)
            have hl3 : fqIdx (((k : Int) + 0).toNat, ((y : Int) + 1).toNat) < fqIdx (k, y) := by
              unfold fqIdx fqShell
              have hm1 : max ((k : Int) + 0).toNat ((y : Int) + 1).toNat = k := by omega
              have hm2 : max k y = k := by omega
              simp only [hm1, hm2, hodd, hyk, ↓reduceIte]
              by_cases hy1 : ((y : Int) + 1).toNat = k
              · simp only [hy1, ↓reduceIte]; omega
              · simp only [hy1, ↓reduceIte]; omega
            have hl4 : ¬(fqIdx (((k : Int) + 0).toNat, ((y : Int) + -1).toNat) < fqIdx (k, y)) := by
              unfold fqIdx fqShell
              have hm1 : max ((k : Int) + 0).toNat ((y : Int) + -1).toNat = k := by omega
              have hm2 : max k y = k := by omega
              simp only [hm1, hm2, hodd, hyk, show ((y : Int) + -1).toNat ≠ k by omega, ↓reduceIte]; omega
            simp only [hl1, hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            rw [decide_ite2_lt2, hp_eq _ _ (by omega), hp_eq _ _ (by omega), hp_eq _ _ (by omega)]
            by_cases hpar : (k + y) % 2 = 0
            · have h2' : ((((k : Int) + -1).toNat + ((y : Int) + 0).toNat) % 2 == 0) = false := by simp; omega
              have h3' : ((((k : Int) + 0).toNat + ((y : Int) + 1).toNat) % 2 == 0) = false := by simp; omega
              have h0' : ((k + y) % 2 == 0) = true := by simp; omega
              rw [h2', h3', h0']; decide
            · have h2' : ((((k : Int) + -1).toNat + ((y : Int) + 0).toNat) % 2 == 0) = true := by simp; omega
              have h3' : ((((k : Int) + 0).toNat + ((y : Int) + 1).toNat) % 2 == 0) = true := by simp; omega
              have h0' : ((k + y) % 2 == 0) = false := by simp; omega
              rw [h2', h3', h0']; decide

/-- **Theorem 3B (First-Quadrant Fers `(1, 1)` at `r = 2`):**
Identically `y % 2 == 0 || x == 0 || x == y` on all of `ℕ²` (density `1/2`). -/
theorem fq_fers_tol2_eq :
    ∀ p : Nat × Nat, fqTolLfmis tolFersMoves 2 p = fqFersTol2Pred p := by
  apply fqTolLfmis_unique tolFersMoves 2 fqFersTol2Pred
  intro ⟨x, y⟩
  unfold fqEarlierPredCount tolFersMoves
  simp only [List.foldl_cons, List.foldl_nil]
  by_cases hsmall : fqShell (x, y) ≤ 2
  · have hx : x = 0 ∨ x = 1 ∨ x = 2 := by unfold fqShell at hsmall; omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by unfold fqShell at hsmall; omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  · generalize hkeq : fqShell (x, y) = k at hsmall
    have hk3 : k ≥ 3 := by omega
    have hx_le : x ≤ k := by have : max x y = k := hkeq; omega
    have hy_le : y ≤ k := by have : max x y = k := hkeq; omega
    have hlt_sh : ∀ a b : Nat × Nat, fqShell a < fqShell b → fqIdx a < fqIdx b := fqIdx_lt_of_shell_lt
    have hgt_sh : ∀ a b : Nat × Nat, fqShell b < fqShell a → ¬(fqIdx a < fqIdx b) :=
      fun a b h => Nat.not_lt_of_ge (Nat.le_of_lt (fqIdx_lt_of_shell_lt b a h))
    -- Note: (x+1, y+1) ALWAYS has shell k+1 > k -> LATER!
    have hnn1 : (decide ((x : Int) + 1 < 0) || decide ((y : Int) + 1 < 0)) = false := by simp; omega
    have hl1 : ¬(fqIdx (((x : Int) + 1).toNat, ((y : Int) + 1).toNat) < fqIdx (x, y)) :=
      hgt_sh _ _ (by unfold fqShell; omega)
    simp only [hnn1, hl1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    -- Case 1: x = 0 -> (-1, y-1) & (-1, y+1) OOB! At most 1 earlier neighbor -> ALWAYS TRUE!
    by_cases hx0 : x = 0
    · subst hx0
      have hnn2 : (decide (((0 : Nat) : Int) + -1 < 0) || decide ((y : Int) + -1 < 0)) = true := by simp
      have hnn4 : (decide (((0 : Nat) : Int) + -1 < 0) || decide ((y : Int) + 1 < 0)) = true := by simp
      simp only [hnn2, hnn4, ↓reduceIte]
      have hp0 : fqFersTol2Pred (0, y) = true := by unfold fqFersTol2Pred; simp
      rw [hp0]
      by_cases hnn3 : (decide (((0 : Nat) : Int) + 1 < 0) || decide ((y : Int) + -1 < 0)) = true
      · rw [if_pos hnn3]; decide
      · rw [if_neg hnn3]; rw [decide_ite_zero_lt2]
    · -- Case 2: y = 0 -> (x-1, -1) & (x+1, -1) OOB! At most 1 earlier neighbor -> ALWAYS TRUE!
      by_cases hy0 : y = 0
      · subst hy0
        have hnn2 : (decide ((x : Int) + -1 < 0) || decide (((0 : Nat) : Int) + -1 < 0)) = true := by simp
        have hnn3 : (decide ((x : Int) + 1 < 0) || decide (((0 : Nat) : Int) + -1 < 0)) = true := by simp
        simp only [hnn2, hnn3, ↓reduceIte]
        have hp0 : fqFersTol2Pred (x, 0) = true := by unfold fqFersTol2Pred; simp
        rw [hp0]
        by_cases hnn4 : (decide ((x : Int) + -1 < 0) || decide (((0 : Nat) : Int) + 1 < 0)) = true
        · rw [if_pos hnn4]; decide
        · rw [if_neg hnn4]; rw [decide_ite_zero_lt2]
      · -- Interior x ≥ 1, y ≥ 1! All 3 remaining neighbors are in ℕ²!
        have hnn2 : (decide ((x : Int) + -1 < 0) || decide ((y : Int) + -1 < 0)) = false := by simp; omega
        have hnn3 : (decide ((x : Int) + 1 < 0) || decide ((y : Int) + -1 < 0)) = false := by simp; omega
        have hnn4 : (decide ((x : Int) + -1 < 0) || decide ((y : Int) + 1 < 0)) = false := by simp; omega
        simp only [hnn2, hnn3, hnn4, Bool.false_eq_true, ↓reduceIte]
        have hl2 : fqIdx (((x : Int) + -1).toNat, ((y : Int) + -1).toNat) < fqIdx (x, y) :=
          hlt_sh _ _ (by unfold fqShell; omega)
        -- Case 3: x = y = k -> (k+1, k-1) and (k-1, k+1) BOTH have shell k+1 > k -> LATER!
        -- So ONLY (k-1, k-1) is earlier -> count ≤ 1 < 2 -> ALWAYS TRUE!
        by_cases hdiag : x = y
        · subst hdiag
          have hl3 : ¬(fqIdx (((x : Int) + 1).toNat, ((x : Int) + -1).toNat) < fqIdx (x, x)) :=
            hgt_sh _ _ (by unfold fqShell; omega)
          have hl4 : ¬(fqIdx (((x : Int) + -1).toNat, ((x : Int) + 1).toNat) < fqIdx (x, x)) :=
            hgt_sh _ _ (by unfold fqShell; omega)
          simp only [hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hp0 : fqFersTol2Pred (x, x) = true := by unfold fqFersTol2Pred; simp
          rw [hp0, decide_ite_zero_lt2]
        · -- Off-diagonal interior: either x = k > y ≥ 1 or y = k > x ≥ 1!
          by_cases hxk : x = k
          · subst x
            have hl3 : ¬(fqIdx (((k : Int) + 1).toNat, ((y : Int) + -1).toNat) < fqIdx (k, y)) :=
              hgt_sh _ _ (by unfold fqShell; omega)
            by_cases hy_sub : y = k - 1
            · by_cases hodd : k % 2 = 1
              · have hl4 : ¬(fqIdx (((k : Int) + -1).toNat, ((y : Int) + 1).toNat) < fqIdx (k, y)) := by
                  unfold fqIdx fqShell
                  have hm1 : max ((k : Int) + -1).toNat ((y : Int) + 1).toNat = k := by omega
                  have hm2 : max k y = k := by omega
                  simp only [hm1, hm2, hodd, show ((k : Int) + -1).toNat ≠ k by omega, ↓reduceIte]; omega
                simp only [hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                have hp0 : fqFersTol2Pred (k, y) = true := by unfold fqFersTol2Pred; simp; omega
                rw [hp0, decide_ite_zero_lt2]
              · have hl4 : fqIdx (((k : Int) + -1).toNat, ((y : Int) + 1).toNat) < fqIdx (k, y) := by
                  unfold fqIdx fqShell
                  have hm1 : max ((k : Int) + -1).toNat ((y : Int) + 1).toNat = k := by omega
                  have hm2 : max k y = k := by omega
                  rw [hm1, hm2]; simp only [hodd, show ((y : Int) + 1).toNat = k by omega,
                             show y ≠ k by omega, ↓reduceIte]; omega
                have hp2 : fqFersTol2Pred (((k : Int) + -1).toNat, ((y : Int) + -1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp4 : fqFersTol2Pred (((k : Int) + -1).toNat, ((y : Int) + 1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp0 : fqFersTol2Pred (k, y) = false := by unfold fqFersTol2Pred; simp; omega
                simp only [hl2, hl3, hl4, hp2, hp4, hp0, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                decide
            · have hl4 : fqIdx (((k : Int) + -1).toNat, ((y : Int) + 1).toNat) < fqIdx (k, y) :=
                hlt_sh _ _ (by unfold fqShell; omega)
              simp only [hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              by_cases hy_even : y % 2 = 0
              · have hp2 : fqFersTol2Pred (((k : Int) + -1).toNat, ((y : Int) + -1).toNat) = false := by
                  unfold fqFersTol2Pred; simp; omega
                have hp0 : fqFersTol2Pred (k, y) = true := by unfold fqFersTol2Pred; simp; omega
                simp only [hp2, hp0, Bool.false_eq_true, ↓reduceIte]; rw [decide_ite_zero_lt2]
              · have hp2 : fqFersTol2Pred (((k : Int) + -1).toNat, ((y : Int) + -1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp4 : fqFersTol2Pred (((k : Int) + -1).toNat, ((y : Int) + 1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp0 : fqFersTol2Pred (k, y) = false := by unfold fqFersTol2Pred; simp; omega
                simp only [hp2, hp4, hp0, ↓reduceIte]; decide
          · have hyk : y = k := by have : max x y = k := hkeq; omega
            subst y
            have hl4 : ¬(fqIdx (((x : Int) + -1).toNat, ((k : Int) + 1).toNat) < fqIdx (x, k)) :=
              hgt_sh _ _ (by unfold fqShell; omega)
            by_cases hx_sub : x = k - 1
            · by_cases hodd : k % 2 = 1
              · have hl3 : fqIdx (((x : Int) + 1).toNat, ((k : Int) + -1).toNat) < fqIdx (x, k) := by
                  unfold fqIdx fqShell
                  have hm1 : max ((x : Int) + 1).toNat ((k : Int) + -1).toNat = k := by omega
                  have hm2 : max x k = k := by omega
                  rw [hm1, hm2]; simp only [hodd, show ((x : Int) + 1).toNat = k by omega,
                             hxk, ↓reduceIte]; omega
                have hp2 : fqFersTol2Pred (((x : Int) + -1).toNat, ((k : Int) + -1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp3 : fqFersTol2Pred (((x : Int) + 1).toNat, ((k : Int) + -1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp0 : fqFersTol2Pred (x, k) = false := by unfold fqFersTol2Pred; simp; omega
                simp only [hl2, hl3, hl4, hp2, hp3, hp0, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                decide
              · have hl3 : ¬(fqIdx (((x : Int) + 1).toNat, ((k : Int) + -1).toNat) < fqIdx (x, k)) := by
                  unfold fqIdx fqShell
                  have hm1 : max ((x : Int) + 1).toNat ((k : Int) + -1).toNat = k := by omega
                  have hm2 : max x k = k := by omega
                  simp only [hm1, hm2, hodd, show ((k : Int) + -1).toNat ≠ k by omega, ↓reduceIte]; omega
                simp only [hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                have hp0 : fqFersTol2Pred (x, k) = true := by unfold fqFersTol2Pred; simp; omega
                rw [hp0, decide_ite_zero_lt2]
            · have hl3 : fqIdx (((x : Int) + 1).toNat, ((k : Int) + -1).toNat) < fqIdx (x, k) :=
                hlt_sh _ _ (by unfold fqShell; omega)
              simp only [hl2, hl3, hl4, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              by_cases hk_even : k % 2 = 0
              · by_cases hx1 : x = 1
                · have hp3 : fqFersTol2Pred (((x : Int) + 1).toNat, ((k : Int) + -1).toNat) = false := by
                    unfold fqFersTol2Pred; simp; omega
                  have hp0 : fqFersTol2Pred (x, k) = true := by unfold fqFersTol2Pred; simp; omega
                  simp only [hp3, hp0, Bool.false_eq_true, ↓reduceIte]; rw [decide_ite_zero_lt2]
                · have hp2 : fqFersTol2Pred (((x : Int) + -1).toNat, ((k : Int) + -1).toNat) = false := by
                    unfold fqFersTol2Pred; simp; omega
                  have hp0 : fqFersTol2Pred (x, k) = true := by unfold fqFersTol2Pred; simp; omega
                  simp only [hp2, hp0, Bool.false_eq_true, ↓reduceIte]; rw [decide_ite_zero_lt2]
              · have hp2 : fqFersTol2Pred (((x : Int) + -1).toNat, ((k : Int) + -1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp3 : fqFersTol2Pred (((x : Int) + 1).toNat, ((k : Int) + -1).toNat) = true := by
                  unfold fqFersTol2Pred; simp; omega
                have hp0 : fqFersTol2Pred (x, k) = false := by unfold fqFersTol2Pred; simp; omega
                simp only [hp2, hp3, hp0, ↓reduceIte]; decide

-- ============================================================================
-- 5. Theorem 4: Parity-Inverted Self-Healing of FQ Knights at r = 2 on ℕ²
-- ============================================================================

/-- The exact 14 defect coordinates where `r = 2` First-Quadrant Knights differ from the
ODD checkerboard `(x + y) % 2 == 1`. All 14 lie inside `[0, 6] × [0, 6]`
(9 extra knights on even squares, 5 missing knights on odd squares; net balance `+4`). -/
def fqKnightTol2Defects : List (Nat × Nat) :=
  [(0, 0), (0, 2), (0, 4), (0, 6), (1, 1), (1, 4), (2, 1),
   (2, 3), (2, 5), (3, 3), (4, 0), (4, 4), (5, 2), (6, 0)]

def fqKnightTol2Pred (p : Nat × Nat) : Bool :=
  let oddCb := (p.1 + p.2) % 2 == 1
  if p ∈ fqKnightTol2Defects then !oddCb else oddCb

theorem fqKnightTol2Pred_eq_odd_cb (p : Nat × Nat) (h : fqShell p ≥ 7) :
    fqKnightTol2Pred p = ((p.1 + p.2) % 2 == 1) := by
  have hnot : p ∉ fqKnightTol2Defects := by
    intro hm
    simp only [fqKnightTol2Defects, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [fqShell] at h; omega)
  unfold fqKnightTol2Pred; dsimp only; rw [if_neg hnot]

private def fqKnightTol2CheckBox (r : Nat) : Bool :=
  (List.range (r + 1)).all fun x =>
    (List.range (r + 1)).all fun y =>
      fqKnightTol2Pred (x, y) == decide (fqEarlierPredCount tolKnightMoves fqKnightTol2Pred (x, y) < 2)

private theorem fqKnightTol2CheckBox_8 : fqKnightTol2CheckBox 8 = true := by decide

/-- Helper: counting over a list where 2 distinct elements contribute 1 gives `≥ 2`. -/
private theorem fqEarlierPredCount_ge_two_of_two (P : Nat × Nat → Bool) (u : Nat × Nat)
    (d1 d2 : Int × Int) (h1 : d1 ∈ tolKnightMoves) (h2 : d2 ∈ tolKnightMoves) (hne : d1 ≠ d2)
    (hg1 : 0 ≤ (u.1 : Int) + d1.1 ∧ 0 ≤ (u.2 : Int) + d1.2 ∧
           fqIdx (((u.1 : Int) + d1.1).toNat, ((u.2 : Int) + d1.2).toNat) < fqIdx u ∧
           P (((u.1 : Int) + d1.1).toNat, ((u.2 : Int) + d1.2).toNat) = true)
    (hg2 : 0 ≤ (u.1 : Int) + d2.1 ∧ 0 ≤ (u.2 : Int) + d2.2 ∧
           fqIdx (((u.1 : Int) + d2.1).toNat, ((u.2 : Int) + d2.2).toNat) < fqIdx u ∧
           P (((u.1 : Int) + d2.1).toNat, ((u.2 : Int) + d2.2).toNat) = true) :
    fqEarlierPredCount tolKnightMoves P u ≥ 2 := by
  -- Generic list foldl helper: if M has no duplicates and 2 distinct elements satisfy `cond`, count ≥ 2!
  have hgen : ∀ (M : List (Int × Int)) (cond : Int × Int → Bool) (acc : Nat),
      M.Nodup →
      (∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ cond a = true ∧ cond b = true) →
      M.foldl (fun s d => if cond d then s + 1 else s) acc ≥ acc + 2 := by
    intro M cond
    induction M with
    | nil => intro acc _ ⟨a, ha, _⟩; simp at ha
    | cons x xs ih =>
      intro acc hnd ⟨a, ha, b, hb, hab, hca, hcb⟩
      have hnd' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
      have hge1 : ∀ (L : List (Int × Int)) (s : Nat),
          (∃ z ∈ L, cond z = true) → L.foldl (fun s d => if cond d then s + 1 else s) s ≥ s + 1 := by
        intro L
        induction L with
        | nil => intro s ⟨z, hz, _⟩; simp at hz
        | cons y ys ihy =>
          intro s ⟨z, hz, hcz⟩
          simp only [List.foldl_cons]
          have hmono : ∀ (K : List (Int × Int)) (t : Nat),
              K.foldl (fun s d => if cond d then s + 1 else s) t ≥ t := by
            intro K; induction K with
            | nil => intro t; exact Nat.le_refl t
            | cons w ws ihw =>
              intro t; simp only [List.foldl_cons]
              by_cases hw : cond w = true
              · rw [if_pos hw]; have := ihw (t + 1); omega
              · rw [if_neg hw]; exact ihw t
          by_cases hzy : z = y
          · subst hzy; rw [if_pos hcz]; exact hmono ys (s + 1)
          · have hzin : z ∈ ys := by simp only [List.mem_cons] at hz; rcases hz with rfl | h; exact absurd rfl hzy; exact h
            by_cases hcy : cond y = true
            · rw [if_pos hcy]; have := ihy (s + 1) ⟨z, hzin, hcz⟩; omega
            · rw [if_neg hcy]; exact ihy s ⟨z, hzin, hcz⟩
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | hax <;> rcases hb with rfl | hbx
      · exact absurd rfl hab
      · rw [if_pos hca]; have := hge1 xs (acc + 1) ⟨b, hbx, hcb⟩; omega
      · rw [if_pos hcb]; have := hge1 xs (acc + 1) ⟨a, hax, hca⟩; omega
      · by_cases hcx : cond x = true
        · rw [if_pos hcx]; have := ih (acc + 1) hnd'.2 ⟨a, hax, b, hbx, hab, hca, hcb⟩; omega
        · rw [if_neg hcx]; exact ih acc hnd'.2 ⟨a, hax, b, hbx, hab, hca, hcb⟩
  have hnd : tolKnightMoves.Nodup := by decide
  let cond : Int × Int → Bool := fun d =>
    let nx : Int := (u.1 : Int) + d.1
    let ny : Int := (u.2 : Int) + d.2
    if nx < 0 || ny < 0 then false
    else decide (fqIdx (nx.toNat, ny.toNat) < fqIdx u) && P (nx.toNat, ny.toNat)
  have hfold_eq : fqEarlierPredCount tolKnightMoves P u =
      tolKnightMoves.foldl (fun s d => if cond d then s + 1 else s) 0 := by
    unfold fqEarlierPredCount
    have haux : ∀ (M : List (Int × Int)) (acc : Nat),
        M.foldl (fun a d =>
          let nx : Int := (u.1 : Int) + d.1
          let ny : Int := (u.2 : Int) + d.2
          if nx < 0 || ny < 0 then a
          else if fqIdx (nx.toNat, ny.toNat) < fqIdx u && P (nx.toNat, ny.toNat) then a + 1 else a) acc =
        M.foldl (fun s d => if cond d then s + 1 else s) acc := by
      intro M; induction M with
      | nil => intro acc; rfl
      | cons d ds ih =>
        intro acc; simp only [List.foldl_cons, cond]
        by_cases hneg : (decide ((u.1 : Int) + d.1 < 0) || decide ((u.2 : Int) + d.2 < 0)) = true
        · simp only [hneg, ite_true]; exact ih acc
        · simp only [hneg]; exact ih _
    exact haux tolKnightMoves 0
  rw [hfold_eq]
  have hc1 : cond d1 = true := by
    simp only [cond]
    have hnn : (decide ((u.1 : Int) + d1.1 < 0) || decide ((u.2 : Int) + d1.2 < 0)) = false := by
      simp [show ¬((u.1 : Int) + d1.1 < 0) by omega, show ¬((u.2 : Int) + d1.2 < 0) by omega]
    rw [if_neg (by rw [hnn]; decide)]
    simp [hg1.2.2.1, hg1.2.2.2]
  have hc2 : cond d2 = true := by
    simp only [cond]
    have hnn : (decide ((u.1 : Int) + d2.1 < 0) || decide ((u.2 : Int) + d2.2 < 0)) = false := by
      simp [show ¬((u.1 : Int) + d2.1 < 0) by omega, show ¬((u.2 : Int) + d2.2 < 0) by omega]
    rw [if_neg (by rw [hnn]; decide)]
    simp [hg2.2.2.1, hg2.2.2.2]
  have := hgen tolKnightMoves cond 0 hnd ⟨d1, h1, d2, h2, hne, hc1, hc2⟩
  omega

/-- **Theorem 4A (Global Formula for `r = 2` First-Quadrant Knights on `ℕ²`):** -/
theorem fq_knight_tol2_eq :
    ∀ p : Nat × Nat, fqTolLfmis tolKnightMoves 2 p = fqKnightTol2Pred p := by
  apply fqTolLfmis_unique tolKnightMoves 2 fqKnightTol2Pred
  intro ⟨x, y⟩
  by_cases hbig : fqShell (x, y) ≥ 9
  · rw [fqKnightTol2Pred_eq_odd_cb (x, y) (by omega)]
    by_cases hodd : (x + y) % 2 = 1
    · -- Odd square in max ≥ 9: ALL knight neighbors have max ≥ 7 and EVEN sum -> 0 occupied neighbors!
      have hzero : fqEarlierPredCount tolKnightMoves fqKnightTol2Pred (x, y) = 0 := by
        unfold fqEarlierPredCount
        have haux : ∀ (M : List (Int × Int)),
            (∀ d ∈ M, (d.1 + d.2) % 2 ≠ 0 ∧ d.1.natAbs ≤ 2 ∧ d.2.natAbs ≤ 2) →
            M.foldl (fun acc d =>
              let nx : Int := (x : Int) + d.1
              let ny : Int := (y : Int) + d.2
              if nx < 0 || ny < 0 then acc
              else if fqIdx (nx.toNat, ny.toNat) < fqIdx (x, y) &&
                      fqKnightTol2Pred (nx.toNat, ny.toNat) then acc + 1 else acc) 0 = 0 := by
          intro M hM
          induction M with
          | nil => rfl
          | cons d ds ih =>
            simp only [List.foldl_cons]
            have hd := hM d (List.mem_cons_self ..)
            by_cases hneg : (decide ((x : Int) + d.1 < 0) || decide ((y : Int) + d.2 < 0)) = true
            · rw [if_pos hneg]; exact ih (fun e he => hM e (List.mem_cons_of_mem _ he))
            · rw [if_neg hneg]
              have hnn : 0 ≤ (x : Int) + d.1 ∧ 0 ≤ (y : Int) + d.2 := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hneg; omega
              have hsh_v : fqShell (((x : Int) + d.1).toNat, ((y : Int) + d.2).toNat) ≥ 7 := by
                unfold fqShell at hbig ⊢; omega
              have hpf : fqKnightTol2Pred (((x : Int) + d.1).toNat, ((y : Int) + d.2).toNat) = false := by
                rw [fqKnightTol2Pred_eq_odd_cb _ hsh_v]; simp; omega
              simp only [hpf, Bool.and_false]
              exact ih (fun e he => hM e (List.mem_cons_of_mem _ he))
        apply haux tolKnightMoves
        intro d hd; unfold tolKnightMoves at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hzero]; simp [hodd]
    · -- Even square in max ≥ 9: exhibit TWO distinct earlier odd knight neighbors (both with max ≥ 7)!
      have hge2 : fqEarlierPredCount tolKnightMoves fqKnightTol2Pred (x, y) ≥ 2 := by
        by_cases h1 : x ≥ 2 ∧ y ≥ 2
        · -- Both (-2, -1) and (-1, -2) are in ℕ² and strictly smaller shell!
          apply fqEarlierPredCount_ge_two_of_two _ (x, y) (-2, -1) (-1, -2)
            (by decide) (by decide) (by decide)
          · refine ⟨by omega, by omega, fqIdx_lt_of_shell_lt _ _ (by unfold fqShell at hbig ⊢; omega), ?_⟩
            show fqKnightTol2Pred (((x : Int) + -2).toNat, ((y : Int) + -1).toNat) = true
            rw [fqKnightTol2Pred_eq_odd_cb _ (by unfold fqShell at hbig ⊢; omega)]; simp; omega
          · refine ⟨by omega, by omega, fqIdx_lt_of_shell_lt _ _ (by unfold fqShell at hbig ⊢; omega), ?_⟩
            show fqKnightTol2Pred (((x : Int) + -1).toNat, ((y : Int) + -2).toNat) = true
            rw [fqKnightTol2Pred_eq_odd_cb _ (by unfold fqShell at hbig ⊢; omega)]; simp; omega
        · by_cases h2 : x ≤ 1
          · -- y ≥ 9: both (+1, -2) and (+2, -1) are in ℕ² and strictly smaller shell (since x+2 ≤ 3 < 9 ≤ y)!
            apply fqEarlierPredCount_ge_two_of_two _ (x, y) (1, -2) (2, -1)
              (by decide) (by decide) (by decide)
            · refine ⟨by omega, by simp only [fqShell] at hbig; omega,
                      fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega), ?_⟩
              show fqKnightTol2Pred (((x : Int) + 1).toNat, ((y : Int) + -2).toNat) = true
              rw [fqKnightTol2Pred_eq_odd_cb _ (by simp only [fqShell] at hbig ⊢; omega)]
              simp only [beq_iff_eq]; simp only [fqShell] at hbig; omega
            · refine ⟨by omega, by simp only [fqShell] at hbig; omega,
                      fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega), ?_⟩
              show fqKnightTol2Pred (((x : Int) + 2).toNat, ((y : Int) + -1).toNat) = true
              rw [fqKnightTol2Pred_eq_odd_cb _ (by simp only [fqShell] at hbig ⊢; omega)]
              simp only [beq_iff_eq]; simp only [fqShell] at hbig; omega
          · -- x ≥ 2 and y ≤ 1 -> x ≥ 9: both (-2, +1) and (-1, +2) are in ℕ² and strictly smaller shell!
            apply fqEarlierPredCount_ge_two_of_two _ (x, y) (-2, 1) (-1, 2)
              (by decide) (by decide) (by decide)
            · refine ⟨by simp only [fqShell] at hbig; omega, by omega,
                      fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega), ?_⟩
              show fqKnightTol2Pred (((x : Int) + -2).toNat, ((y : Int) + 1).toNat) = true
              rw [fqKnightTol2Pred_eq_odd_cb _ (by simp only [fqShell] at hbig ⊢; omega)]; simp; omega
            · refine ⟨by simp only [fqShell] at hbig; omega, by omega,
                      fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega), ?_⟩
              show fqKnightTol2Pred (((x : Int) + -1).toNat, ((y : Int) + 2).toNat) = true
              rw [fqKnightTol2Pred_eq_odd_cb _ (by simp only [fqShell] at hbig ⊢; omega)]; simp; omega
      have hfalse : ((x + y) % 2 == 1) = false := by simp; omega
      rw [hfalse]; simp [show ¬(fqEarlierPredCount tolKnightMoves fqKnightTol2Pred (x, y) < 2) by omega]
  · have hbox := fqKnightTol2CheckBox_8
    unfold fqKnightTol2CheckBox at hbox
    simp only [List.all_eq_true, beq_iff_eq] at hbox
    have hx : x ∈ List.range 9 := List.mem_range.mpr (by unfold fqShell at hbig; omega)
    have hy : y ∈ List.range 9 := List.mem_range.mpr (by unfold fqShell at hbig; omega)
    exact hbox x hx y hy

/-- **Theorem 4B (Parity-Inverted Self-Healing of `r = 2` FQ Knights for `max x y ≥ 7`):** -/
theorem fq_knight_tol2_self_healing (x y : Nat) (h : max x y ≥ 7) :
    fqTolLfmis tolKnightMoves 2 (x, y) = ((x + y) % 2 == 1) := by
  rw [fq_knight_tol2_eq, fqKnightTol2Pred_eq_odd_cb (x, y) h]

-- Exact shell & box counts for `r = 2` FQ Knights!
def fqKnightTol2ShellCount (k : Nat) : Nat :=
  if k = 0 then 1
  else fqCountSeg (fun y => fqKnightTol2Pred (k, y)) (k + 1) +
       fqCountSeg (fun x => fqKnightTol2Pred (x, k)) k

def fqKnightTol2BoxCount : Nat → Nat
  | 0 => 1
  | k + 1 => fqKnightTol2BoxCount k + fqKnightTol2ShellCount (k + 1)

private theorem fqCountSeg_congr' (f g : Nat → Bool) (n : Nat)
    (h : ∀ i < n, f i = g i) : fqCountSeg f n = fqCountSeg g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fqCountSeg
    rw [ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

private theorem fqCountSeg_odd_parity (c : Nat) (n : Nat) :
    fqCountSeg (fun i => (c + i) % 2 == 1) n =
    if c % 2 = 1 then (n + 1) / 2 else n / 2 := by
  induction n with
  | zero => simp [fqCountSeg]
  | succ n ih =>
    unfold fqCountSeg
    rw [ih]
    by_cases hc : c % 2 = 1 <;> by_cases hn : n % 2 = 0
    · rw [if_pos hc, if_pos hc]; have : ((c + n) % 2 == 1) = true := by simp; omega
      rw [this]; simp; omega
    · rw [if_pos hc, if_pos hc]; have : ((c + n) % 2 == 1) = false := by simp; omega
      rw [this]; simp; omega
    · rw [if_neg hc, if_neg hc]; have : ((c + n) % 2 == 1) = false := by simp; omega
      rw [this]; simp; omega
    · rw [if_neg hc, if_neg hc]; have : ((c + n) % 2 == 1) = true := by simp; omega
      rw [this]; simp; omega

/-- **Theorem 4C (Exact Shell Count of `r = 2` FQ Knights for All `k ≥ 7`):** -/
theorem fq_knight_tol2_shell_count (k : Nat) (hk : k ≥ 7) :
    fqKnightTol2ShellCount k = if k % 2 = 1 then k + 1 else k := by
  unfold fqKnightTol2ShellCount
  rw [if_neg (by omega)]
  have h1 : fqCountSeg (fun y => fqKnightTol2Pred (k, y)) (k + 1) =
            fqCountSeg (fun y => (k + y) % 2 == 1) (k + 1) := by
    apply fqCountSeg_congr'; intro y _
    exact fqKnightTol2Pred_eq_odd_cb (k, y) (by simp only [fqShell]; omega)
  have h2 : fqCountSeg (fun x => fqKnightTol2Pred (x, k)) k =
            fqCountSeg (fun x => (k + x) % 2 == 1) k := by
    apply fqCountSeg_congr'; intro x _
    rw [fqKnightTol2Pred_eq_odd_cb (x, k) (by simp only [fqShell]; omega)]
    rw [Nat.add_comm x k]
  rw [h1, h2, fqCountSeg_odd_parity, fqCountSeg_odd_parity]
  by_cases ho : k % 2 = 1
  · rw [if_pos ho, if_pos ho, if_pos ho]; omega
  · rw [if_neg ho, if_neg ho, if_neg ho]; omega

/-- **Theorem 4D (Exact Box Count & Asymptotic Density `1/2` of `r = 2` FQ Knights for All `k ≥ 6`):**
For every `k ≥ 6`, `2 * fqKnightTol2BoxCount k = (k + 1)^2 - (k + 1) % 2 + 8`,
proving exact asymptotic density `1/2` with inverted checkerboard parity! -/
theorem fq_knight_tol2_box_count_exact (k : Nat) (hk : k ≥ 6) :
    2 * fqKnightTol2BoxCount k + (k + 1) % 2 = (k + 1) * (k + 1) + 8 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk6 : k = 5
    · subst hk6; decide
    · unfold fqKnightTol2BoxCount
      rw [fq_knight_tol2_shell_count (k + 1) (by omega)]
      have hih := ih (by omega)
      have hsq := fq_sq_succ (k + 1)
      by_cases ho : (k + 1) % 2 = 1
      · rw [if_pos ho]; omega
      · rw [if_neg ho]; omega

end Stendhal
