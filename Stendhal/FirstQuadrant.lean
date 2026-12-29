import Stendhal.Spiral
import Stendhal.LFMIS

/-
Stendhal.FirstQuadrant

Exact classification of greedy spiral leaper placement on the first-quadrant boustrophedon
square spiral `ℕ × ℕ` (OEIS `A319290`/`A319289`/`A392181`, N. J. A. Sloane, Feb 14, 2026):

1. `fqIdx_fqCoord` & `fqCoord_fqIdx`: Closed-form bijection between `ℕ × ℕ` and `ℕ`,
   shell monotonicity (`fqShell u < fqShell v → fqIdx u < fqIdx v`), unit-step adjacency
   (`fqCoord_step_unit`), and strict chessboard parity alternation (`fqCoord_parity`).
2. `fqLfmis_unique`: Universal uniqueness characterization of LFMIS on `ℕ × ℕ` under `fqIdx`.
3. `fq_orth_eq_lfmis` (All Orthogonal `(a, 0)`-Leapers, `a ≥ 1`): Exact formula
   `((x / a + y / a) % 2 == 0)` on all of `ℕ × ℕ` (zero offset, zero jamming loss, density `1/2`).
4. `fq_fers_eq_even_y`: For Fers `(1, 1)` on `ℕ × ℕ`, exact formula `(y % 2 == 0)`.
5. `fq_knight_eq_lfmis`, `fq_knight_self_healing`, `fq_knight_shell_count`, and
   `fq_knight_box_count_exact` (Unconditional Resolution of OEIS `A392181`):
   Proves that `A392181` has exactly 20 defects inside `[0, 7] × [0, 9]`, self-heals completely
   at shell `k = 10` into the exact optimal checkerboard `(x + y) % 2 == 0`, satisfies
   `2 * C_FQ(k) + 20 = (k + 1)^2 + (k + 1) % 2` for all `k ≥ 9`, and achieves exact asymptotic
   density `1/2` — establishing a sharp geometry-induced jamming transition from `1/3` on the
   full plane (`A308885`) to `1/2` on the first quadrant (`A392181`)!
-/

namespace Stendhal

/-- First-quadrant L∞ shell `max x y`. -/
def fqShell (p : Nat × Nat) : Nat := max p.1 p.2

/-- Closed-form OEIS first-quadrant boustrophedon square spiral index `fqIdx : ℕ × ℕ → ℕ`.
Shell `k` occupies indices `k^2 .. (k+1)^2 - 1` (length `2k + 1`):
- Odd `k`:  East up (`x = k, y = 0..k`) then North left (`y = k, x = k-1..0`)
- Even `k`: North right (`y = k, x = 0..k`) then East down (`x = k, y = k-1..0`)
Matches OEIS `A319290`, `A319289`, `A392181`, `A392182`, `A392183`. -/
def fqIdx (p : Nat × Nat) : Nat :=
  let x := p.1
  let y := p.2
  let k := fqShell p
  if k % 2 = 1 then
    if x = k then k * k + y else k * k + 2 * k - x
  else
    if y = k then k * k + x else k * k + 2 * k - y

/-- Find the unique `k` with `k^2 ≤ n < (k + 1)^2`. -/
def findFqShell (n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    let k := findFqShell n fuel
    if n < (k + 1) * (k + 1) then k else k + 1

def fqShellOfIdx (n : Nat) : Nat := findFqShell n n

/-- Closed-form inverse `fqCoord : ℕ → ℕ × ℕ` of `fqIdx`. -/
def fqCoord (n : Nat) : Nat × Nat :=
  let k := fqShellOfIdx n
  let off := n - k * k
  if k % 2 = 1 then
    if off ≤ k then (k, off) else (2 * k - off, k)
  else
    if off ≤ k then (off, k) else (k, 2 * k - off)

theorem fq_sq_succ (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

theorem fqIdx_bounds (p : Nat × Nat) :
    fqShell p * fqShell p ≤ fqIdx p ∧
    fqIdx p < (fqShell p + 1) * (fqShell p + 1) := by
  rcases p with ⟨x, y⟩
  have hsq := fq_sq_succ (fqShell (x, y))
  have hx : x ≤ fqShell (x, y) := Nat.le_max_left x y
  have hy : y ≤ fqShell (x, y) := Nat.le_max_right x y
  have hside : x = fqShell (x, y) ∨ y = fqShell (x, y) := by
    simp only [fqShell]; omega
  unfold fqIdx
  dsimp only
  by_cases hodd : fqShell (x, y) % 2 = 1
  · rw [if_pos hodd]
    by_cases hxk : x = fqShell (x, y)
    · rw [if_pos hxk]; omega
    · rw [if_neg hxk]; omega
  · rw [if_neg hodd]
    by_cases hyk : y = fqShell (x, y)
    · rw [if_pos hyk]; omega
    · rw [if_neg hyk]; omega

theorem fqIdx_lt_of_shell_lt (u v : Nat × Nat) (h : fqShell u < fqShell v) :
    fqIdx u < fqIdx v := by
  have hbu := (fqIdx_bounds u).2
  have hbv := (fqIdx_bounds v).1
  have hle : fqShell u + 1 ≤ fqShell v := by omega
  have hmul := Nat.mul_le_mul hle hle
  omega

theorem fqIdx_injective (u v : Nat × Nat) (h : fqIdx u = fqIdx v) : u = v := by
  have hsh : fqShell u = fqShell v := by
    by_cases hlt : fqShell u < fqShell v
    · exfalso; exact Nat.ne_of_lt (fqIdx_lt_of_shell_lt u v hlt) h
    · by_cases hgt : fqShell v < fqShell u
      · exfalso; exact Nat.ne_of_gt (fqIdx_lt_of_shell_lt v u hgt) h
      · omega
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  generalize hkeq : fqShell (ux, uy) = k at hsh
  have hvkeq : fqShell (vx, vy) = k := hsh.symm
  have hux : ux ≤ k := by have : max ux uy = k := hkeq; omega
  have huy : uy ≤ k := by have : max ux uy = k := hkeq; omega
  have hvx : vx ≤ k := by have : max vx vy = k := hvkeq; omega
  have hvy : vy ≤ k := by have : max vx vy = k := hvkeq; omega
  have hus : ux = k ∨ uy = k := by have : max ux uy = k := hkeq; omega
  have hvs : vx = k ∨ vy = k := by have : max vx vy = k := hvkeq; omega
  unfold fqIdx at h; dsimp only at h
  rw [hkeq, hvkeq] at h
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd, if_pos hodd] at h
    by_cases hu1 : ux = k <;> by_cases hv1 : vx = k
    · rw [if_pos hu1, if_pos hv1] at h; exact Prod.ext (by omega) (by omega)
    · rw [if_pos hu1, if_neg hv1] at h; omega
    · rw [if_neg hu1, if_pos hv1] at h; omega
    · rw [if_neg hu1, if_neg hv1] at h; exact Prod.ext (by omega) (by omega)
  · rw [if_neg hodd, if_neg hodd] at h
    by_cases hu1 : uy = k <;> by_cases hv1 : vy = k
    · rw [if_pos hu1, if_pos hv1] at h; exact Prod.ext (by omega) (by omega)
    · rw [if_pos hu1, if_neg hv1] at h; omega
    · rw [if_neg hu1, if_pos hv1] at h; omega
    · rw [if_neg hu1, if_neg hv1] at h; exact Prod.ext (by omega) (by omega)

theorem findFqShell_spec (n fuel : Nat) :
    findFqShell n fuel * findFqShell n fuel ≤ n ∧
    (findFqShell n fuel = fuel ∨ n < (findFqShell n fuel + 1) * (findFqShell n fuel + 1)) := by
  induction fuel with
  | zero => exact ⟨Nat.zero_le _, Or.inl rfl⟩
  | succ f ih =>
    unfold findFqShell; dsimp only
    by_cases hlt : n < (findFqShell n f + 1) * (findFqShell n f + 1)
    · rw [if_pos hlt]; exact ⟨ih.1, Or.inr hlt⟩
    · rw [if_neg hlt]
      have hcur : findFqShell n f = f := by
        rcases ih.2 with h1 | h2
        · exact h1
        · exact absurd h2 hlt
      exact ⟨by omega, Or.inl (by omega)⟩

theorem fqShellOfIdx_spec (n : Nat) :
    fqShellOfIdx n * fqShellOfIdx n ≤ n ∧
    n < (fqShellOfIdx n + 1) * (fqShellOfIdx n + 1) := by
  have hspec := findFqShell_spec n n
  refine ⟨hspec.1, ?_⟩
  rcases hspec.2 with h1 | h2
  · unfold fqShellOfIdx; rw [h1]
    have hsq := fq_sq_succ n; omega
  · exact h2

theorem fqIdx_fqCoord (n : Nat) : fqIdx (fqCoord n) = n := by
  obtain ⟨hlo, hhi⟩ := fqShellOfIdx_spec n
  unfold fqCoord; dsimp only
  generalize hkeq : fqShellOfIdx n = k at hlo hhi ⊢
  have hsq := fq_sq_succ k
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd]
    by_cases hle : n - k * k ≤ k
    · rw [if_pos hle]
      have hsh : fqShell (k, n - k * k) = k := by simp only [fqShell]; omega
      unfold fqIdx; dsimp only; rw [hsh, if_pos hodd, if_pos rfl]; omega
    · rw [if_neg hle]
      have hsh : fqShell (2 * k - (n - k * k), k) = k := by simp only [fqShell]; omega
      unfold fqIdx; dsimp only; rw [hsh, if_pos hodd, if_neg (by omega)]; omega
  · rw [if_neg hodd]
    by_cases hle : n - k * k ≤ k
    · rw [if_pos hle]
      have hsh : fqShell (n - k * k, k) = k := by simp only [fqShell]; omega
      unfold fqIdx; dsimp only; rw [hsh, if_neg hodd, if_pos rfl]; omega
    · rw [if_neg hle]
      have hsh : fqShell (k, 2 * k - (n - k * k)) = k := by simp only [fqShell]; omega
      unfold fqIdx; dsimp only; rw [hsh, if_neg hodd, if_neg (by omega)]; omega

theorem fqCoord_fqIdx (p : Nat × Nat) : fqCoord (fqIdx p) = p :=
  fqIdx_injective _ _ (fqIdx_fqCoord (fqIdx p))

/-- First-quadrant `(a, b)`-leaper adjacency on `ℕ × ℕ`. -/
def fqLeaperAdj (a b : Nat) (u v : Nat × Nat) : Prop :=
  let dx := ((u.1 : Int) - (v.1 : Int)).natAbs
  let dy := ((u.2 : Int) - (v.2 : Int)).natAbs
  (dx = a ∧ dy = b) ∨ (dx = b ∧ dy = a)

instance (a b : Nat) (u v : Nat × Nat) : Decidable (fqLeaperAdj a b u v) := by
  unfold fqLeaperAdj; infer_instance

/-- Every consecutive pair `(fqCoord n, fqCoord (n + 1))` differs by a unit orthogonal step! -/
theorem fqCoord_step_unit (n : Nat) :
    fqLeaperAdj 1 0 (fqCoord n) (fqCoord (n + 1)) := by
  obtain ⟨hlo, hhi⟩ := fqShellOfIdx_spec n
  obtain ⟨hlo', hhi'⟩ := fqShellOfIdx_spec (n + 1)
  unfold fqCoord; dsimp only
  generalize hkeq : fqShellOfIdx n = k at hlo hhi ⊢
  generalize hkeq' : fqShellOfIdx (n + 1) = k' at hlo' hhi' ⊢
  have hsq := fq_sq_succ k
  by_cases hsame : n + 1 < (k + 1) * (k + 1)
  · have hkk' : k = k' := by
      by_cases hlt : k' < k
      · exfalso; have hle : k' + 1 ≤ k := by omega
        have hmul := Nat.mul_le_mul hle hle; omega
      · by_cases hgt : k < k'
        · exfalso; have hle : k + 1 ≤ k' := by omega
          have hmul := Nat.mul_le_mul hle hle; omega
        · omega
    rw [← hkk']
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd, if_pos hodd]
      by_cases h1 : n - k * k ≤ k <;> by_cases h2 : n + 1 - k * k ≤ k
      · rw [if_pos h1, if_pos h2]; exact Or.inr ⟨by omega, by omega⟩
      · rw [if_pos h1, if_neg h2]; exact Or.inl ⟨by omega, by omega⟩
      · omega
      · rw [if_neg h1, if_neg h2]; exact Or.inl ⟨by omega, by omega⟩
    · rw [if_neg hodd, if_neg hodd]
      by_cases h1 : n - k * k ≤ k <;> by_cases h2 : n + 1 - k * k ≤ k
      · rw [if_pos h1, if_pos h2]; exact Or.inl ⟨by omega, by omega⟩
      · rw [if_pos h1, if_neg h2]; exact Or.inr ⟨by omega, by omega⟩
      · omega
      · rw [if_neg h1, if_neg h2]; exact Or.inr ⟨by omega, by omega⟩
  · have hn_end : n + 1 = (k + 1) * (k + 1) := by omega
    have hkk' : k' = k + 1 := by
      by_cases hlt : k' < k + 1
      · exfalso; have hle : k' + 1 ≤ k + 1 := by omega
        have hmul := Nat.mul_le_mul hle hle; omega
      · by_cases hgt : k + 1 < k'
        · exfalso; have hle : k + 1 + 1 ≤ k' := by omega
          have hmul := Nat.mul_le_mul hle hle
          have hsq2 := fq_sq_succ (k + 1); omega
        · omega
    subst hkk'
    have hoff2 : n + 1 - (k + 1) * (k + 1) = 0 := by omega
    by_cases hodd : k % 2 = 1
    · have hk1 : k ≥ 1 := by omega
      have heven : ¬((k + 1) % 2 = 1) := by omega
      have hgt1 : ¬(n - k * k ≤ k) := by omega
      have hle2 : n + 1 - (k + 1) * (k + 1) ≤ k + 1 := by omega
      rw [if_pos hodd, if_neg heven, if_neg hgt1, if_pos hle2]
      exact Or.inr ⟨by omega, by omega⟩
    · have hodd' : (k + 1) % 2 = 1 := by omega
      have hle2 : n + 1 - (k + 1) * (k + 1) ≤ k + 1 := by omega
      rw [if_neg hodd, if_pos hodd', if_pos hle2]
      by_cases hk0 : k = 0
      · subst hk0; rw [if_pos (by omega)]; exact Or.inl ⟨by omega, by omega⟩
      · rw [if_neg (by omega)]; exact Or.inl ⟨by omega, by omega⟩

theorem fqCoord_parity (n : Nat) :
    ((fqCoord n).1 + (fqCoord n).2) % 2 = n % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := fqCoord_step_unit n
    unfold fqLeaperAdj at hstep
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

-- ============================================================================
-- Universal LFMIS on ℕ × ℕ under fqIdx
-- ============================================================================

def fqHasEarlierNeighbor (Adj : Nat × Nat → Nat × Nat → Prop) [DecidableRel Adj]
    (n : Nat) (f : ∀ m < n, Bool) : Bool :=
  let rec go (m : Nat) (hm : m ≤ n) : Bool :=
    match m with
    | 0 => false
    | m' + 1 =>
      if f m' (by omega) && decide (Adj (fqCoord m') (fqCoord n)) then true
      else go m' (by omega)
  go n (Nat.le_refl n)

private theorem fqHasEarlierNeighbor_go_true (Adj : Nat × Nat → Nat × Nat → Prop) [DecidableRel Adj]
    (n : Nat) (f : ∀ m < n, Bool) :
    ∀ (m : Nat) (hm : m ≤ n),
      fqHasEarlierNeighbor.go Adj n f m hm = true ↔
      ∃ j : Nat, ∃ hj : j < m, f j (by omega) = true ∧ Adj (fqCoord j) (fqCoord n) := by
  intro m hm
  induction m with
  | zero => simp [fqHasEarlierNeighbor.go]
  | succ m' ih =>
    unfold fqHasEarlierNeighbor.go
    by_cases hcond : (f m' (by omega) && decide (Adj (fqCoord m') (fqCoord n))) = true
    · rw [if_pos hcond]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨fun _ => ⟨m', Nat.lt_succ_self m', hcond.1, hcond.2⟩, fun _ => rfl⟩
    · rw [if_neg hcond, ih (by omega)]
      constructor
      · rintro ⟨j, hj, hf, hadj⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hf, hadj⟩
      · rintro ⟨j, hj, hf, hadj⟩
        by_cases hjm : j = m'
        · subst hjm; exfalso; apply hcond; simp [hf, hadj]
        · exact ⟨j, by omega, hf, hadj⟩

noncomputable def fqLfmisIdx (Adj : Nat × Nat → Nat × Nat → Prop) [DecidableRel Adj] : Nat → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n rec => !fqHasEarlierNeighbor Adj n rec)

noncomputable def fqLfmis (Adj : Nat × Nat → Nat × Nat → Prop) [DecidableRel Adj] (p : Nat × Nat) : Bool :=
  fqLfmisIdx Adj (fqIdx p)

private theorem fqLfmisIdx_eq_false_iff (Adj : Nat × Nat → Nat × Nat → Prop) [DecidableRel Adj] (n : Nat) :
    fqLfmisIdx Adj n = false ↔
    ∃ j : Nat, j < n ∧ fqLfmisIdx Adj j = true ∧ Adj (fqCoord j) (fqCoord n) := by
  have heq : fqLfmisIdx Adj n = !fqHasEarlierNeighbor Adj n (fun m _ => fqLfmisIdx Adj m) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ n
  rw [heq]
  simp only [Bool.not_eq_false', fqHasEarlierNeighbor, fqHasEarlierNeighbor_go_true]
  exact ⟨fun ⟨j, hj, hf, ha⟩ => ⟨j, hj, hf, ha⟩, fun ⟨j, hj, hf, ha⟩ => ⟨j, hj, hf, ha⟩⟩

theorem fqLfmis_unique (Adj : Nat × Nat → Nat × Nat → Prop) [DecidableRel Adj]
    (P : Nat × Nat → Bool)
    (hIndep : ∀ u v : Nat × Nat, P u = true → P v = true → ¬Adj u v)
    (hDom : ∀ u : Nat × Nat, P u = false →
      ∃ v : Nat × Nat, fqIdx v < fqIdx u ∧ Adj v u ∧ P v = true) :
    ∀ p : Nat × Nat, fqLfmis Adj p = P p := by
  have hIdx : ∀ n : Nat, fqLfmisIdx Adj n = P (fqCoord n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases hP : P (fqCoord n)
      · obtain ⟨v, hv_lt, hv_adj, hv_P⟩ := hDom (fqCoord n) hP
        rw [fqIdx_fqCoord] at hv_lt
        have hlv : fqLfmisIdx Adj (fqIdx v) = true := by
          rw [ih (fqIdx v) hv_lt, fqCoord_fqIdx, hv_P]
        exact (fqLfmisIdx_eq_false_iff Adj n).mpr
          ⟨fqIdx v, hv_lt, hlv, by rw [fqCoord_fqIdx]; exact hv_adj⟩
      · cases hL : fqLfmisIdx Adj n
        · exfalso
          obtain ⟨j, hj_lt, hj_L, hj_adj⟩ := (fqLfmisIdx_eq_false_iff Adj n).mp hL
          have hj_P : P (fqCoord j) = true := by rw [← ih j hj_lt]; exact hj_L
          exact hIndep (fqCoord j) (fqCoord n) hj_P hP hj_adj
        · rfl
  intro p
  unfold fqLfmis
  rw [hIdx (fqIdx p), fqCoord_fqIdx]

-- ============================================================================
-- Theorem 1: Universal First-Quadrant Orthogonal (a, 0) Classification (all a ≥ 1)
-- ============================================================================

def fqOrthPred (a : Nat) (p : Nat × Nat) : Bool :=
  (p.1 / a + p.2 / a) % 2 == 0

theorem fq_orth_eq_lfmis (a : Nat) (ha : a ≥ 1) :
    ∀ p : Nat × Nat, fqLfmis (fqLeaperAdj a 0) p = fqOrthPred a p := by
  apply fqLfmis_unique (fqLeaperAdj a 0) (fqOrthPred a)
  · intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
    simp only [fqOrthPred, beq_iff_eq] at hu hv
    unfold fqLeaperAdj at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hvy : vy = uy := by omega
      subst hvy
      rcases (by omega : vx = ux + a ∨ ux = vx + a) with hvx | hux
      · subst hvx; rw [Nat.add_div_right ux (by omega)] at hv; omega
      · subst hux; rw [Nat.add_div_right vx (by omega)] at hu; omega
    · have hvx : vx = ux := by omega
      subst hvx
      rcases (by omega : vy = uy + a ∨ uy = vy + a) with hvy | huy
      · subst hvy; rw [Nat.add_div_right uy (by omega)] at hv; omega
      · subst huy; rw [Nat.add_div_right vy (by omega)] at hu; omega
  · intro ⟨x, y⟩ hu
    simp only [fqOrthPred, beq_eq_false_iff_ne] at hu
    have hnotboth : ¬(x < a ∧ y < a) := by
      intro ⟨hx, hy⟩
      rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy] at hu; omega
    by_cases hxy : y < x
    · have hxa : x ≥ a := by omega
      refine ⟨(x - a, y), fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell]; omega),
              Or.inl ⟨by omega, by omega⟩, ?_⟩
      simp only [fqOrthPred, beq_iff_eq]
      have hdiv : x / a = (x - a) / a + 1 := by
        rw [← Nat.add_div_right (x - a) (by omega), Nat.sub_add_cancel hxa]
      omega
    · by_cases hyx : x < y
      · have hya : y ≥ a := by omega
        refine ⟨(x, y - a), fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell]; omega),
                Or.inr ⟨by omega, by omega⟩, ?_⟩
        simp only [fqOrthPred, beq_iff_eq]
        have hdiv : y / a = (y - a) / a + 1 := by
          rw [← Nat.add_div_right (y - a) (by omega), Nat.sub_add_cancel hya]
        omega
      · -- x = y implies x / a + y / a = 2 * (x / a), even! Contradiction with hu!
        have heq : x = y := by omega
        subst heq; omega

-- ============================================================================
-- Theorem 2: First-Quadrant Fers (1, 1) Exact Formula
-- ============================================================================

theorem fq_fers_eq_even_y :
    ∀ p : Nat × Nat, fqLfmis (fqLeaperAdj 1 1) p = (p.2 % 2 == 0) := by
  apply fqLfmis_unique (fqLeaperAdj 1 1) (fun p => p.2 % 2 == 0)
  · intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
    simp only [beq_iff_eq] at hu hv
    unfold fqLeaperAdj at hadj
    rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · intro ⟨x, y⟩ hu
    simp only [beq_eq_false_iff_ne] at hu
    have hy1 : y ≥ 1 := by omega
    by_cases hx0 : x = 0
    · subst hx0
      -- (0, y) with y odd! Neighbor is (1, y - 1):
      -- If y ≥ 3: shell (1, y - 1) = y - 1 < y = shell (0, y)!
      -- If y = 1: (1, 0) has fqIdx 1 < 3 = fqIdx (0, 1)!
      refine ⟨(1, y - 1), ?_, Or.inl ⟨by omega, by omega⟩, by simp; omega⟩
      by_cases hy3 : y ≥ 3
      · exact fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell]; omega)
      · have hy_eq : y = 1 := by omega
        subst hy_eq; decide
    · -- x ≥ 1, y ≥ 1: neighbor (x - 1, y - 1) has strictly smaller shell!
      refine ⟨(x - 1, y - 1), fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell]; omega),
              Or.inl ⟨by omega, by omega⟩, by simp; omega⟩

-- ============================================================================
-- Theorem 3: Unconditional Resolution of OEIS A392181 (First-Quadrant Knight)
-- ============================================================================

/-- The exact 20 defect coordinates where `A392181` differs from the checkerboard `(x + y) % 2 == 0`.
All 20 lie inside `[0, 7] × [0, 9]`. -/
def fqKnightDefects : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 7), (1, 0), (1, 3), (1, 5), (1, 9), (2, 0), (2, 2), (2, 6),
   (2, 8), (3, 1), (3, 4), (4, 2), (4, 6), (5, 0), (5, 3), (5, 5), (6, 2), (7, 1)]

/-- Exact global predicate for OEIS `A392181` on all of `ℕ × ℕ`. -/
def fqKnightPred (p : Nat × Nat) : Bool :=
  let cb := (p.1 + p.2) % 2 == 0
  if p ∈ fqKnightDefects then !cb else cb

theorem fqKnightPred_eq_checkerboard (p : Nat × Nat) (h : fqShell p ≥ 10) :
    fqKnightPred p = ((p.1 + p.2) % 2 == 0) := by
  have hnot : p ∉ fqKnightDefects := by
    intro hm
    simp only [fqKnightDefects, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [fqShell] at h; omega)
  unfold fqKnightPred; dsimp only; rw [if_neg hnot]

private def fqKnightMoves : List (Int × Int) :=
  [(2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)]

private def fqCheckIndepBox (r : Nat) : Bool :=
  (List.range (r + 1)).all fun x =>
    (List.range (r + 1)).all fun y =>
      !fqKnightPred (x, y) ||
      fqKnightMoves.all fun m =>
        let nx := (x : Int) + m.1
        let ny := (y : Int) + m.2
        if nx < 0 || ny < 0 then true else !fqKnightPred (nx.toNat, ny.toNat)

private def fqCheckDomBox (r : Nat) : Bool :=
  (List.range (r + 1)).all fun x =>
    (List.range (r + 1)).all fun y =>
      fqKnightPred (x, y) ||
      fqKnightMoves.any fun m =>
        let nx := (x : Int) + m.1
        let ny := (y : Int) + m.2
        if nx < 0 || ny < 0 then false
        else fqKnightPred (nx.toNat, ny.toNat) && decide (fqIdx (nx.toNat, ny.toNat) < fqIdx (x, y))

private theorem fqCheckIndepBox_11 : fqCheckIndepBox 11 = true := by decide
private theorem fqCheckDomBox_11 : fqCheckDomBox 11 = true := by decide

/-- **Theorem 3A (Unconditional Resolution of OEIS A392181):**
For EVERY `(x, y) ∈ ℕ × ℕ`, `fqLfmis (fqLeaperAdj 2 1) (x, y) = fqKnightPred (x, y)`. -/
theorem fq_knight_eq_lfmis :
    ∀ p : Nat × Nat, fqLfmis (fqLeaperAdj 2 1) p = fqKnightPred p := by
  apply fqLfmis_unique (fqLeaperAdj 2 1) fqKnightPred
  · -- Independence
    intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
    by_cases hbig : fqShell (ux, uy) ≥ 12
    · have hv_big : fqShell (vx, vy) ≥ 10 := by
        unfold fqLeaperAdj at hadj; simp only [fqShell] at hbig ⊢
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [fqKnightPred_eq_checkerboard (ux, uy) (by omega)] at hu
      rw [fqKnightPred_eq_checkerboard (vx, vy) hv_big] at hv
      simp only [beq_iff_eq] at hu hv
      unfold fqLeaperAdj at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hbox := fqCheckIndepBox_11
      unfold fqCheckIndepBox at hbox
      simp only [List.all_eq_true] at hbox
      have hux : ux ∈ List.range 12 := List.mem_range.mpr (by simp only [fqShell] at hbig; omega)
      have huy : uy ∈ List.range 12 := List.mem_range.mpr (by simp only [fqShell] at hbig; omega)
      have hcell := hbox ux hux uy huy
      rw [hu] at hcell
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hcell
      have hmem : ((vx : Int) - (ux : Int), (vy : Int) - (uy : Int)) ∈ fqKnightMoves := by
        unfold fqLeaperAdj at hadj; unfold fqKnightMoves
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases (by omega : (vx : Int) - (ux : Int) = 2 ∨ (vx : Int) - (ux : Int) = -2) with hx | hx <;>
          rcases (by omega : (vy : Int) - (uy : Int) = 1 ∨ (vy : Int) - (uy : Int) = -1) with hy | hy <;>
          simp [hx, hy]
        · rcases (by omega : (vx : Int) - (ux : Int) = 1 ∨ (vx : Int) - (ux : Int) = -1) with hx | hx <;>
          rcases (by omega : (vy : Int) - (uy : Int) = 2 ∨ (vy : Int) - (uy : Int) = -2) with hy | hy <;>
          simp [hx, hy]
      have hneg := hcell _ hmem
      have hnx : ((ux : Int) + ((vx : Int) - (ux : Int))) = (vx : Int) := by omega
      have hny : ((uy : Int) + ((vy : Int) - (uy : Int))) = (vy : Int) := by omega
      simp only [hnx, hny] at hneg
      have hnn : (decide ((vx : Int) < 0) || decide ((vy : Int) < 0)) = false := by
        simp [show ¬((vx : Int) < 0) by omega, show ¬((vy : Int) < 0) by omega]
      rw [if_neg (by rw [hnn]; decide)] at hneg
      have et1 : (vx : Int).toNat = vx := Int.toNat_natCast vx
      have et2 : (vy : Int).toNat = vy := Int.toNat_natCast vy
      rw [et1, et2, hv] at hneg
      exact Bool.noConfusion hneg
  · -- Backward Domination (3-line geometric proof for max x y ≥ 12 + 12x12 kernel decide!)
    intro ⟨x, y⟩ hu
    by_cases hbig : fqShell (x, y) ≥ 12
    · rw [fqKnightPred_eq_checkerboard (x, y) (by omega)] at hu
      simp only [beq_eq_false_iff_ne] at hu
      by_cases h1 : x ≥ 2 ∧ y ≥ 1
      · refine ⟨(x - 2, y - 1), fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega),
                Or.inl ⟨by omega, by omega⟩, ?_⟩
        rw [fqKnightPred_eq_checkerboard _ (by simp only [fqShell] at hbig ⊢; omega)]
        simp only [beq_iff_eq]; omega
      · by_cases h2 : x ≤ 1
        · refine ⟨(x + 1, y - 2), fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega),
                  Or.inr ⟨by omega, by simp only [fqShell] at hbig; omega⟩, ?_⟩
          rw [fqKnightPred_eq_checkerboard _ (by simp only [fqShell] at hbig ⊢; omega)]
          simp only [beq_iff_eq]; simp only [fqShell] at hbig; omega
        · refine ⟨(x - 2, 1), fqIdx_lt_of_shell_lt _ _ (by simp only [fqShell] at hbig ⊢; omega),
                  Or.inl ⟨by simp only [fqShell] at hbig; omega, by omega⟩, ?_⟩
          rw [fqKnightPred_eq_checkerboard _ (by simp only [fqShell] at hbig ⊢; omega)]
          simp only [beq_iff_eq]; simp only [fqShell] at hbig; omega
    · have hbox := fqCheckDomBox_11
      unfold fqCheckDomBox at hbox
      simp only [List.all_eq_true] at hbox
      have hx : x ∈ List.range 12 := List.mem_range.mpr (by simp only [fqShell] at hbig; omega)
      have hy : y ∈ List.range 12 := List.mem_range.mpr (by simp only [fqShell] at hbig; omega)
      have hcell := hbox x hx y hy
      rw [hu] at hcell
      simp only [Bool.false_or, List.any_eq_true] at hcell
      rcases hcell with ⟨⟨dx, dy⟩, hmem, hcond⟩
      by_cases hneg : ((x : Int) + dx < 0) ∨ ((y : Int) + dy < 0)
      · have htrue : (decide ((x : Int) + dx < 0) || decide ((y : Int) + dy < 0)) = true := by
          rcases hneg with h | h <;> simp [h]
        rw [if_pos (by rw [htrue])] at hcond
        exact Bool.noConfusion hcond
      · have hfalse : (decide ((x : Int) + dx < 0) || decide ((y : Int) + dy < 0)) = false := by
          simp [show ¬((x : Int) + dx < 0) by omega, show ¬((y : Int) + dy < 0) by omega]
        rw [if_neg (by rw [hfalse]; decide)] at hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨(((x : Int) + dx).toNat, ((y : Int) + dy).toNat), hcond.2, ?_, hcond.1⟩
        simp only [fqKnightMoves, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        unfold fqLeaperAdj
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

/-- **Theorem 3B (Self-Healing of OEIS A392181):**
For EVERY `(x, y) ∈ ℕ × ℕ` with `max x y ≥ 10`, `A392181` coincides identically with the
optimal checkerboard `(x + y) % 2 == 0`. -/
theorem fq_knight_self_healing (x y : Nat) (h : max x y ≥ 10) :
    fqLfmis (fqLeaperAdj 2 1) (x, y) = ((x + y) % 2 == 0) := by
  rw [fq_knight_eq_lfmis, fqKnightPred_eq_checkerboard (x, y) h]

-- Exact shell & box counts for A392181!
def fqCountSeg (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => fqCountSeg f n + (if f n then 1 else 0)

def fqKnightShellCount (k : Nat) : Nat :=
  if k = 0 then 1
  else fqCountSeg (fun y => fqKnightPred (k, y)) (k + 1) +
       fqCountSeg (fun x => fqKnightPred (x, k)) k

def fqKnightBoxCount : Nat → Nat
  | 0 => 1
  | k + 1 => fqKnightBoxCount k + fqKnightShellCount (k + 1)

private theorem fqCountSeg_congr (f g : Nat → Bool) (n : Nat)
    (h : ∀ i < n, f i = g i) : fqCountSeg f n = fqCountSeg g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fqCountSeg
    rw [ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

private theorem fqCountSeg_parity (c : Nat) (n : Nat) :
    fqCountSeg (fun i => (c + i) % 2 == 0) n =
    if c % 2 = 0 then (n + 1) / 2 else n / 2 := by
  induction n with
  | zero => simp [fqCountSeg]
  | succ n ih =>
    unfold fqCountSeg
    rw [ih]
    by_cases hc : c % 2 = 0 <;> by_cases hn : n % 2 = 0
    · rw [if_pos hc, if_pos hc]; have : ((c + n) % 2 == 0) = true := by simp; omega
      rw [this]; simp; omega
    · rw [if_pos hc, if_pos hc]; have : ((c + n) % 2 == 0) = false := by simp; omega
      rw [this]; simp; omega
    · rw [if_neg hc, if_neg hc]; have : ((c + n) % 2 == 0) = false := by simp; omega
      rw [this]; simp; omega
    · rw [if_neg hc, if_neg hc]; have : ((c + n) % 2 == 0) = true := by simp; omega
      rw [this]; simp; omega

/-- **Theorem 3C (Exact Shell Count of A392181 for All `k ≥ 10`):** -/
theorem fq_knight_shell_count (k : Nat) (hk : k ≥ 10) :
    fqKnightShellCount k = if k % 2 = 0 then k + 1 else k := by
  unfold fqKnightShellCount
  rw [if_neg (by omega)]
  have h1 : fqCountSeg (fun y => fqKnightPred (k, y)) (k + 1) =
            fqCountSeg (fun y => (k + y) % 2 == 0) (k + 1) := by
    apply fqCountSeg_congr; intro y hy
    exact fqKnightPred_eq_checkerboard (k, y) (by simp only [fqShell]; omega)
  have h2 : fqCountSeg (fun x => fqKnightPred (x, k)) k =
            fqCountSeg (fun x => (k + x) % 2 == 0) k := by
    apply fqCountSeg_congr; intro x hx
    rw [fqKnightPred_eq_checkerboard (x, k) (by simp only [fqShell]; omega)]
    have : x + k = k + x := Nat.add_comm x k; rw [this]
  rw [h1, h2, fqCountSeg_parity, fqCountSeg_parity]
  by_cases he : k % 2 = 0
  · rw [if_pos he, if_pos he, if_pos he]; omega
  · rw [if_neg he, if_neg he, if_neg he]; omega

/-- **Theorem 3D (Exact Box Count & Asymptotic Density `1/2` of A392181 for All `k ≥ 9`):**
For every `k ≥ 9`, `2 * fqKnightBoxCount k + 20 = (k + 1)^2 + (k + 1) % 2`,
proving exact asymptotic density `1/2` (zero asymptotic jamming loss — contrasting sharply
with the full-plane density `1/3` of `A308885`!). -/
theorem fq_knight_box_count_exact (k : Nat) (hk : k ≥ 9) :
    2 * fqKnightBoxCount k + 20 = (k + 1) * (k + 1) + (k + 1) % 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk9 : k = 8
    · subst hk9; decide
    · unfold fqKnightBoxCount
      rw [fq_knight_shell_count (k + 1) (by omega)]
      have hih := ih (by omega)
      have hsq := fq_sq_succ (k + 1)
      by_cases he : (k + 1) % 2 = 0
      · rw [if_pos he]; omega
      · rw [if_neg he]; omega

end Stendhal
