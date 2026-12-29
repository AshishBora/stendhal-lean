/-
Stendhal.Spiral

Exact OEIS counterclockwise square spiral indexing (A274641 / A308884 / A308885 / A392177)
on `ℤ × ℤ`, starting at `(0, 0) ↦ 0`, `(1, 0) ↦ 1`, `(1, 1) ↦ 2`, `(0, 1) ↦ 3`, `(-1, 1) ↦ 4`, ...

Zero external dependencies (Lean 4 v4.23.0 standard library only).
-/

namespace Stendhal

/-- The L∞ shell index `max(|x|, |y|)` of a lattice point `(x, y) ∈ ℤ × ℤ`. -/
def shell (p : Int × Int) : Nat :=
  max p.1.natAbs p.2.natAbs

/-- Closed-form OEIS counterclockwise square spiral index `spiralIdx : ℤ × ℤ → ℕ`. -/
def spiralIdx (p : Int × Int) : Nat :=
  let x := p.1
  let y := p.2
  let k := shell p
  if k = 0 then 0
  else if x = (k : Int) ∧ y > -(k : Int) then
    (2 * k - 1) * (2 * k - 1) + (y + (k : Int) - 1).toNat
  else if y = (k : Int) then
    4 * k * k - 2 * k + ((k : Int) - x).toNat
  else if x = -(k : Int) then
    4 * k * k + ((k : Int) - y).toNat
  else
    4 * k * k + 2 * k + (x + (k : Int)).toNat

/-- Helper: find the shell `k` containing spiral index `n`, i.e. smallest `k` with `n < (2k+1)^2`. -/
def findShell (n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    let k := findShell n fuel
    if n < (2 * k + 1) * (2 * k + 1) then k else k + 1

def shellOfIdx (n : Nat) : Nat := findShell n n

/-- Closed-form inverse `spiralCoord : ℕ → ℤ × ℤ` of `spiralIdx`. -/
def spiralCoord (n : Nat) : Int × Int :=
  if n = 0 then (0, 0)
  else
    let k := shellOfIdx n
    let start := (2 * k - 1) * (2 * k - 1)
    let off := n - start
    if off < 2 * k then
      ((k : Int), (off : Int) - (k : Int) + 1)
    else if off < 4 * k then
      ((k : Int) - ((off - 2 * k + 1 : Nat) : Int), (k : Int))
    else if off < 6 * k then
      (-(k : Int), (k : Int) - ((off - 4 * k + 1 : Nat) : Int))
    else
      (((off - 6 * k + 1 : Nat) : Int) - (k : Int), -(k : Int))

-- Elementary quadratic identities in Nat (zero Mathlib)
theorem four_mul_sq (k : Nat) : 4 * k * k = (2 * k) * (2 * k) := by
  have h1 : 4 * k = 2 * (2 * k) := by omega
  rw [h1, Nat.mul_assoc, Nat.mul_comm (2 * k) k, ← Nat.mul_assoc, Nat.mul_comm (2 * k) (2 * k)]

theorem sq_two_k_minus_one (k : Nat) (hk : k ≥ 1) :
    (2 * k - 1) * (2 * k - 1) + 4 * k = 4 * k * k + 1 := by
  rw [four_mul_sq]
  have h1 : 2 * k = (2 * k - 1) + 1 := by omega
  have h2 : (2 * k) * (2 * k) = ((2 * k - 1) + 1) * ((2 * k - 1) + 1) := by rw [← h1]
  rw [h2, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem sq_two_k_plus_one (k : Nat) :
    (2 * k + 1) * (2 * k + 1) = 4 * k * k + 4 * k + 1 := by
  rw [four_mul_sq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem sq_two_k_ge (k : Nat) (hk : k ≥ 1) : 4 * k * k ≥ 4 * k := by
  have : 4 * k * 1 ≤ 4 * k * k := Nat.mul_le_mul_left (4 * k) hk
  omega

theorem shell_zero_iff (p : Int × Int) : shell p = 0 ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  simp only [shell, Prod.mk.injEq]
  omega

/-- Edge characterization lemma for `spiralIdx` on shell `k ≥ 1`. -/
theorem spiralIdx_east {x y : Int} {k : Nat} (hk : shell (x, y) = k) (hk1 : k ≥ 1)
    (h1 : x = (k : Int) ∧ y > -(k : Int)) :
    spiralIdx (x, y) = (2 * k - 1) * (2 * k - 1) + (y + (k : Int) - 1).toNat := by
  unfold spiralIdx; dsimp only; rw [hk]
  rw [if_neg (by omega), if_pos h1]

theorem spiralIdx_north {x y : Int} {k : Nat} (hk : shell (x, y) = k) (hk1 : k ≥ 1)
    (h1 : ¬(x = (k : Int) ∧ y > -(k : Int))) (h2 : y = (k : Int)) :
    spiralIdx (x, y) = 4 * k * k - 2 * k + ((k : Int) - x).toNat := by
  unfold spiralIdx; dsimp only; rw [hk]
  rw [if_neg (by omega), if_neg h1, if_pos h2]

theorem spiralIdx_west {x y : Int} {k : Nat} (hk : shell (x, y) = k) (hk1 : k ≥ 1)
    (h1 : ¬(x = (k : Int) ∧ y > -(k : Int))) (h2 : y ≠ (k : Int)) (h3 : x = -(k : Int)) :
    spiralIdx (x, y) = 4 * k * k + ((k : Int) - y).toNat := by
  unfold spiralIdx; dsimp only; rw [hk]
  rw [if_neg (by omega), if_neg h1, if_neg h2, if_pos h3]

theorem spiralIdx_south {x y : Int} {k : Nat} (hk : shell (x, y) = k) (hk1 : k ≥ 1)
    (h1 : ¬(x = (k : Int) ∧ y > -(k : Int))) (h2 : y ≠ (k : Int)) (h3 : x ≠ -(k : Int)) :
    spiralIdx (x, y) = 4 * k * k + 2 * k + (x + (k : Int)).toNat := by
  unfold spiralIdx; dsimp only; rw [hk]
  rw [if_neg (by omega), if_neg h1, if_neg h2, if_neg h3]

theorem spiralIdx_bounds (p : Int × Int) (hk : shell p ≥ 1) :
    (2 * shell p - 1) * (2 * shell p - 1) ≤ spiralIdx p ∧
    spiralIdx p < (2 * shell p + 1) * (2 * shell p + 1) := by
  rcases p with ⟨x, y⟩
  generalize hkeq : shell (x, y) = k at hk ⊢
  have hx_le : -(k : Int) ≤ x ∧ x ≤ (k : Int) := by
    have : max x.natAbs y.natAbs = k := hkeq; omega
  have hy_le : -(k : Int) ≤ y ∧ y ≤ (k : Int) := by
    have : max x.natAbs y.natAbs = k := hkeq; omega
  have hside : x = (k : Int) ∨ x = -(k : Int) ∨ y = (k : Int) ∨ y = -(k : Int) := by
    have : max x.natAbs y.natAbs = k := hkeq; omega
  have hsq1 := sq_two_k_minus_one k hk
  have hsq2 := sq_two_k_plus_one k
  have hge := sq_two_k_ge k hk
  by_cases h1 : x = (k : Int) ∧ y > -(k : Int)
  · rw [spiralIdx_east hkeq hk h1]; omega
  · by_cases h2 : y = (k : Int)
    · rw [spiralIdx_north hkeq hk h1 h2]; omega
    · by_cases h3 : x = -(k : Int)
      · rw [spiralIdx_west hkeq hk h1 h2 h3]; omega
      · rw [spiralIdx_south hkeq hk h1 h2 h3]; omega

/-- Strictly smaller L∞ shell implies strictly smaller spiral index. -/
theorem spiralIdx_lt_of_shell_lt (u v : Int × Int) (h : shell u < shell v) :
    spiralIdx u < spiralIdx v := by
  by_cases hu : shell u = 0
  · have hu0 : u = (0, 0) := (shell_zero_iff u).mp hu
    subst hu0
    have hv1 : shell v ≥ 1 := by omega
    have hb := (spiralIdx_bounds v hv1).1
    have hpos : (2 * shell v - 1) * (2 * shell v - 1) ≥ 1 := by
      have : 2 * shell v - 1 ≥ 1 := by omega
      exact Nat.mul_le_mul this this
    have h0 : spiralIdx (0, 0) = 0 := rfl
    omega
  · have hu1 : shell u ≥ 1 := by omega
    have hv1 : shell v ≥ 1 := by omega
    have hbu := (spiralIdx_bounds u hu1).2
    have hbv := (spiralIdx_bounds v hv1).1
    have hle : 2 * shell u + 1 ≤ 2 * shell v - 1 := by omega
    have hmul : (2 * shell u + 1) * (2 * shell u + 1) ≤ (2 * shell v - 1) * (2 * shell v - 1) :=
      Nat.mul_le_mul hle hle
    omega

/-- Injectivity of `spiralIdx` on `ℤ × ℤ`. -/
theorem spiralIdx_injective (u v : Int × Int) (h : spiralIdx u = spiralIdx v) : u = v := by
  have hsh : shell u = shell v := by
    by_cases hlt : shell u < shell v
    · exfalso; exact Nat.ne_of_lt (spiralIdx_lt_of_shell_lt u v hlt) h
    · by_cases hgt : shell v < shell u
      · exfalso; exact Nat.ne_of_gt (spiralIdx_lt_of_shell_lt v u hgt) h
      · omega
  by_cases hk : shell u = 0
  · have hu0 := (shell_zero_iff u).mp hk
    have hv0 := (shell_zero_iff v).mp (hsh ▸ hk)
    rw [hu0, hv0]
  · rcases u with ⟨ux, uy⟩
    rcases v with ⟨vx, vy⟩
    generalize hkeq : shell (ux, uy) = k at hsh hk
    have hvkeq : shell (vx, vy) = k := hsh.symm
    have hk1 : k ≥ 1 := by omega
    have hux : -(k : Int) ≤ ux ∧ ux ≤ (k : Int) := by
      have : max ux.natAbs uy.natAbs = k := hkeq; omega
    have huy : -(k : Int) ≤ uy ∧ uy ≤ (k : Int) := by
      have : max ux.natAbs uy.natAbs = k := hkeq; omega
    have hvx : -(k : Int) ≤ vx ∧ vx ≤ (k : Int) := by
      have : max vx.natAbs vy.natAbs = k := hvkeq; omega
    have hvy : -(k : Int) ≤ vy ∧ vy ≤ (k : Int) := by
      have : max vx.natAbs vy.natAbs = k := hvkeq; omega
    have huside : ux = (k : Int) ∨ ux = -(k : Int) ∨ uy = (k : Int) ∨ uy = -(k : Int) := by
      have : max ux.natAbs uy.natAbs = k := hkeq; omega
    have hvside : vx = (k : Int) ∨ vx = -(k : Int) ∨ vy = (k : Int) ∨ vy = -(k : Int) := by
      have : max vx.natAbs vy.natAbs = k := hvkeq; omega
    have hsq1 := sq_two_k_minus_one k hk1
    have hge := sq_two_k_ge k hk1
    by_cases hu1 : ux = (k : Int) ∧ uy > -(k : Int)
    · rw [spiralIdx_east hkeq hk1 hu1] at h
      by_cases hv1 : vx = (k : Int) ∧ vy > -(k : Int)
      · rw [spiralIdx_east hvkeq hk1 hv1] at h; exact Prod.ext (by omega) (by omega)
      · by_cases hv2 : vy = (k : Int)
        · rw [spiralIdx_north hvkeq hk1 hv1 hv2] at h; omega
        · by_cases hv3 : vx = -(k : Int)
          · rw [spiralIdx_west hvkeq hk1 hv1 hv2 hv3] at h; omega
          · rw [spiralIdx_south hvkeq hk1 hv1 hv2 hv3] at h; omega
    · by_cases hu2 : uy = (k : Int)
      · rw [spiralIdx_north hkeq hk1 hu1 hu2] at h
        by_cases hv1 : vx = (k : Int) ∧ vy > -(k : Int)
        · rw [spiralIdx_east hvkeq hk1 hv1] at h; omega
        · by_cases hv2 : vy = (k : Int)
          · rw [spiralIdx_north hvkeq hk1 hv1 hv2] at h; exact Prod.ext (by omega) (by omega)
          · by_cases hv3 : vx = -(k : Int)
            · rw [spiralIdx_west hvkeq hk1 hv1 hv2 hv3] at h; omega
            · rw [spiralIdx_south hvkeq hk1 hv1 hv2 hv3] at h; omega
      · by_cases hu3 : ux = -(k : Int)
        · rw [spiralIdx_west hkeq hk1 hu1 hu2 hu3] at h
          by_cases hv1 : vx = (k : Int) ∧ vy > -(k : Int)
          · rw [spiralIdx_east hvkeq hk1 hv1] at h; omega
          · by_cases hv2 : vy = (k : Int)
            · rw [spiralIdx_north hvkeq hk1 hv1 hv2] at h; omega
            · by_cases hv3 : vx = -(k : Int)
              · rw [spiralIdx_west hvkeq hk1 hv1 hv2 hv3] at h; exact Prod.ext (by omega) (by omega)
              · rw [spiralIdx_south hvkeq hk1 hv1 hv2 hv3] at h; omega
        · rw [spiralIdx_south hkeq hk1 hu1 hu2 hu3] at h
          by_cases hv1 : vx = (k : Int) ∧ vy > -(k : Int)
          · rw [spiralIdx_east hvkeq hk1 hv1] at h; omega
          · by_cases hv2 : vy = (k : Int)
            · rw [spiralIdx_north hvkeq hk1 hv1 hv2] at h; omega
            · by_cases hv3 : vx = -(k : Int)
              · rw [spiralIdx_west hvkeq hk1 hv1 hv2 hv3] at h; omega
              · rw [spiralIdx_south hvkeq hk1 hv1 hv2 hv3] at h; exact Prod.ext (by omega) (by omega)

theorem findShell_spec (n fuel : Nat) :
    (findShell n fuel = 0 ∨ (2 * findShell n fuel - 1) * (2 * findShell n fuel - 1) ≤ n) ∧
    (findShell n fuel = fuel ∨ n < (2 * findShell n fuel + 1) * (2 * findShell n fuel + 1)) := by
  induction fuel with
  | zero => exact ⟨Or.inl rfl, Or.inl rfl⟩
  | succ f ih =>
    unfold findShell
    dsimp only
    by_cases hlt : n < (2 * findShell n f + 1) * (2 * findShell n f + 1)
    · rw [if_pos hlt]
      exact ⟨ih.1, Or.inr hlt⟩
    · rw [if_neg hlt]
      have hge : (2 * (findShell n f + 1) - 1) * (2 * (findShell n f + 1) - 1) ≤ n := by
        have heq : 2 * (findShell n f + 1) - 1 = 2 * findShell n f + 1 := by omega
        rw [heq]; omega
      have hcur : findShell n f = f := by
        rcases ih.2 with h1 | h2
        · exact h1
        · exact absurd h2 hlt
      exact ⟨Or.inr hge, Or.inl (by omega)⟩

theorem shellOfIdx_spec (n : Nat) (hn : n ≥ 1) :
    shellOfIdx n ≥ 1 ∧
    (2 * shellOfIdx n - 1) * (2 * shellOfIdx n - 1) ≤ n ∧
    n < (2 * shellOfIdx n + 1) * (2 * shellOfIdx n + 1) := by
  have hspec := findShell_spec n n
  have hlt_n : n < (2 * n + 1) * (2 * n + 1) := by
    have hsq := sq_two_k_plus_one n
    omega
  have hhi : n < (2 * shellOfIdx n + 1) * (2 * shellOfIdx n + 1) := by
    rcases hspec.2 with h1 | h2
    · unfold shellOfIdx; rw [h1]; exact hlt_n
    · exact h2
  have hk1 : shellOfIdx n ≥ 1 := by
    by_cases hz : shellOfIdx n = 0
    · rw [hz] at hhi; omega
    · omega
  have hlo : (2 * shellOfIdx n - 1) * (2 * shellOfIdx n - 1) ≤ n := by
    rcases hspec.1 with h1 | h2
    · exfalso; unfold shellOfIdx at hk1; omega
    · exact h2
  exact ⟨hk1, hlo, hhi⟩

/-- `spiralIdx (spiralCoord n) = n` for all `n : ℕ`. -/
theorem spiralIdx_spiralCoord (n : Nat) : spiralIdx (spiralCoord n) = n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have hn1 : n ≥ 1 := by omega
    obtain ⟨hk1, hlo, hhi⟩ := shellOfIdx_spec n hn1
    unfold spiralCoord
    rw [if_neg hn]
    dsimp only
    generalize hkeq : shellOfIdx n = k at hk1 hlo hhi ⊢
    have hsq1 := sq_two_k_minus_one k hk1
    have hsq2 := sq_two_k_plus_one k
    have hge := sq_two_k_ge k hk1
    have hoff_lt : n - (2 * k - 1) * (2 * k - 1) < 8 * k := by omega
    by_cases h1 : n - (2 * k - 1) * (2 * k - 1) < 2 * k
    · rw [if_pos h1]
      have hsh : shell ((k : Int), ((n - (2 * k - 1) * (2 * k - 1) : Nat) : Int) - (k : Int) + 1) = k := by
        simp only [shell]; omega
      rw [spiralIdx_east hsh hk1 ⟨rfl, by omega⟩]
      omega
    · rw [if_neg h1]
      by_cases h2 : n - (2 * k - 1) * (2 * k - 1) < 4 * k
      · rw [if_pos h2]
        have hsh : shell ((k : Int) - ((n - (2 * k - 1) * (2 * k - 1) - 2 * k + 1 : Nat) : Int), (k : Int)) = k := by
          simp only [shell]; omega
        rw [spiralIdx_north hsh hk1 (by omega) rfl]
        omega
      · rw [if_neg h2]
        by_cases h3 : n - (2 * k - 1) * (2 * k - 1) < 6 * k
        · rw [if_pos h3]
          have hsh : shell (-(k : Int), (k : Int) - ((n - (2 * k - 1) * (2 * k - 1) - 4 * k + 1 : Nat) : Int)) = k := by
            simp only [shell]; omega
          rw [spiralIdx_west hsh hk1 (by omega) (by omega) rfl]
          omega
        · rw [if_neg h3]
          have hsh : shell (((n - (2 * k - 1) * (2 * k - 1) - 6 * k + 1 : Nat) : Int) - (k : Int), -(k : Int)) = k := by
            simp only [shell]; omega
          rw [spiralIdx_south hsh hk1 (by omega) (by omega) (by omega)]
          omega

theorem spiralCoord_spiralIdx (p : Int × Int) : spiralCoord (spiralIdx p) = p :=
  spiralIdx_injective _ _ (spiralIdx_spiralCoord (spiralIdx p))

end Stendhal
