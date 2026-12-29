import Stendhal.Spiral
import Stendhal.LFMIS
import Stendhal.MultiPlayer
import Stendhal.FirstQuadrant

/-
Stendhal.TrappedLeaper

Exact classification of greedy "Trapped Leaper" walks (OEIS `A316667`, `A323469`, `A323749`,
`A323750` and first-quadrant analogues) on `ℤ × ℤ` and `ℕ × ℕ`:

1. Universal Dilation Invariance on `ℤ × ℤ` (`spiralIdx_scale_lt`, `z2_infiniteWalk_scale`,
   `z2_finiteWalk_scale`): `spiralIdx` is strictly order-preserving under every positive
   dilation `u ↦ c • u` (`c ≥ 1`), so the `(c*a, c*b)`-leaper walk is identically `c` times
   the `(a, b)`-leaper walk.
2. Universal Orthogonal `(a, 0)` Escape (`z2_orth_escape`, `fq_orth_escape_odd`,
   `fq_orth_escape_even`): for EVERY `a ≥ 1`, the `(a, 0)`-leaper escapes to infinity on
   BOTH `ℤ × ℤ` (`a • spiralCoord t`) and `ℕ × ℕ` (`a • fqCoord t` for odd `a`,
   `a • swap (fqCoord t)` for even `a`).
3. Sharp Geometry-Induced Escape-to-Trap Transition for ALL Diagonal `(a, a)`-Leapers (`a ≥ 1`):
   - On `ℤ × ℤ` (`z2_fers_eq_diamond`, `z2_diag_escape`): EVERY `(a, a)`-leaper escapes to
     infinity along the exact scaled clockwise `L₁`-diamond spiral `a • diamondCoord t`,
     bijecting onto the entire even-parity sublattice of `(aℤ)²` with zero gaps.
   - On `ℕ × ℕ` (`fq_diag_trapped_odd`, `fq_diag_trapped_even`): EVERY `(a, a)`-leaper is
     instantly trapped — at exact step `6` on `(2a, 0)` (1-indexed square `(2a + 1)²`) for
     odd `a ≥ 1`, and at exact step `8` on `(0, 4a)` (1-indexed square `16a² + 1`) for
     even `a ≥ 2`.
4. Pure-Kernel Binary-Tree Certificate Verifier (`BinTree`, `verifyZ2Trapped_sound`,
   `verifyFqTrapped_sound`): sound `O(N log M)` reflection verifier (zero `native_decide`,
   standard axioms only) used in `Stendhal.TrappedCerts` to certify OEIS `A316667`
   (step `2015`, 1-indexed square `2084`) and first-quadrant skew-leaper traps.
-/

namespace Stendhal

-- ============================================================================
-- 1. General Greedy Walk Specification & Uniqueness
-- ============================================================================

/-- An infinite greedy walk starting at `v0` along ordering `idx` with adjacency `Adj`. -/
structure IsInfiniteGreedyWalk {V : Type} (Adj : V → V → Prop) (idx : V → Nat) (v0 : V)
    (w : Nat → V) : Prop where
  start : w 0 = v0
  step : ∀ t : Nat, Adj (w t) (w (t + 1))
  inj : ∀ i j : Nat, w i = w j → i = j
  minimal : ∀ (t : Nat) (v : V), Adj (w t) v → idx v < idx (w (t + 1)) → ∃ j ≤ t, w j = v

/-- A finite greedy walk that halts (becomes trapped) at step `N`. -/
structure IsFiniteTrappedWalk {V : Type} (Adj : V → V → Prop) (idx : V → Nat) (v0 : V)
    (N : Nat) (w : Nat → V) : Prop where
  start : w 0 = v0
  step : ∀ t : Nat, t < N → Adj (w t) (w (t + 1))
  inj : ∀ i j : Nat, i ≤ N → j ≤ N → w i = w j → i = j
  minimal : ∀ (t : Nat) (v : V), t < N → Adj (w t) v → idx v < idx (w (t + 1)) → ∃ j ≤ t, w j = v
  trapped : ∀ v : V, Adj (w N) v → ∃ j ≤ N, w j = v

/-- Uniqueness of infinite greedy walks when `idx` is injective. -/
theorem infiniteWalk_unique {V : Type} {Adj : V → V → Prop} {idx : V → Nat} {v0 : V}
    (hidx : ∀ u v : V, idx u = idx v → u = v)
    {w1 w2 : Nat → V}
    (h1 : IsInfiniteGreedyWalk Adj idx v0 w1)
    (h2 : IsInfiniteGreedyWalk Adj idx v0 w2) :
    ∀ t : Nat, w1 t = w2 t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => rw [h1.start, h2.start]
    | succ s =>
      have heq_s : w1 s = w2 s := ih s (Nat.lt_succ_self s)
      have hadj1 : Adj (w2 s) (w1 (s + 1)) := heq_s ▸ h1.step s
      have hadj2 : Adj (w1 s) (w2 (s + 1)) := heq_s.symm ▸ h2.step s
      apply hidx
      by_cases hlt1 : idx (w1 (s + 1)) < idx (w2 (s + 1))
      · exfalso
        obtain ⟨j, hj, hwj⟩ := h2.minimal s (w1 (s + 1)) hadj1 hlt1
        have h1j : w1 j = w2 j := ih j (by omega)
        have hjeq := h1.inj j (s + 1) (h1j.trans hwj)
        omega
      · by_cases hlt2 : idx (w2 (s + 1)) < idx (w1 (s + 1))
        · exfalso
          obtain ⟨j, hj, hwj⟩ := h1.minimal s (w2 (s + 1)) hadj2 hlt2
          have h2j : w1 j = w2 j := ih j (by omega)
          have hjeq := h2.inj j (s + 1) (h2j.symm.trans hwj)
          omega
        · omega

/-- Exclusivity: a system cannot admit both an infinite greedy walk and a finite trapped walk. -/
theorem not_both_infinite_and_finite {V : Type} {Adj : V → V → Prop} {idx : V → Nat} {v0 : V}
    (hidx : ∀ u v : V, idx u = idx v → u = v)
    {N : Nat} {wInf wFin : Nat → V}
    (hInf : IsInfiniteGreedyWalk Adj idx v0 wInf)
    (hFin : IsFiniteTrappedWalk Adj idx v0 N wFin) : False := by
  have hagree : ∀ t ≤ N, wInf t = wFin t := by
    intro t ht
    induction t using Nat.strongRecOn with
    | ind t ih =>
      cases t with
      | zero => rw [hInf.start, hFin.start]
      | succ s =>
        have heq_s : wInf s = wFin s := ih s (Nat.lt_succ_self s) (by omega)
        have hadj1 : Adj (wFin s) (wInf (s + 1)) := heq_s ▸ hInf.step s
        have hadj2 : Adj (wInf s) (wFin (s + 1)) := heq_s.symm ▸ hFin.step s (by omega)
        apply hidx
        by_cases hlt1 : idx (wInf (s + 1)) < idx (wFin (s + 1))
        · exfalso
          obtain ⟨j, hj, hwj⟩ := hFin.minimal s (wInf (s + 1)) (by omega) hadj1 hlt1
          have h1j : wInf j = wFin j := ih j (by omega) (by omega)
          have hjeq := hInf.inj j (s + 1) (h1j.trans hwj)
          omega
        · by_cases hlt2 : idx (wFin (s + 1)) < idx (wInf (s + 1))
          · exfalso
            obtain ⟨j, hj, hwj⟩ := hInf.minimal s (wFin (s + 1)) hadj2 hlt2
            have h2j : wInf j = wFin j := ih j (by omega) (by omega)
            have hjeq := hFin.inj j (s + 1) (by omega) ht (h2j.symm.trans hwj)
            omega
          · omega
  have hN : wInf N = wFin N := hagree N (Nat.le_refl N)
  have hadj : Adj (wFin N) (wInf (N + 1)) := hN ▸ hInf.step N
  obtain ⟨j, hj, hwj⟩ := hFin.trapped (wInf (N + 1)) hadj
  have hjeq := hInf.inj j (N + 1) ((hagree j hj).trans hwj)
  omega

-- ============================================================================
-- 2. Theorem 1: Universal Dilation Invariance on ℤ × ℤ
-- ============================================================================

/-- Positive integer dilation `(x, y) ↦ (c * x, c * y)` on `ℤ × ℤ`. -/
def scalePt (c : Nat) (p : Int × Int) : Int × Int :=
  ((c : Int) * p.1, (c : Int) * p.2)

theorem scalePt_inj (c : Nat) (hc : c ≥ 1) (u v : Int × Int)
    (h : scalePt c u = scalePt c v) : u = v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  unfold scalePt at h
  simp only [Prod.mk.injEq] at h
  have hc0 : (c : Int) ≠ 0 := by omega
  exact Prod.ext (Int.eq_of_mul_eq_mul_left hc0 h.1) (Int.eq_of_mul_eq_mul_left hc0 h.2)

theorem shell_scalePt (c : Nat) (p : Int × Int) : shell (scalePt c p) = c * shell p := by
  rcases p with ⟨x, y⟩
  unfold shell scalePt
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  rw [Nat.mul_max_mul_left]

private theorem int_mul_lt_mul_left_iff (c : Nat) (hc : c ≥ 1) (a b : Int) :
    (c : Int) * a < (c : Int) * b ↔ a < b := by
  constructor
  · intro h
    by_cases hle : b ≤ a
    · exfalso
      have : (c : Int) * b ≤ (c : Int) * a := Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    · omega
  · intro h
    have : (c : Int) * (b - a) ≥ 1 := by
      have h1 : b - a ≥ 1 := by omega
      have h2 : (c : Int) * 1 ≤ (c : Int) * (b - a) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      omega
    rw [Int.mul_sub] at this; omega

private theorem int_mul_eq_mul_left_iff (c : Nat) (hc : c ≥ 1) (a b : Int) :
    (c : Int) * a = (c : Int) * b ↔ a = b := by
  constructor
  · exact Int.eq_of_mul_eq_mul_left (by omega)
  · intro h; rw [h]

/-- `spiralIdx` is strictly order-preserving under every positive integer dilation `u ↦ c • u`. -/
theorem spiralIdx_scale_lt (c : Nat) (hc : c ≥ 1) (u v : Int × Int) :
    spiralIdx (scalePt c u) < spiralIdx (scalePt c v) ↔ spiralIdx u < spiralIdx v := by
  have hlt_sh : ∀ a b : Int × Int, shell a < shell b → spiralIdx a < spiralIdx b :=
    fun a b h => spiralIdx_lt_of_shell_lt a b h
  by_cases h1 : shell u < shell v
  · have hs : shell (scalePt c u) < shell (scalePt c v) := by
      rw [shell_scalePt, shell_scalePt]; exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
    exact ⟨fun _ => hlt_sh u v h1, fun _ => hlt_sh _ _ hs⟩
  · by_cases h2 : shell v < shell u
    · have hs : shell (scalePt c v) < shell (scalePt c u) := by
        rw [shell_scalePt, shell_scalePt]; exact Nat.mul_lt_mul_of_pos_left h2 (by omega)
      have hnu : ¬(spiralIdx u < spiralIdx v) := Nat.not_lt_of_ge (Nat.le_of_lt (hlt_sh v u h2))
      have hns : ¬(spiralIdx (scalePt c u) < spiralIdx (scalePt c v)) :=
        Nat.not_lt_of_ge (Nat.le_of_lt (hlt_sh _ _ hs))
      exact ⟨fun h => absurd h hns, fun h => absurd h hnu⟩
    · have hsh : shell u = shell v := by omega
      rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
      generalize hkeq : shell (ux, uy) = k at hsh h1 h2 ⊢
      have hvkeq : shell (vx, vy) = k := hsh.symm
      by_cases hk0 : k = 0
      · subst hk0
        have hu0 : (ux, uy) = (0, 0) := (shell_zero_iff _).mp hkeq
        have hv0 : (vx, vy) = (0, 0) := (shell_zero_iff _).mp hvkeq
        rw [hu0, hv0]; simp
      · have hk1 : k ≥ 1 := by omega
        have hck1 : c * k ≥ 1 := by
          have : 1 * 1 ≤ c * k := Nat.mul_le_mul hc hk1; omega
        have hck0 : c * k ≠ 0 := Nat.ne_of_gt hck1
        have hux : -(k : Int) ≤ ux ∧ ux ≤ (k : Int) := by have : max ux.natAbs uy.natAbs = k := hkeq; omega
        have huy : -(k : Int) ≤ uy ∧ uy ≤ (k : Int) := by have : max ux.natAbs uy.natAbs = k := hkeq; omega
        have hvx : -(k : Int) ≤ vx ∧ vx ≤ (k : Int) := by have : max vx.natAbs vy.natAbs = k := hvkeq; omega
        have hvy : -(k : Int) ≤ vy ∧ vy ≤ (k : Int) := by have : max vx.natAbs vy.natAbs = k := hvkeq; omega
        have hsu : shell (scalePt c (ux, uy)) = c * k := by rw [shell_scalePt, hkeq]
        have hsv : shell (scalePt c (vx, vy)) = c * k := by rw [shell_scalePt, hvkeq]
        have hsq := sq_two_k_minus_one k hk1
        have hsqc := sq_two_k_minus_one (c * k) hck1
        have hge := sq_two_k_ge k hk1
        have hgec := sq_two_k_ge (c * k) hck1
        have hck_cast : ((c * k : Nat) : Int) = (c : Int) * (k : Int) := Int.natCast_mul c k
        have hce : ∀ x : Int, (c : Int) * x = ((c * k : Nat) : Int) ↔ x = (k : Int) := by
          intro x; rw [hck_cast]; exact int_mul_eq_mul_left_iff c hc x k
        have hcw : ∀ x : Int, (c : Int) * x = -((c * k : Nat) : Int) ↔ x = -(k : Int) := by
          intro x; rw [hck_cast, ← Int.mul_neg]; exact int_mul_eq_mul_left_iff c hc x (-k)
        have hcgt : ∀ y : Int, (c : Int) * y > -((c * k : Nat) : Int) ↔ y > -(k : Int) := by
          intro y; rw [hck_cast, ← Int.mul_neg]; exact int_mul_lt_mul_left_iff c hc (-k) y
        unfold spiralIdx scalePt; dsimp only
        rw [hkeq, hvkeq]
        have hsu' : shell ((c : Int) * ux, (c : Int) * uy) = c * k := hsu
        have hsv' : shell ((c : Int) * vx, (c : Int) * vy) = c * k := hsv
        rw [hsu', hsv', if_neg hck0, if_neg hck0, if_neg hk0, if_neg hk0]
        have hu1 : ((c : Int) * ux = ((c * k : Nat) : Int) ∧ (c : Int) * uy > -((c * k : Nat) : Int)) ↔
                   (ux = (k : Int) ∧ uy > -(k : Int)) := ⟨fun ⟨a, b⟩ => ⟨(hce ux).mp a, (hcgt uy).mp b⟩,
                     fun ⟨a, b⟩ => ⟨(hce ux).mpr a, (hcgt uy).mpr b⟩⟩
        have hv1 : ((c : Int) * vx = ((c * k : Nat) : Int) ∧ (c : Int) * vy > -((c * k : Nat) : Int)) ↔
                   (vx = (k : Int) ∧ vy > -(k : Int)) := ⟨fun ⟨a, b⟩ => ⟨(hce vx).mp a, (hcgt vy).mp b⟩,
                     fun ⟨a, b⟩ => ⟨(hce vx).mpr a, (hcgt vy).mpr b⟩⟩
        have hu2 : ((c : Int) * uy = ((c * k : Nat) : Int)) ↔ (uy = (k : Int)) := hce uy
        have hv2 : ((c : Int) * vy = ((c * k : Nat) : Int)) ↔ (vy = (k : Int)) := hce vy
        have hu3 : ((c : Int) * ux = -((c * k : Nat) : Int)) ↔ (ux = -(k : Int)) := hcw ux
        have hv3 : ((c : Int) * vx = -((c * k : Nat) : Int)) ↔ (vx = -(k : Int)) := hcw vx
        have hmul_toNat : ∀ z : Int, 0 ≤ z → ((c : Int) * z).toNat = c * z.toNat := by
          intro z hz
          have : (c : Int) * z = ((c * z.toNat : Nat) : Int) := by
            rw [Int.natCast_mul, Int.toNat_of_nonneg hz]
          rw [this, Int.toNat_natCast]
        have hnat_lt : ∀ a b : Nat, c * a < c * b ↔ a < b := fun a b =>
          ⟨fun h => Nat.lt_of_mul_lt_mul_left h, fun h => Nat.mul_lt_mul_of_pos_left h (by omega)⟩
        by_cases e1u : ux = (k : Int) ∧ uy > -(k : Int) <;>
        by_cases e1v : vx = (k : Int) ∧ vy > -(k : Int)
        · rw [if_pos (hu1.mpr e1u), if_pos (hv1.mpr e1v), if_pos e1u, if_pos e1v]
          have h1' : ((c : Int) * uy + ((c * k : Nat) : Int) - 1).toNat = c * (uy + (k : Int)).toNat - 1 := by
            rw [hck_cast, ← Int.mul_add]
            have hm := hmul_toNat (uy + (k : Int)) (by omega)
            have hge1 : c * (uy + (k : Int)).toNat ≥ 1 := by
              have : 1 * 1 ≤ c * (uy + (k : Int)).toNat := Nat.mul_le_mul hc (by omega); omega
            omega
          have h2' : ((c : Int) * vy + ((c * k : Nat) : Int) - 1).toNat = c * (vy + (k : Int)).toNat - 1 := by
            rw [hck_cast, ← Int.mul_add]
            have hm := hmul_toNat (vy + (k : Int)) (by omega)
            have hge1 : c * (vy + (k : Int)).toNat ≥ 1 := by
              have : 1 * 1 ≤ c * (vy + (k : Int)).toNat := Nat.mul_le_mul hc (by omega); omega
            omega
          rw [h1', h2']
          have hlt_iff := hnat_lt (uy + (k : Int)).toNat (vy + (k : Int)).toNat
          have hge1u : c * (uy + (k : Int)).toNat ≥ 1 := by
            have : 1 * 1 ≤ c * (uy + (k : Int)).toNat := Nat.mul_le_mul hc (by omega); omega
          have hge1v : c * (vy + (k : Int)).toNat ≥ 1 := by
            have : 1 * 1 ≤ c * (vy + (k : Int)).toNat := Nat.mul_le_mul hc (by omega); omega
          omega
        · rw [if_pos (hu1.mpr e1u), if_neg (mt hv1.mp e1v), if_pos e1u, if_neg e1v]
          have hcu_hi : ((c : Int) * uy + ((c * k : Nat) : Int) - 1).toNat < 2 * (c * k) := by
            rw [hck_cast]; have : (c : Int) * uy ≤ (c : Int) * (k : Int) := Int.mul_le_mul_of_nonneg_left huy.2 (by omega); omega
          by_cases e2v : vy = (k : Int)
          · rw [if_pos (hv2.mpr e2v), if_pos e2v]
            have hcv_pos : (((c * k : Nat) : Int) - (c : Int) * vx).toNat ≥ 1 := by
              rw [hck_cast, ← Int.mul_sub]
              have : (c : Int) * 1 ≤ (c : Int) * ((k : Int) - vx) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            constructor <;> intro _ <;> omega
          · rw [if_neg (mt hv2.mp e2v), if_neg e2v]
            by_cases e3v : vx = -(k : Int)
            · rw [if_pos (hv3.mpr e3v), if_pos e3v]; constructor <;> intro _ <;> omega
            · rw [if_neg (mt hv3.mp e3v), if_neg e3v]; constructor <;> intro _ <;> omega
        · rw [if_neg (mt hu1.mp e1u), if_pos (hv1.mpr e1v), if_neg e1u, if_pos e1v]
          have hcv_hi : ((c : Int) * vy + ((c * k : Nat) : Int) - 1).toNat < 2 * (c * k) := by
            rw [hck_cast]; have : (c : Int) * vy ≤ (c : Int) * (k : Int) := Int.mul_le_mul_of_nonneg_left hvy.2 (by omega); omega
          by_cases e2u : uy = (k : Int)
          · rw [if_pos (hu2.mpr e2u), if_pos e2u]
            have hcu_pos : (((c * k : Nat) : Int) - (c : Int) * ux).toNat ≥ 1 := by
              rw [hck_cast, ← Int.mul_sub]
              have : (c : Int) * 1 ≤ (c : Int) * ((k : Int) - ux) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            constructor <;> intro _ <;> omega
          · rw [if_neg (mt hu2.mp e2u), if_neg e2u]
            by_cases e3u : ux = -(k : Int)
            · rw [if_pos (hu3.mpr e3u), if_pos e3u]; constructor <;> intro _ <;> omega
            · rw [if_neg (mt hu3.mp e3u), if_neg e3u]; constructor <;> intro _ <;> omega
        · rw [if_neg (mt hu1.mp e1u), if_neg (mt hv1.mp e1v), if_neg e1u, if_neg e1v]
          by_cases e2u : uy = (k : Int) <;> by_cases e2v : vy = (k : Int)
          · rw [if_pos (hu2.mpr e2u), if_pos (hv2.mpr e2v), if_pos e2u, if_pos e2v]
            have h1' : (((c * k : Nat) : Int) - (c : Int) * ux).toNat = c * ((k : Int) - ux).toNat := by
              rw [hck_cast, ← Int.mul_sub]; exact hmul_toNat _ (by omega)
            have h2' : (((c * k : Nat) : Int) - (c : Int) * vx).toNat = c * ((k : Int) - vx).toNat := by
              rw [hck_cast, ← Int.mul_sub]; exact hmul_toNat _ (by omega)
            rw [h1', h2']
            have hlt_iff := hnat_lt ((k : Int) - ux).toNat ((k : Int) - vx).toNat
            omega
          · rw [if_pos (hu2.mpr e2u), if_neg (mt hv2.mp e2v), if_pos e2u, if_neg e2v]
            have hcu_hi : (((c * k : Nat) : Int) - (c : Int) * ux).toNat ≤ 2 * (c * k) := by
              rw [hck_cast]; have : -((c : Int) * (k : Int)) ≤ (c : Int) * ux := by
                rw [← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left hux.1 (by omega)
              omega
            have hcv_pos : ∀ z : Int, z < (k : Int) → (((c * k : Nat) : Int) - (c : Int) * z).toNat ≥ 1 := by
              intro z hz; rw [hck_cast, ← Int.mul_sub]
              have : (c : Int) * 1 ≤ (c : Int) * ((k : Int) - z) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            by_cases e3v : vx = -(k : Int)
            · rw [if_pos (hv3.mpr e3v), if_pos e3v]
              have := hcv_pos vy (by omega); constructor <;> intro _ <;> omega
            · rw [if_neg (mt hv3.mp e3v), if_neg e3v]; constructor <;> intro _ <;> omega
          · rw [if_neg (mt hu2.mp e2u), if_pos (hv2.mpr e2v), if_neg e2u, if_pos e2v]
            have hcv_hi : (((c * k : Nat) : Int) - (c : Int) * vx).toNat ≤ 2 * (c * k) := by
              rw [hck_cast]; have : -((c : Int) * (k : Int)) ≤ (c : Int) * vx := by
                rw [← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left hvx.1 (by omega)
              omega
            have hcu_pos : ∀ z : Int, z < (k : Int) → (((c * k : Nat) : Int) - (c : Int) * z).toNat ≥ 1 := by
              intro z hz; rw [hck_cast, ← Int.mul_sub]
              have : (c : Int) * 1 ≤ (c : Int) * ((k : Int) - z) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            by_cases e3u : ux = -(k : Int)
            · rw [if_pos (hu3.mpr e3u), if_pos e3u]
              have := hcu_pos uy (by omega); constructor <;> intro _ <;> omega
            · rw [if_neg (mt hu3.mp e3u), if_neg e3u]; constructor <;> intro _ <;> omega
          · rw [if_neg (mt hu2.mp e2u), if_neg (mt hv2.mp e2v), if_neg e2u, if_neg e2v]
            by_cases e3u : ux = -(k : Int) <;> by_cases e3v : vx = -(k : Int)
            · rw [if_pos (hu3.mpr e3u), if_pos (hv3.mpr e3v), if_pos e3u, if_pos e3v]
              have h1' : (((c * k : Nat) : Int) - (c : Int) * uy).toNat = c * ((k : Int) - uy).toNat := by
                rw [hck_cast, ← Int.mul_sub]; exact hmul_toNat _ (by omega)
              have h2' : (((c * k : Nat) : Int) - (c : Int) * vy).toNat = c * ((k : Int) - vy).toNat := by
                rw [hck_cast, ← Int.mul_sub]; exact hmul_toNat _ (by omega)
              rw [h1', h2']
              have hlt_iff := hnat_lt ((k : Int) - uy).toNat ((k : Int) - vy).toNat
              omega
            · rw [if_pos (hu3.mpr e3u), if_neg (mt hv3.mp e3v), if_pos e3u, if_neg e3v]
              have hcu_hi : (((c * k : Nat) : Int) - (c : Int) * uy).toNat ≤ 2 * (c * k) := by
                rw [hck_cast]; have : -((c : Int) * (k : Int)) ≤ (c : Int) * uy := by
                  rw [← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left huy.1 (by omega)
                omega
              have hcv_pos : ((c : Int) * vx + ((c * k : Nat) : Int)).toNat ≥ 1 := by
                rw [hck_cast, ← Int.mul_add]
                have : (c : Int) * 1 ≤ (c : Int) * (vx + (k : Int)) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
              constructor <;> intro _ <;> omega
            · rw [if_neg (mt hu3.mp e3u), if_pos (hv3.mpr e3v), if_neg e3u, if_pos e3v]
              have hcv_hi : (((c * k : Nat) : Int) - (c : Int) * vy).toNat ≤ 2 * (c * k) := by
                rw [hck_cast]; have : -((c : Int) * (k : Int)) ≤ (c : Int) * vy := by
                  rw [← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left hvy.1 (by omega)
                omega
              have hcu_pos : ((c : Int) * ux + ((c * k : Nat) : Int)).toNat ≥ 1 := by
                rw [hck_cast, ← Int.mul_add]
                have : (c : Int) * 1 ≤ (c : Int) * (ux + (k : Int)) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
              constructor <;> intro _ <;> omega
            · rw [if_neg (mt hu3.mp e3u), if_neg (mt hv3.mp e3v), if_neg e3u, if_neg e3v]
              have h1' : ((c : Int) * ux + ((c * k : Nat) : Int)).toNat = c * (ux + (k : Int)).toNat := by
                rw [hck_cast, ← Int.mul_add]; exact hmul_toNat _ (by omega)
              have h2' : ((c : Int) * vx + ((c * k : Nat) : Int)).toNat = c * (vx + (k : Int)).toNat := by
                rw [hck_cast, ← Int.mul_add]; exact hmul_toNat _ (by omega)
              rw [h1', h2']
              have hlt_iff := hnat_lt (ux + (k : Int)).toNat (vx + (k : Int)).toNat
              omega

private theorem leaperAdj_scale_fwd (c a b : Nat) (u v : Int × Int)
    (h : leaperAdj a b u v) : leaperAdj (c * a) (c * b) (scalePt c u) (scalePt c v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  unfold leaperAdj at h ⊢; unfold scalePt; dsimp only at h ⊢
  rw [← Int.mul_sub, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

private theorem leaperAdj_scale_bwd (c a b : Nat) (u w : Int × Int)
    (h : leaperAdj (c * a) (c * b) (scalePt c u) w) :
    ∃ v : Int × Int, w = scalePt c v ∧ leaperAdj a b u v := by
  rcases u with ⟨ux, uy⟩; rcases w with ⟨wx, wy⟩
  unfold leaperAdj scalePt at h; dsimp only at h
  have hdiv : ∀ (u0 w0 : Int) (d : Nat), (u0 - w0).natAbs = c * d →
      ∃ dv : Int, w0 = u0 + (c : Int) * dv ∧ dv.natAbs = d := by
    intro u0 w0 d habs
    rcases Int.natAbs_eq (u0 - w0) with hpos | hneg
    · refine ⟨-(d : Int), ?_, by simp⟩
      have : u0 - w0 = (c : Int) * (d : Int) := by rw [hpos, habs, Int.natCast_mul]
      rw [Int.mul_neg]; omega
    · refine ⟨(d : Int), ?_, by simp⟩
      have : u0 - w0 = -((c : Int) * (d : Int)) := by rw [hneg, habs, Int.natCast_mul]
      omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨dx, hwx, hdx⟩ := hdiv ((c : Int) * ux) wx a h1
    obtain ⟨dy, hwy, hdy⟩ := hdiv ((c : Int) * uy) wy b h2
    refine ⟨(ux + dx, uy + dy), ?_, Or.inl ⟨?_, ?_⟩⟩
    · unfold scalePt; simp only [Prod.mk.injEq]; rw [Int.mul_add, Int.mul_add]; exact ⟨hwx, hwy⟩
    · have : (ux - (ux + dx)).natAbs = dx.natAbs := by
        have : ux - (ux + dx) = -dx := by omega
        rw [this, Int.natAbs_neg]
      rw [this, hdx]
    · have : (uy - (uy + dy)).natAbs = dy.natAbs := by
        have : uy - (uy + dy) = -dy := by omega
        rw [this, Int.natAbs_neg]
      rw [this, hdy]
  · obtain ⟨dx, hwx, hdx⟩ := hdiv ((c : Int) * ux) wx b h1
    obtain ⟨dy, hwy, hdy⟩ := hdiv ((c : Int) * uy) wy a h2
    refine ⟨(ux + dx, uy + dy), ?_, Or.inr ⟨?_, ?_⟩⟩
    · unfold scalePt; simp only [Prod.mk.injEq]; rw [Int.mul_add, Int.mul_add]; exact ⟨hwx, hwy⟩
    · have : (ux - (ux + dx)).natAbs = dx.natAbs := by
        have : ux - (ux + dx) = -dx := by omega
        rw [this, Int.natAbs_neg]
      rw [this, hdx]
    · have : (uy - (uy + dy)).natAbs = dy.natAbs := by
        have : uy - (uy + dy) = -dy := by omega
        rw [this, Int.natAbs_neg]
      rw [this, hdy]

/-- **Theorem 1A (Universal Dilation Invariance — Infinite Walks on `ℤ²`):** -/
theorem z2_infiniteWalk_scale (c a b : Nat) (hc : c ≥ 1) {w : Nat → Int × Int}
    (hw : IsInfiniteGreedyWalk (leaperAdj a b) spiralIdx (0, 0) w) :
    IsInfiniteGreedyWalk (leaperAdj (c * a) (c * b)) spiralIdx (0, 0) (fun t => scalePt c (w t)) where
  start := by rw [hw.start]; unfold scalePt; simp
  step := fun t => leaperAdj_scale_fwd c a b (w t) (w (t + 1)) (hw.step t)
  inj := fun i j h => hw.inj i j (scalePt_inj c hc _ _ h)
  minimal := fun t v hadj hlt => by
    obtain ⟨v0, rfl, hadj0⟩ := leaperAdj_scale_bwd c a b (w t) v hadj
    have hlt0 : spiralIdx v0 < spiralIdx (w (t + 1)) := (spiralIdx_scale_lt c hc v0 (w (t + 1))).mp hlt
    obtain ⟨j, hj, hwj⟩ := hw.minimal t v0 hadj0 hlt0
    exact ⟨j, hj, by rw [hwj]⟩

/-- **Theorem 1B (Universal Dilation Invariance — Finite Trapped Walks on `ℤ²`):** -/
theorem z2_finiteWalk_scale (c a b N : Nat) (hc : c ≥ 1) {w : Nat → Int × Int}
    (hw : IsFiniteTrappedWalk (leaperAdj a b) spiralIdx (0, 0) N w) :
    IsFiniteTrappedWalk (leaperAdj (c * a) (c * b)) spiralIdx (0, 0) N (fun t => scalePt c (w t)) where
  start := by rw [hw.start]; unfold scalePt; simp
  step := fun t ht => leaperAdj_scale_fwd c a b (w t) (w (t + 1)) (hw.step t ht)
  inj := fun i j hi hj h => hw.inj i j hi hj (scalePt_inj c hc _ _ h)
  minimal := fun t v ht hadj hlt => by
    obtain ⟨v0, rfl, hadj0⟩ := leaperAdj_scale_bwd c a b (w t) v hadj
    have hlt0 : spiralIdx v0 < spiralIdx (w (t + 1)) := (spiralIdx_scale_lt c hc v0 (w (t + 1))).mp hlt
    obtain ⟨j, hj, hwj⟩ := hw.minimal t v0 ht hadj0 hlt0
    exact ⟨j, hj, by rw [hwj]⟩
  trapped := fun v hadj => by
    obtain ⟨v0, rfl, hadj0⟩ := leaperAdj_scale_bwd c a b (w N) v hadj
    obtain ⟨j, hj, hwj⟩ := hw.trapped v0 hadj0
    exact ⟨j, hj, by rw [hwj]⟩

-- ============================================================================
-- 3. Theorem 2: Universal Escape of All Orthogonal (a, 0)-Leapers on ℤ² & ℕ²
-- ============================================================================

private theorem z2_vazir_escape :
    IsInfiniteGreedyWalk (leaperAdj 1 0) spiralIdx (0, 0) spiralCoord where
  start := rfl
  step := fun t => by
    have hs := spiralCoord_step_unit t
    unfold leaperAdj
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  inj := fun i j h => by
    have := congrArg spiralIdx h
    rw [spiralIdx_spiralCoord, spiralIdx_spiralCoord] at this
    exact this
  minimal := fun t v _ hlt => by
    rw [spiralIdx_spiralCoord] at hlt
    exact ⟨spiralIdx v, by omega, spiralCoord_spiralIdx v⟩

/-- **Theorem 2A (Universal Orthogonal `(a, 0)` Escape on `ℤ²`, all `a ≥ 1`):** -/
theorem z2_orth_escape (a : Nat) (ha : a ≥ 1) :
    IsInfiniteGreedyWalk (leaperAdj a 0) spiralIdx (0, 0) (fun t => scalePt a (spiralCoord t)) := by
  have h := z2_infiniteWalk_scale a 1 0 ha z2_vazir_escape
  simpa only [Nat.mul_one, Nat.mul_zero] using h

private theorem fqLeaperAdj_a0_fwd (a : Nat) (u v : Nat × Nat)
    (h : fqLeaperAdj 1 0 u v) : fqLeaperAdj a 0 (a * u.1, a * u.2) (a * v.1, a * v.2) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  unfold fqLeaperAdj at h ⊢; dsimp only at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      ← Int.mul_sub, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1, Nat.mul_one], by rw [h2, Nat.mul_zero]⟩
  · exact Or.inr ⟨by rw [h1, Nat.mul_zero], by rw [h2, Nat.mul_one]⟩

private theorem fqLeaperAdj_a0_bwd (a : Nat) (ha : a ≥ 1) (u : Nat × Nat) (w : Nat × Nat)
    (h : fqLeaperAdj a 0 (a * u.1, a * u.2) w) :
    ∃ v : Nat × Nat, w = (a * v.1, a * v.2) ∧ fqLeaperAdj 1 0 u v := by
  rcases u with ⟨ux, uy⟩; rcases w with ⟨wx, wy⟩
  unfold fqLeaperAdj at h; dsimp only at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hwy : wy = a * uy := by omega
    rcases (by omega : wx = a * ux + a ∨ a * ux = wx + a) with hwx | hwx
    · refine ⟨(ux + 1, uy), Prod.ext (by rw [Nat.mul_add, Nat.mul_one]; exact hwx) hwy,
              Or.inl ⟨by omega, by omega⟩⟩
    · have hux1 : ux ≥ 1 := by
        cases ux with
        | zero => simp at hwx; omega
        | succ _ => omega
      refine ⟨(ux - 1, uy), Prod.ext ?_ hwy, Or.inl ⟨by omega, by omega⟩⟩
      have : a * (ux - 1) + a = a * ux := by
        calc a * (ux - 1) + a = a * (ux - 1) + a * 1 := by rw [Nat.mul_one]
          _ = a * ((ux - 1) + 1) := (Nat.mul_add a (ux - 1) 1).symm
          _ = a * ux := by rw [Nat.sub_add_cancel hux1]
      exact (Nat.add_right_cancel (this.trans hwx)).symm
  · have hwx : wx = a * ux := by omega
    rcases (by omega : wy = a * uy + a ∨ a * uy = wy + a) with hwy | hwy
    · refine ⟨(ux, uy + 1), Prod.ext hwx (by rw [Nat.mul_add, Nat.mul_one]; exact hwy),
              Or.inr ⟨by omega, by omega⟩⟩
    · have huy1 : uy ≥ 1 := by
        cases uy with
        | zero => simp at hwy; omega
        | succ _ => omega
      refine ⟨(ux, uy - 1), Prod.ext hwx ?_, Or.inr ⟨by omega, by omega⟩⟩
      have : a * (uy - 1) + a = a * uy := by
        calc a * (uy - 1) + a = a * (uy - 1) + a * 1 := by rw [Nat.mul_one]
          _ = a * ((uy - 1) + 1) := (Nat.mul_add a (uy - 1) 1).symm
          _ = a * uy := by rw [Nat.sub_add_cancel huy1]
      exact (Nat.add_right_cancel (this.trans hwy)).symm

/-- Helper: on `ℕ × ℕ`, for any `t ≥ 1` and any `(1, 0)`-neighbor `v` of `fqCoord t`,
either `fqIdx v ≤ t`, or `v = fqCoord (t + 1)`, or `fqShell (fqCoord (t + 1)) < fqShell v`! -/
private theorem fqCoord_neighbor_shell (t : Nat) (ht : t ≥ 1) (v : Nat × Nat)
    (hadj : fqLeaperAdj 1 0 (fqCoord t) v) :
    fqIdx v ≤ t ∨ v = fqCoord (t + 1) ∨ fqShell (fqCoord (t + 1)) < fqShell v := by
  by_cases hle : fqIdx v ≤ t
  · exact Or.inl hle
  · by_cases heq : v = fqCoord (t + 1)
    · exact Or.inr (Or.inl heq)
    · right; right
      have hv_ge : fqIdx v ≥ t + 2 := by
        have hne : fqIdx v ≠ t + 1 := by
          intro h; apply heq; rw [← fqCoord_fqIdx v, h]
        omega
      obtain ⟨hlo, hhi⟩ := fqShellOfIdx_spec t
      obtain ⟨hlo', hhi'⟩ := fqShellOfIdx_spec (t + 1)
      have hsh_t : fqShell (fqCoord t) = fqShellOfIdx t := by
        have hb := fqIdx_bounds (fqCoord t)
        rw [fqIdx_fqCoord] at hb
        by_cases h1 : fqShell (fqCoord t) < fqShellOfIdx t
        · exfalso; have hle1 : fqShell (fqCoord t) + 1 ≤ fqShellOfIdx t := by omega
          have := Nat.mul_le_mul hle1 hle1; omega
        · by_cases h2 : fqShellOfIdx t < fqShell (fqCoord t)
          · exfalso; have hle1 : fqShellOfIdx t + 1 ≤ fqShell (fqCoord t) := by omega
            have := Nat.mul_le_mul hle1 hle1; omega
          · omega
      have hsh_t1 : fqShell (fqCoord (t + 1)) = fqShellOfIdx (t + 1) := by
        have hb := fqIdx_bounds (fqCoord (t + 1))
        rw [fqIdx_fqCoord] at hb
        by_cases h1 : fqShell (fqCoord (t + 1)) < fqShellOfIdx (t + 1)
        · exfalso; have hle1 : fqShell (fqCoord (t + 1)) + 1 ≤ fqShellOfIdx (t + 1) := by omega
          have := Nat.mul_le_mul hle1 hle1; omega
        · by_cases h2 : fqShellOfIdx (t + 1) < fqShell (fqCoord (t + 1))
          · exfalso; have hle1 : fqShellOfIdx (t + 1) + 1 ≤ fqShell (fqCoord (t + 1)) := by omega
            have := Nat.mul_le_mul hle1 hle1; omega
          · omega
      rw [hsh_t1]
      generalize hkeq : fqShellOfIdx t = k at hlo hhi hsh_t ⊢
      have hk1 : k ≥ 1 := by cases k with | zero => omega | succ _ => omega
      have hsq := fq_sq_succ k
      -- Show fqShell v ≥ k + 1 and fqShellOfIdx (t + 1) = k (or if = k + 1, impossible!)
      by_cases hsame : t + 1 < (k + 1) * (k + 1)
      · have hk1_eq : fqShellOfIdx (t + 1) = k := by
          by_cases hlt : fqShellOfIdx (t + 1) < k
          · exfalso; have : fqShellOfIdx (t + 1) + 1 ≤ k := by omega
            have := Nat.mul_le_mul this this; omega
          · by_cases hgt : k < fqShellOfIdx (t + 1)
            · exfalso; have : k + 1 ≤ fqShellOfIdx (t + 1) := by omega
              have := Nat.mul_le_mul this this; omega
            · omega
        rw [hk1_eq]
        -- If fqShell v ≤ k, then either < k (gives fqIdx v < t) or = k (adjacent on shell k means idx = t±1!)
        by_cases hgt_k : k < fqShell v
        · exact hgt_k
        · exfalso
          have hsh_v_le : fqShell v ≤ k := by omega
          by_cases hlt_k : fqShell v < k
          · have := fqIdx_lt_of_shell_lt v (fqCoord t) (by rw [hsh_t]; exact hlt_k)
            rw [fqIdx_fqCoord] at this; omega
          · have hsh_v : fqShell v = k := by omega
            -- Both fqCoord t and v are on shell k and adjacent -> |fqIdx v - t| = 1!
            rcases v with ⟨vx, vy⟩
            have hvx : vx ≤ k := by have : max vx vy = k := hsh_v; omega
            have hvy : vy ≤ k := by have : max vx vy = k := hsh_v; omega
            have hvs : vx = k ∨ vy = k := by have : max vx vy = k := hsh_v; omega
            unfold fqCoord at hadj; dsimp only at hadj; rw [hkeq] at hadj
            unfold fqIdx at hv_ge hle; dsimp only at hv_ge hle; rw [hsh_v] at hv_ge hle
            unfold fqLeaperAdj at hadj; dsimp only at hadj
            by_cases hodd : k % 2 = 1
            · rw [if_pos hodd] at hadj hv_ge hle
              by_cases hoff : t - k * k ≤ k
              · rw [if_pos hoff] at hadj
                by_cases hvxk : vx = k
                · rw [if_pos hvxk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                · rw [if_neg hvxk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              · rw [if_neg hoff] at hadj
                by_cases hvxk : vx = k
                · rw [if_pos hvxk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                · rw [if_neg hvxk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            · rw [if_neg hodd] at hadj hv_ge hle
              by_cases hoff : t - k * k ≤ k
              · rw [if_pos hoff] at hadj
                by_cases hvyk : vy = k
                · rw [if_pos hvyk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                · rw [if_neg hvyk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              · rw [if_neg hoff] at hadj
                by_cases hvyk : vy = k
                · rw [if_pos hvyk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                · rw [if_neg hvyk] at hv_ge hle; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · -- t = (k+1)^2 - 1 (last cell of shell k): only neighbor with shell > k IS fqCoord (t+1)!
        exfalso
        have ht_end : t + 1 = (k + 1) * (k + 1) := by omega
        have hk1_eq : fqShellOfIdx (t + 1) = k + 1 := by
          by_cases hlt : fqShellOfIdx (t + 1) < k + 1
          · exfalso; have : fqShellOfIdx (t + 1) + 1 ≤ k + 1 := by omega
            have := Nat.mul_le_mul this this; omega
          · by_cases hgt : k + 1 < fqShellOfIdx (t + 1)
            · exfalso; have : k + 1 + 1 ≤ fqShellOfIdx (t + 1) := by omega
              have := Nat.mul_le_mul this this; have := fq_sq_succ (k + 1); omega
            · omega
        rcases v with ⟨vx, vy⟩
        unfold fqCoord at hadj heq; dsimp only at hadj heq; rw [hkeq] at hadj; rw [hk1_eq] at heq
        unfold fqLeaperAdj at hadj; dsimp only at hadj
        by_cases hodd : k % 2 = 1
        · rw [if_pos hodd, if_neg (by omega)] at hadj
          rw [if_neg (by omega : ¬((k + 1) % 2 = 1)), if_pos (by omega)] at heq
          -- fqCoord t = (0, k), fqCoord (t+1) = (0, k+1)
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · -- vx = 1, vy = k -> shell k -> fqIdx v ≤ t!
            have hsh_v : fqShell (vx, vy) ≤ k := by simp only [fqShell]; omega
            have hb := (fqIdx_bounds (vx, vy)).2
            have hle_mul := Nat.mul_le_mul (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
                                           (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
            omega
          · -- vx = 0, vy = k ± 1
            rcases (by omega : vy = k + 1 ∨ vy = k - 1) with hvy | hvy
            · apply heq; exact Prod.ext (by omega) (by omega)
            · have hsh_v : fqShell (vx, vy) ≤ k := by simp only [fqShell]; omega
              have hb := (fqIdx_bounds (vx, vy)).2
              have hle_mul := Nat.mul_le_mul (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
                                             (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
              omega
        · rw [if_neg hodd, if_neg (by omega)] at hadj
          rw [if_pos (by omega : (k + 1) % 2 = 1), if_pos (by omega)] at heq
          -- fqCoord t = (k, 0), fqCoord (t+1) = (k+1, 0)
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases (by omega : vx = k + 1 ∨ vx = k - 1) with hvx | hvx
            · apply heq; exact Prod.ext (by omega) (by omega)
            · have hsh_v : fqShell (vx, vy) ≤ k := by simp only [fqShell]; omega
              have hb := (fqIdx_bounds (vx, vy)).2
              have hle_mul := Nat.mul_le_mul (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
                                             (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
              omega
          · have hsh_v : fqShell (vx, vy) ≤ k := by simp only [fqShell]; omega
            have hb := (fqIdx_bounds (vx, vy)).2
            have hle_mul := Nat.mul_le_mul (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
                                           (show fqShell (vx, vy) + 1 ≤ k + 1 by omega)
            omega

/-- **Theorem 2B (Universal Orthogonal `(a, 0)` Escape on `ℕ²`, odd `a ≥ 1`):** -/
theorem fq_orth_escape_odd (a : Nat) (ha : a ≥ 1) (hodd : a % 2 = 1) :
    IsInfiniteGreedyWalk (fqLeaperAdj a 0) fqIdx (0, 0)
      (fun t => (a * (fqCoord t).1, a * (fqCoord t).2)) where
  start := by simp [fqCoord, fqShellOfIdx, findFqShell]
  step := fun t => fqLeaperAdj_a0_fwd a _ _ (fqCoord_step_unit t)
  inj := fun i j h => by
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h.1
    have h2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h.2
    have hEq : fqCoord i = fqCoord j := Prod.ext h1 h2
    have := congrArg fqIdx hEq
    rw [fqIdx_fqCoord, fqIdx_fqCoord] at this; exact this
  minimal := fun t v hadj hlt => by
    obtain ⟨v0, rfl, hadj0⟩ := fqLeaperAdj_a0_bwd a ha (fqCoord t) v hadj
    cases t with
    | zero =>
      -- fqCoord 0 = (0, 0), fqCoord 1 = (1, 0), v0 is (1,0) or (0,1)
      have h0 : fqCoord 0 = (0, 0) := rfl
      have h1 : fqCoord 1 = (1, 0) := rfl
      rw [h0] at hadj0; rw [h1] at hlt
      rcases v0 with ⟨vx, vy⟩; unfold fqLeaperAdj at hadj0; dsimp only at hadj0 hlt
      rcases hadj0 with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
      · have hx : vx = 1 := by omega
        have hy : vy = 0 := by omega
        subst hx; subst hy; omega
      · have hx : vx = 0 := by omega
        have hy : vy = 1 := by omega
        subst hx; subst hy
        -- fqIdx (0, a) < fqIdx (a, 0) is false for odd a!
        exfalso
        simp only [Nat.mul_zero, Nat.mul_one] at hlt
        unfold fqIdx fqShell at hlt; dsimp only at hlt
        have hm1 : max 0 a = a := by omega
        have hm2 : max a 0 = a := by omega
        rw [hm1, hm2, if_pos hodd, if_pos hodd, if_neg (by omega : (0 : Nat) ≠ a), if_pos rfl] at hlt
        omega
    | succ s =>
      rcases fqCoord_neighbor_shell (s + 1) (by omega) v0 hadj0 with hle | heq | hsh_lt
      · exact ⟨fqIdx v0, hle, by rw [fqCoord_fqIdx]⟩
      · subst heq; exact absurd hlt (Nat.lt_irrefl _)
      · exfalso
        have hsh_scale : fqShell (a * (fqCoord (s + 1 + 1)).1, a * (fqCoord (s + 1 + 1)).2) <
                         fqShell (a * v0.1, a * v0.2) := by
          unfold fqShell at hsh_lt ⊢
          rw [Nat.mul_max_mul_left, Nat.mul_max_mul_left]
          exact Nat.mul_lt_mul_of_pos_left hsh_lt (by omega)
        have := fqIdx_lt_of_shell_lt _ _ hsh_scale
        omega

/-- **Theorem 2C (Universal Orthogonal `(a, 0)` Escape on `ℕ²`, even `a ≥ 2`):** -/
theorem fq_orth_escape_even (a : Nat) (ha : a ≥ 2) (heven : a % 2 = 0) :
    IsInfiniteGreedyWalk (fqLeaperAdj a 0) fqIdx (0, 0)
      (fun t => (a * (fqCoord t).2, a * (fqCoord t).1)) where
  start := by simp [fqCoord, fqShellOfIdx, findFqShell]
  step := fun t => by
    have hs := fqCoord_step_unit t
    have hs_swap : fqLeaperAdj 1 0 ((fqCoord t).2, (fqCoord t).1) ((fqCoord (t + 1)).2, (fqCoord (t + 1)).1) := by
      unfold fqLeaperAdj at hs ⊢; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    exact fqLeaperAdj_a0_fwd a _ _ hs_swap
  inj := fun i j h => by
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h.1
    have h2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h.2
    have hEq : fqCoord i = fqCoord j := Prod.ext h2 h1
    have := congrArg fqIdx hEq
    rw [fqIdx_fqCoord, fqIdx_fqCoord] at this; exact this
  minimal := fun t v hadj hlt => by
    obtain ⟨v0, rfl, hadj0⟩ := fqLeaperAdj_a0_bwd a (by omega) ((fqCoord t).2, (fqCoord t).1) v hadj
    have hadj_swap : fqLeaperAdj 1 0 (fqCoord t) (v0.2, v0.1) := by
      unfold fqLeaperAdj at hadj0 ⊢; rcases hadj0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    cases t with
    | zero =>
      have h0 : fqCoord 0 = (0, 0) := rfl
      have h1 : fqCoord 1 = (1, 0) := rfl
      rw [h0] at hadj_swap; rw [h1] at hlt
      rcases v0 with ⟨vx, vy⟩; unfold fqLeaperAdj at hadj_swap; dsimp only at hadj_swap hlt
      rcases hadj_swap with ⟨hvy, hvx⟩ | ⟨hvy, hvx⟩
      · have hx : vx = 0 := by omega
        have hy : vy = 1 := by omega
        subst hx; subst hy; omega
      · have hx : vx = 1 := by omega
        have hy : vy = 0 := by omega
        subst hx; subst hy
        exfalso
        simp only [Nat.mul_zero, Nat.mul_one] at hlt
        unfold fqIdx fqShell at hlt; dsimp only at hlt
        have hm1 : max a 0 = a := by omega
        have hm2 : max 0 a = a := by omega
        rw [hm1, hm2, if_neg (by omega : ¬(a % 2 = 1)), if_neg (by omega : ¬(a % 2 = 1)),
            if_neg (by omega : (0 : Nat) ≠ a), if_pos rfl] at hlt
        omega
    | succ s =>
      rcases fqCoord_neighbor_shell (s + 1) (by omega) (v0.2, v0.1) hadj_swap with hle | heq | hsh_lt
      · exact ⟨fqIdx (v0.2, v0.1), hle, by rw [fqCoord_fqIdx]⟩
      · have hv_eq : v0 = ((fqCoord (s + 1 + 1)).2, (fqCoord (s + 1 + 1)).1) := by
          rcases v0 with ⟨vx, vy⟩
          have h1 : vy = (fqCoord (s + 1 + 1)).1 := congrArg Prod.fst heq
          have h2 : vx = (fqCoord (s + 1 + 1)).2 := congrArg Prod.snd heq
          exact Prod.ext h2 h1
        rw [hv_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · exfalso
        have hsh_scale : fqShell (a * (fqCoord (s + 1 + 1)).2, a * (fqCoord (s + 1 + 1)).1) <
                         fqShell (a * v0.1, a * v0.2) := by
          unfold fqShell at hsh_lt ⊢
          rw [Nat.max_comm (a * (fqCoord (s + 1 + 1)).2), Nat.max_comm (a * v0.1),
              Nat.mul_max_mul_left, Nat.mul_max_mul_left]
          exact Nat.mul_lt_mul_of_pos_left hsh_lt (by omega)
        have := fqIdx_lt_of_shell_lt _ _ hsh_scale
        omega

-- ============================================================================
-- 4. Theorem 3: Sharp Geometry-Induced Escape-to-Trap Transition for (a, a)
-- ============================================================================

/-- Clockwise `L₁`-diamond spiral coordinate `diamondCoord : ℕ → ℤ × ℤ` covering the
entire even-parity sublattice `{(x, y) | (x + y) % 2 = 0}` with zero gaps.
Layer `d ≥ 1` (`|x| + |y| = 2d`) occupies indices `[(2d - 1)², (2d + 1)² - 1]`. -/
def diamondCoord (t : Nat) : Int × Int :=
  if t = 0 then (0, 0)
  else
    let d := shellOfIdx t
    let r := t - (2 * d - 1) * (2 * d - 1)
    if r < 2 * d then
      ((1 + r : Nat), (2 * d - 1 : Int) - (r : Int))
    else if r < 4 * d then
      let s := r - 2 * d
      ((2 * d - 1 : Int) - (s : Int), -((1 + s : Nat) : Int))
    else if r < 6 * d then
      let s := r - 4 * d
      (-((1 + s : Nat) : Int), -((2 * d - 1 : Int) - (s : Int)))
    else
      let s := r - 6 * d
      (-((2 * d - 1 : Int) - (s : Int)), ((1 + s : Nat) : Int))

/-- Exact inverse `diamondIdx : ℤ × ℤ → ℕ` on even-parity points `((x + y) % 2 = 0)`. -/
def diamondIdx (p : Int × Int) : Nat :=
  let d := (p.1.natAbs + p.2.natAbs) / 2
  if d = 0 then 0
  else
    let base := (2 * d - 1) * (2 * d - 1)
    if p.1 > 0 ∧ p.2 ≥ 0 then
      base + (p.1 - 1).toNat
    else if p.1 ≥ 0 ∧ p.2 < 0 then
      base + 2 * d + (-p.2 - 1).toNat
    else if p.1 < 0 ∧ p.2 ≤ 0 then
      base + 4 * d + (-p.1 - 1).toNat
    else
      base + 6 * d + (p.2 - 1).toNat

theorem diamondIdx_diamondCoord (t : Nat) : diamondIdx (diamondCoord t) = t := by
  by_cases ht : t = 0
  · subst ht; rfl
  · obtain ⟨hlo, hhi⟩ := shellOfIdx_spec t (by omega)
    unfold diamondCoord; rw [if_neg ht]; dsimp only
    generalize hdeq : shellOfIdx t = d at hlo hhi ⊢
    have hd1 : d ≥ 1 := by cases d with | zero => omega | succ _ => omega
    have hsq1 := sq_two_k_minus_one d hd1
    have hsq2 := sq_two_k_plus_one d
    let r := t - (2 * d - 1) * (2 * d - 1)
    have hr : r < 8 * d := by omega
    by_cases h1 : r < 2 * d
    · rw [if_pos h1]; unfold diamondIdx; dsimp only
      have hd_eq : ((1 + r : Nat) : Int).natAbs + ((2 * d - 1 : Int) - (r : Int)).natAbs = 2 * d := by omega
      rw [show (((1 + r : Nat) : Int).natAbs + ((2 * d - 1 : Int) - (r : Int)).natAbs) / 2 = d by omega,
          if_neg (by omega), if_pos (by omega)]
      omega
    · rw [if_neg h1]
      by_cases h2 : r < 4 * d
      · rw [if_pos h2]; unfold diamondIdx; dsimp only
        have hd_eq : (((2 * d - 1 : Int) - ((r - 2 * d : Nat) : Int)).natAbs +
                      (-((1 + (r - 2 * d) : Nat) : Int)).natAbs) / 2 = d := by omega
        rw [hd_eq, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        omega
      · rw [if_neg h2]
        by_cases h3 : r < 6 * d
        · rw [if_pos h3]; unfold diamondIdx; dsimp only
          have hd_eq : ((-((1 + (r - 4 * d) : Nat) : Int)).natAbs +
                        (-((2 * d - 1 : Int) - ((r - 4 * d : Nat) : Int))).natAbs) / 2 = d := by omega
          rw [hd_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          omega
        · rw [if_neg h3]; unfold diamondIdx; dsimp only
          have hd_eq : ((-((2 * d - 1 : Int) - ((r - 6 * d : Nat) : Int))).natAbs +
                        ((1 + (r - 6 * d) : Nat) : Int).natAbs) / 2 = d := by omega
          rw [hd_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          omega

theorem diamondCoord_diamondIdx (p : Int × Int) (heven : (p.1 + p.2) % 2 = 0) :
    diamondCoord (diamondIdx p) = p := by
  rcases p with ⟨x, y⟩
  unfold diamondIdx; dsimp only
  generalize hdeq : (x.natAbs + y.natAbs) / 2 = d
  have hsum : x.natAbs + y.natAbs = 2 * d := by omega
  by_cases hd0 : d = 0
  · subst hd0; rw [if_pos rfl]; unfold diamondCoord; simp; exact ⟨by omega, by omega⟩
  · rw [if_neg hd0]
    have hd1 : d ≥ 1 := by omega
    have hsq1 := sq_two_k_minus_one d hd1
    have hsq2 := sq_two_k_plus_one d
    have hge := sq_two_k_ge d hd1
    have hsh_of : ∀ m : Nat, (2 * d - 1) * (2 * d - 1) ≤ m → m < (2 * d + 1) * (2 * d + 1) →
        shellOfIdx m = d := by
      intro m hm1 hm2
      have hm_pos : m ≥ 1 := by omega
      obtain ⟨hlo, hhi⟩ := shellOfIdx_spec m hm_pos
      by_cases hlt : shellOfIdx m < d
      · exfalso
        have hle : 2 * shellOfIdx m + 1 ≤ 2 * d - 1 := by omega
        have := Nat.mul_le_mul hle hle; omega
      · by_cases hgt : d < shellOfIdx m
        · exfalso
          have hle : 2 * d + 1 ≤ 2 * shellOfIdx m - 1 := by omega
          have := Nat.mul_le_mul hle hle; omega
        · omega
    by_cases h1 : x > 0 ∧ y ≥ 0
    · rw [if_pos h1]
      have hm_sh : shellOfIdx ((2 * d - 1) * (2 * d - 1) + (x - 1).toNat) = d := hsh_of _ (by omega) (by omega)
      unfold diamondCoord; rw [if_neg (by omega)]; dsimp only; rw [hm_sh, if_pos (by omega)]
      exact Prod.ext (by omega) (by omega)
    · rw [if_neg h1]
      by_cases h2 : x ≥ 0 ∧ y < 0
      · rw [if_pos h2]
        have hm_sh : shellOfIdx ((2 * d - 1) * (2 * d - 1) + 2 * d + (-y - 1).toNat) = d := hsh_of _ (by omega) (by omega)
        unfold diamondCoord; rw [if_neg (by omega)]; dsimp only; rw [hm_sh, if_neg (by omega), if_pos (by omega)]
        exact Prod.ext (by omega) (by omega)
      · rw [if_neg h2]
        by_cases h3 : x < 0 ∧ y ≤ 0
        · rw [if_pos h3]
          have hm_sh : shellOfIdx ((2 * d - 1) * (2 * d - 1) + 4 * d + (-x - 1).toNat) = d := hsh_of _ (by omega) (by omega)
          unfold diamondCoord; rw [if_neg (by omega)]; dsimp only
          rw [hm_sh, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact Prod.ext (by omega) (by omega)
        · rw [if_neg h3]
          have hm_sh : shellOfIdx ((2 * d - 1) * (2 * d - 1) + 6 * d + (y - 1).toNat) = d := hsh_of _ (by omega) (by omega)
          unfold diamondCoord; rw [if_neg (by omega)]; dsimp only
          rw [hm_sh, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact Prod.ext (by omega) (by omega)

theorem diamondCoord_step (t : Nat) : leaperAdj 1 1 (diamondCoord t) (diamondCoord (t + 1)) := by
  by_cases ht : t = 0
  · subst ht; decide
  · obtain ⟨hlo, hhi⟩ := shellOfIdx_spec t (by omega)
    obtain ⟨hlo', hhi'⟩ := shellOfIdx_spec (t + 1) (by omega)
    unfold diamondCoord
    rw [if_neg ht, if_neg (by omega : t + 1 ≠ 0)]
    dsimp only
    generalize hdeq : shellOfIdx t = d at hlo hhi ⊢
    generalize hdeq' : shellOfIdx (t + 1) = d' at hlo' hhi' ⊢
    have hd1 : d ≥ 1 := by
      cases d with
      | zero => simp at hhi; omega
      | succ _ => omega
    have hsq1 := sq_two_k_minus_one d hd1
    have hsq2 := sq_two_k_plus_one d
    have hge := sq_two_k_ge d hd1
    by_cases hsame : t + 1 < (2 * d + 1) * (2 * d + 1)
    · have hdd' : d' = d := by
        by_cases hlt : d' < d
        · exfalso; have hle : 2 * d' + 1 ≤ 2 * d - 1 := by omega
          have := Nat.mul_le_mul hle hle; omega
        · by_cases hgt : d < d'
          · exfalso; have hle : 2 * d + 1 ≤ 2 * d' - 1 := by omega
            have := Nat.mul_le_mul hle hle; omega
          · omega
      rw [hdd']
      unfold leaperAdj
      by_cases h1 : t - (2 * d - 1) * (2 * d - 1) < 2 * d <;>
      by_cases h1' : t + 1 - (2 * d - 1) * (2 * d - 1) < 2 * d
      · rw [if_pos h1, if_pos h1']; exact Or.inl ⟨by omega, by omega⟩
      · rw [if_pos h1, if_neg h1', if_pos (by omega)]; exact Or.inl ⟨by omega, by omega⟩
      · omega
      · rw [if_neg h1, if_neg h1']
        by_cases h2 : t - (2 * d - 1) * (2 * d - 1) < 4 * d <;>
        by_cases h2' : t + 1 - (2 * d - 1) * (2 * d - 1) < 4 * d
        · rw [if_pos h2, if_pos h2']; exact Or.inl ⟨by omega, by omega⟩
        · rw [if_pos h2, if_neg h2', if_pos (by omega)]; exact Or.inl ⟨by omega, by omega⟩
        · omega
        · rw [if_neg h2, if_neg h2']
          by_cases h3 : t - (2 * d - 1) * (2 * d - 1) < 6 * d <;>
          by_cases h3' : t + 1 - (2 * d - 1) * (2 * d - 1) < 6 * d
          · rw [if_pos h3, if_pos h3']; exact Or.inl ⟨by omega, by omega⟩
          · rw [if_pos h3, if_neg h3']; exact Or.inl ⟨by omega, by omega⟩
          · omega
          · rw [if_neg h3, if_neg h3']; exact Or.inl ⟨by omega, by omega⟩
    · have ht_end : t + 1 = (2 * d + 1) * (2 * d + 1) := by omega
      have hdd' : d' = d + 1 := by
        by_cases hlt : d' < d + 1
        · exfalso; have hle : 2 * d' + 1 ≤ 2 * d + 1 := by omega
          have := Nat.mul_le_mul hle hle; omega
        · by_cases hgt : d + 1 < d'
          · exfalso
            have := Nat.mul_lt_mul_of_lt_of_lt (show 2 * d + 1 < 2 * d' - 1 by omega)
                                               (show 2 * d + 1 < 2 * d' - 1 by omega)
            omega
          · omega
      rw [hdd']
      have hbase : (2 * (d + 1) - 1) * (2 * (d + 1) - 1) = (2 * d + 1) * (2 * d + 1) := by
        have h2 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
        rw [h2]
      rw [if_neg (by omega : ¬(t - (2 * d - 1) * (2 * d - 1) < 2 * d)),
          if_neg (by omega : ¬(t - (2 * d - 1) * (2 * d - 1) < 4 * d)),
          if_neg (by omega : ¬(t - (2 * d - 1) * (2 * d - 1) < 6 * d)),
          if_pos (by rw [hbase]; omega)]
      unfold leaperAdj; exact Or.inl ⟨by rw [hbase]; omega, by rw [hbase]; omega⟩

set_option maxHeartbeats 1200000 in
/-- Key geometric comparison: on `ℤ × ℤ`, for any `t ≥ 0` and any `(1, 1)`-neighbor `v` of
`diamondCoord t`, if `diamondIdx v > t + 1`, then `spiralIdx (diamondCoord (t + 1)) < spiralIdx v`! -/
private theorem diamond_spiral_minimal (t : Nat) (v : Int × Int)
    (hadj : leaperAdj 1 1 (diamondCoord t) v)
    (hlt : spiralIdx v < spiralIdx (diamondCoord (t + 1))) :
    ∃ j ≤ t, diamondCoord j = v := by
  have heven_t : ((diamondCoord t).1 + (diamondCoord t).2) % 2 = 0 := by
    by_cases ht : t = 0
    · subst ht; decide
    · unfold diamondCoord; rw [if_neg ht]; dsimp only
      split
      · omega
      · split
        · omega
        · split <;> omega
  have heven_v : (v.1 + v.2) % 2 = 0 := by
    unfold leaperAdj at hadj; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  by_cases hj : diamondIdx v ≤ t
  · exact ⟨diamondIdx v, hj, diamondCoord_diamondIdx v heven_v⟩
  · exfalso
    have hv_ne : v ≠ diamondCoord (t + 1) := by intro h; rw [h] at hlt; omega
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : diamondCoord 0 = (0, 0) := rfl
      have h1 : diamondCoord 1 = (1, 1) := rfl
      rw [h0] at hadj; rw [h1] at hlt hv_ne
      rcases v with ⟨vx, vy⟩; unfold leaperAdj at hadj
      rcases hadj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      · rcases (by omega : vx = 1 ∨ vx = -1) with rfl | rfl <;>
        rcases (by omega : vy = 1 ∨ vy = -1) with rfl | rfl <;>
        (try exact hv_ne rfl) <;>
        (revert hlt; decide)
    · -- t ≥ 1: case split on the 4 edges of layer d = shellOfIdx t
      obtain ⟨hlo, hhi⟩ := shellOfIdx_spec t (by omega)
      obtain ⟨hlo', hhi'⟩ := shellOfIdx_spec (t + 1) (by omega)
      have hd1 : shellOfIdx t ≥ 1 := by
        cases hsh0 : shellOfIdx t with
        | zero => rw [hsh0] at hhi; omega
        | succ _ => omega
      have hsq1 := sq_two_k_minus_one (shellOfIdx t) hd1
      have hsq2 := sq_two_k_plus_one (shellOfIdx t)
      -- Helper: compare two points u = diamondCoord (t + 1) and v when shell u ≤ shell v
      have hcmp : ∀ (ux uy vx vy : Int),
          (shell (ux, uy) < shell (vx, vy) ∨
           (shell (ux, uy) = shell (vx, vy) ∧
            (ux = (shell (ux, uy) : Int) ∧ uy > -(shell (ux, uy) : Int) ∧
             vx = (shell (ux, uy) : Int) ∧ vy > -(shell (ux, uy) : Int) ∧ uy < vy ∨
             ux = (shell (ux, uy) : Int) ∧ uy > -(shell (ux, uy) : Int) ∧
             ¬(vx = (shell (ux, uy) : Int) ∧ vy > -(shell (ux, uy) : Int)) ∨
             uy = (shell (ux, uy) : Int) ∧ ux < (shell (ux, uy) : Int) ∧
             vy = (shell (ux, uy) : Int) ∧ vx < ux ∨
             uy = (shell (ux, uy) : Int) ∧ ux < (shell (ux, uy) : Int) ∧
             vy < (shell (ux, uy) : Int) ∧ ¬(vx = (shell (ux, uy) : Int) ∧ vy > -(shell (ux, uy) : Int)) ∨
             ux = -(shell (ux, uy) : Int) ∧ uy < (shell (ux, uy) : Int) ∧
             vx = -(shell (ux, uy) : Int) ∧ vy < uy ∨
             ux = -(shell (ux, uy) : Int) ∧ uy < (shell (ux, uy) : Int) ∧
             vy = -(shell (ux, uy) : Int) ∧ vx > -(shell (ux, uy) : Int) ∨
             uy = -(shell (ux, uy) : Int) ∧ ux > -(shell (ux, uy) : Int) ∧
             vy = -(shell (ux, uy) : Int) ∧ vx > ux))) →
          spiralIdx (ux, uy) < spiralIdx (vx, vy) := by
        intro ux uy vx vy hdisj
        rcases hdisj with hlt_s | ⟨heq_s, hcases⟩
        · exact spiralIdx_lt_of_shell_lt _ _ hlt_s
        · generalize hkeq : shell (ux, uy) = k at heq_s hcases ⊢
          have hvkeq : shell (vx, vy) = k := heq_s.symm
          have hk1 : k ≥ 1 := by
            cases hk0 : k with
            | succ _ => omega
            | zero =>
              exfalso; subst hk0
              have hu0 : (ux, uy) = (0, 0) := (shell_zero_iff _).mp hkeq
              have hv0 : (vx, vy) = (0, 0) := (shell_zero_iff _).mp hvkeq
              simp only [Prod.mk.injEq] at hu0 hv0; omega
          have hux : -(k : Int) ≤ ux ∧ ux ≤ (k : Int) := by have : max ux.natAbs uy.natAbs = k := hkeq; omega
          have huy : -(k : Int) ≤ uy ∧ uy ≤ (k : Int) := by have : max ux.natAbs uy.natAbs = k := hkeq; omega
          have hvx : -(k : Int) ≤ vx ∧ vx ≤ (k : Int) := by have : max vx.natAbs vy.natAbs = k := hvkeq; omega
          have hvy : -(k : Int) ≤ vy ∧ vy ≤ (k : Int) := by have : max vx.natAbs vy.natAbs = k := hvkeq; omega
          have hsq := sq_two_k_minus_one k hk1
          have hge := sq_two_k_ge k hk1
          rcases hcases with ⟨a1, a2, b1, b2, hab⟩ | ⟨a1, a2, hb⟩ | ⟨a1, a2, b1, hab⟩ |
                             ⟨a1, a2, b1, hb⟩ | ⟨a1, a2, b1, hab⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, hab⟩
          · rw [spiralIdx_east hkeq hk1 ⟨a1, a2⟩, spiralIdx_east hvkeq hk1 ⟨b1, b2⟩]; omega
          · rw [spiralIdx_east hkeq hk1 ⟨a1, a2⟩]
            by_cases hvn : vy = (k : Int)
            · rw [spiralIdx_north hvkeq hk1 hb hvn]; omega
            · by_cases hvw : vx = -(k : Int)
              · rw [spiralIdx_west hvkeq hk1 hb hvn hvw]; omega
              · rw [spiralIdx_south hvkeq hk1 hb hvn hvw]; omega
          · rw [spiralIdx_north hkeq hk1 (by omega) a1, spiralIdx_north hvkeq hk1 (by omega) b1]; omega
          · rw [spiralIdx_north hkeq hk1 (by omega) a1]
            by_cases hvw : vx = -(k : Int)
            · rw [spiralIdx_west hvkeq hk1 hb (by omega) hvw]; omega
            · rw [spiralIdx_south hvkeq hk1 hb (by omega) hvw]; omega
          · rw [spiralIdx_west hkeq hk1 (by omega) (by omega) a1,
                spiralIdx_west hvkeq hk1 (by omega) (by omega) b1]; omega
          · rw [spiralIdx_west hkeq hk1 (by omega) (by omega) a1,
                spiralIdx_south hvkeq hk1 (by omega) (by omega) (by omega)]; omega
          · rw [spiralIdx_south hkeq hk1 (by omega) (by omega) (by omega),
                spiralIdx_south hvkeq hk1 (by omega) (by omega) (by omega)]; omega
      -- Now unpack v = (vx, vy) as one of the 4 diagonal neighbors of diamondCoord t
      rcases v with ⟨vx, vy⟩
      have hdv : (vx - (diamondCoord t).1 = 1 ∨ vx - (diamondCoord t).1 = -1) ∧
                 (vy - (diamondCoord t).2 = 1 ∨ vy - (diamondCoord t).2 = -1) := by
        unfold leaperAdj at hadj; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      -- Since diamondIdx (vx, vy) > t and (vx, vy) ≠ diamondCoord (t + 1),
      -- (vx, vy) must be an outer-layer neighbor (layer d + 1) of diamondCoord t!
      generalize hdeq : shellOfIdx t = d at hlo hhi hd1 hsq1 hsq2
      by_cases hsame : t + 1 < (2 * d + 1) * (2 * d + 1)
      · have hdd' : shellOfIdx (t + 1) = d := by
          by_cases hlt1 : shellOfIdx (t + 1) < d
          · exfalso; have hle : 2 * shellOfIdx (t + 1) + 1 ≤ 2 * d - 1 := by omega
            have := Nat.mul_le_mul hle hle; omega
          · by_cases hgt1 : d < shellOfIdx (t + 1)
            · exfalso; have hle : 2 * d + 1 ≤ 2 * shellOfIdx (t + 1) - 1 := by omega
              have := Nat.mul_le_mul hle hle; omega
            · omega
        unfold diamondCoord at hdv hlt hv_ne
        rw [if_neg ht0] at hdv
        rw [if_neg (by omega : t + 1 ≠ 0)] at hlt hv_ne
        dsimp only at hdv hlt hv_ne
        rw [hdeq] at hdv; rw [hdd'] at hlt hv_ne
        -- Check each of the 4 edges of layer d!
        let r := t - (2 * d - 1) * (2 * d - 1)
        by_cases e1 : r < 2 * d
        · rw [if_pos e1] at hdv
          by_cases e1' : t + 1 - (2 * d - 1) * (2 * d - 1) < 2 * d
          · rw [if_pos e1'] at hlt hv_ne
            rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
            · -- outer NE neighbor (+1, +1) vs next (+1, -1)
              have := hcmp ((1 + (t + 1 - (2 * d - 1) * (2 * d - 1)) : Nat))
                           ((2 * d - 1 : Int) - ((t + 1 - (2 * d - 1) * (2 * d - 1) : Nat) : Int)) vx vy
                           (by simp only [shell]; by_cases hm : 1 + r < d
                               · exact Or.inl (by omega)
                               · exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩⟩)
              omega
            · apply hv_ne; exact Prod.ext (by omega) (by omega)
            · -- (-1, +1): if r = 0 then v = (0, 2d) has larger spiralIdx than next = (2, 2d-2); if r ≥ 1 then prev!
              by_cases hr0 : r = 0
              · have := hcmp ((1 + (t + 1 - (2 * d - 1) * (2 * d - 1)) : Nat))
                             ((2 * d - 1 : Int) - ((t + 1 - (2 * d - 1) * (2 * d - 1) : Nat) : Int)) vx vy
                             (by simp only [shell]; by_cases hd1' : d = 1
                                 · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
                                 · exact Or.inl (by omega))
                omega
              · apply hj; unfold diamondIdx; dsimp only
                have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
                rw [this, if_neg (by omega), if_pos (by omega)]; omega
            · -- inner (-1, -1) -> layer d - 1 -> diamondIdx ≤ t!
              apply hj; unfold diamondIdx; dsimp only
              have : (vx.natAbs + vy.natAbs) / 2 = d - 1 := by omega
              rw [this]
              by_cases hd_eq1 : d = 1
              · rw [show d - 1 = 0 by omega]; simp
              · rw [if_neg (by omega)]
                have hsq_p1 := sq_two_k_minus_one (d - 1) (by omega)
                have hsq_p2 := sq_two_k_plus_one (d - 1)
                have hlt_sq : (2 * (d - 1) + 1) * (2 * (d - 1) + 1) = (2 * d - 1) * (2 * d - 1) := by
                  have h3 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
                  rw [h3]
                split
                · omega
                · split
                  · omega
                  · split <;> omega
          · -- r = 2d - 1 (East corner (2d, 0)), next is (2d - 1, -1)
            rw [if_neg e1', if_pos (by omega)] at hlt hv_ne
            rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
            · -- (+1, +1) = (2d+1, 1), shell 2d+1 > 2d-1
              exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inl (by simp only [shell]; omega))) hlt
            · -- (+1, -1) = (2d+1, -1), shell 2d+1 > 2d-1
              exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inl (by simp only [shell]; omega))) hlt
            · -- (-1, +1) = (2d-1, 1) -> prev!
              apply hj; unfold diamondIdx; dsimp only
              have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
              rw [this, if_neg (by omega), if_pos (by omega)]; omega
            · apply hv_ne; exact Prod.ext (by omega) (by omega)
        · rw [if_neg e1] at hdv; rw [if_neg (by omega)] at hlt hv_ne
          by_cases e2 : r < 4 * d
          · rw [if_pos e2] at hdv
            by_cases e2' : t + 1 - (2 * d - 1) * (2 * d - 1) < 4 * d
            · rw [if_pos e2'] at hlt hv_ne
              rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
              · -- prev (+1, +1)
                apply hj; unfold diamondIdx; dsimp only
                have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
                rw [this, if_neg (by omega)]
                by_cases hs0 : r = 2 * d
                · rw [if_pos (by omega)]; omega
                · rw [if_neg (by omega), if_pos (by omega)]; omega
              · -- outer (+1, -1) vs next (-1, -1)
                exact Nat.not_lt_of_gt (hcmp _ _ vx vy
                  (by simp only [shell]; by_cases hm : r - 2 * d < d - 1
                      · exact Or.inl (by omega)
                      · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          ⟨by omega, by omega, by omega, by omega⟩)))))⟩)) hlt
              · -- inner (-1, +1) -> layer d - 1
                apply hj; unfold diamondIdx; dsimp only
                have : (vx.natAbs + vy.natAbs) / 2 = d - 1 := by omega
                rw [this]
                by_cases hd_eq1 : d = 1
                · rw [show d - 1 = 0 by omega]; simp
                · rw [if_neg (by omega)]
                  have hsq_p1 := sq_two_k_minus_one (d - 1) (by omega)
                  have hsq_p2 := sq_two_k_plus_one (d - 1)
                  have hlt_sq : (2 * (d - 1) + 1) * (2 * (d - 1) + 1) = (2 * d - 1) * (2 * d - 1) := by
                    have h3 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
                    rw [h3]
                  split
                  · omega
                  · split
                    · omega
                    · split <;> omega
              · apply hv_ne; exact Prod.ext (by omega) (by omega)
            · -- South corner (0, -2d), next is (-1, -(2d-1))
              rw [if_neg e2', if_pos (by omega)] at hlt hv_ne
              rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
              · apply hj; unfold diamondIdx; dsimp only
                have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
                rw [this, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
              · exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inl (by simp only [shell]; omega))) hlt
              · apply hv_ne; exact Prod.ext (by omega) (by omega)
              · exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inl (by simp only [shell]; omega))) hlt
          · rw [if_neg e2] at hdv; rw [if_neg (by omega)] at hlt hv_ne
            by_cases e3 : r < 6 * d
            · rw [if_pos e3] at hdv
              by_cases e3' : t + 1 - (2 * d - 1) * (2 * d - 1) < 6 * d
              · rw [if_pos e3'] at hlt hv_ne
                rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
                · -- inner (+1, +1) -> layer d - 1
                  apply hj; unfold diamondIdx; dsimp only
                  have : (vx.natAbs + vy.natAbs) / 2 = d - 1 := by omega
                  rw [this]
                  by_cases hd_eq1 : d = 1
                  · rw [show d - 1 = 0 by omega]; simp
                  · rw [if_neg (by omega)]
                    have hsq_p1 := sq_two_k_minus_one (d - 1) (by omega)
                    have hsq_p2 := sq_two_k_plus_one (d - 1)
                    have hlt_sq : (2 * (d - 1) + 1) * (2 * (d - 1) + 1) = (2 * d - 1) * (2 * d - 1) := by
                      have h3 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
                      rw [h3]
                    split
                    · omega
                    · split
                      · omega
                      · split <;> omega
                · -- prev (+1, -1)
                  apply hj; unfold diamondIdx; dsimp only
                  have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
                  rw [this, if_neg (by omega), if_neg (by omega)]
                  by_cases hs0 : r = 4 * d
                  · rw [if_pos (by omega)]; omega
                  · rw [if_neg (by omega), if_pos (by omega)]; omega
                · apply hv_ne; exact Prod.ext (by omega) (by omega)
                · -- outer (-1, -1) vs next (-1, +1)
                  exact Nat.not_lt_of_gt (hcmp _ _ vx vy
                    (by simp only [shell]; by_cases hm : r - 4 * d < d - 1
                        · exact Or.inl (by omega)
                        · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                            ⟨by omega, by omega, by omega, by omega⟩))))⟩)) hlt
              · -- West corner (-2d, 0), next is (-(2d-1), 1)
                rw [if_neg e3'] at hlt hv_ne
                rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
                · apply hv_ne; exact Prod.ext (by omega) (by omega)
                · apply hj; unfold diamondIdx; dsimp only
                  have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
                  rw [this, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
                · exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inl (by simp only [shell]; omega))) hlt
                · exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inl (by simp only [shell]; omega))) hlt
            · -- NW edge (6d ≤ r < 8d - 1, since t + 1 < (2d+1)^2)
              rw [if_neg e3] at hdv; rw [if_neg (by omega)] at hlt hv_ne
              rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
              · apply hv_ne; exact Prod.ext (by omega) (by omega)
              · -- inner (+1, -1) -> layer d - 1
                apply hj; unfold diamondIdx; dsimp only
                have : (vx.natAbs + vy.natAbs) / 2 = d - 1 := by omega
                rw [this]
                by_cases hd_eq1 : d = 1
                · rw [show d - 1 = 0 by omega]; simp
                · rw [if_neg (by omega)]
                  have hsq_p1 := sq_two_k_minus_one (d - 1) (by omega)
                  have hsq_p2 := sq_two_k_plus_one (d - 1)
                  have hlt_sq : (2 * (d - 1) + 1) * (2 * (d - 1) + 1) = (2 * d - 1) * (2 * d - 1) := by
                    have h3 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
                    rw [h3]
                  split
                  · omega
                  · split
                    · omega
                    · split <;> omega
              · -- outer (-1, +1) vs next (+1, +1)
                exact Nat.not_lt_of_gt (hcmp _ _ vx vy
                  (by simp only [shell]; by_cases hm : r - 6 * d < d - 1
                      · exact Or.inl (by omega)
                      · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl
                          ⟨by omega, by omega, by omega, by omega⟩))⟩)) hlt
              · -- prev (-1, -1)
                apply hj; unfold diamondIdx; dsimp only
                have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
                rw [this, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                by_cases hs0 : r = 6 * d
                · rw [if_pos (by omega)]; omega
                · rw [if_neg (by omega)]; omega
      · -- North corner (0, 2d): t + 1 = (2d + 1)^2, next is (1, 2d + 1)
        have ht_end : t + 1 = (2 * d + 1) * (2 * d + 1) := by omega
        have hdd' : shellOfIdx (t + 1) = d + 1 := by
          by_cases hlt1 : shellOfIdx (t + 1) < d + 1
          · exfalso; have hle : 2 * shellOfIdx (t + 1) + 1 ≤ 2 * d + 1 := by omega
            have := Nat.mul_le_mul hle hle; omega
          · by_cases hgt1 : d + 1 < shellOfIdx (t + 1)
            · exfalso
              have := Nat.mul_lt_mul_of_lt_of_lt
                (show 2 * d + 1 < 2 * shellOfIdx (t + 1) - 1 by omega)
                (show 2 * d + 1 < 2 * shellOfIdx (t + 1) - 1 by omega)
              omega
            · omega
        have hbase : (2 * (d + 1) - 1) * (2 * (d + 1) - 1) = (2 * d + 1) * (2 * d + 1) := by
          have h2 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
          rw [h2]
        unfold diamondCoord at hdv hlt hv_ne
        rw [if_neg ht0] at hdv
        rw [if_neg (by omega : t + 1 ≠ 0)] at hlt hv_ne
        dsimp only at hdv hlt hv_ne
        rw [hdeq, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hdv
        rw [hdd', if_pos (by rw [hbase]; omega)] at hlt hv_ne
        rcases hdv.1 with hdx | hdx <;> rcases hdv.2 with hdy | hdy
        · apply hv_ne; exact Prod.ext (by rw [hbase]; omega) (by rw [hbase]; omega)
        · -- (+1, -1) = (1, 2d - 1) -> layer d, r = 0 -> diamondIdx ≤ t!
          apply hj; unfold diamondIdx; dsimp only
          have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
          rw [this, if_neg (by omega), if_pos (by omega)]; omega
        · -- (-1, +1) = (-1, 2d + 1) vs (1, 2d + 1) (both on North edge of shell 2d + 1, vx = -1 < 1!)
          exact Nat.not_lt_of_gt (hcmp _ _ vx vy (Or.inr ⟨by simp only [shell]; rw [hbase]; omega,
            Or.inr (Or.inr (Or.inl ⟨by simp only [shell]; rw [hbase]; omega,
              by simp only [shell]; rw [hbase]; omega,
              by simp only [shell]; rw [hbase]; omega,
              by rw [hbase]; omega⟩))⟩)) hlt
        · -- (-1, -1) = (-1, 2d - 1) -> prev!
          apply hj; unfold diamondIdx; dsimp only
          have : (vx.natAbs + vy.natAbs) / 2 = d := by omega
          rw [this, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

/-- **Theorem 3A (Exact Clockwise Diamond-Spiral Escape of Fers `(1, 1)` on `ℤ²`):** -/
theorem z2_fers_eq_diamond :
    IsInfiniteGreedyWalk (leaperAdj 1 1) spiralIdx (0, 0) diamondCoord where
  start := rfl
  step := diamondCoord_step
  inj := fun i j h => by
    have := congrArg diamondIdx h
    rw [diamondIdx_diamondCoord, diamondIdx_diamondCoord] at this
    exact this
  minimal := diamond_spiral_minimal

/-- **Theorem 3B (Universal Escape of ALL Diagonal `(a, a)`-Leapers on `ℤ²`, all `a ≥ 1`):** -/
theorem z2_diag_escape (a : Nat) (ha : a ≥ 1) :
    IsInfiniteGreedyWalk (leaperAdj a a) spiralIdx (0, 0) (fun t => scalePt a (diamondCoord t)) := by
  have h := z2_infiniteWalk_scale a 1 1 ha z2_fers_eq_diamond
  simpa only [Nat.mul_one] using h

-- First-quadrant instant trapping of ALL diagonal (a, a)-leapers (odd a: 6 steps; even a: 8 steps)!

/-- Base 6-step unit path for odd diagonal `(a, a)`-leapers on `ℕ²`. -/
def fqDiagOddBase : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (0, 2)
  | 3 => (1, 3)
  | 4 => (2, 2)
  | 5 => (3, 1)
  | _ => (2, 0)

/-- Exact 6-step trapped path for odd diagonal `(a, a)`-leapers on `ℕ²`. -/
def fqDiagOddPath (a : Nat) (t : Nat) : Nat × Nat :=
  ((fqDiagOddBase t).1 * a, (fqDiagOddBase t).2 * a)

/-- Base 8-step unit path for even diagonal `(a, a)`-leapers on `ℕ²`. -/
def fqDiagEvenBase : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (0, 2)
  | 3 => (1, 3)
  | 4 => (2, 2)
  | 5 => (3, 3)
  | 6 => (2, 4)
  | 7 => (1, 5)
  | _ => (0, 4)

/-- Exact 8-step trapped path for even diagonal `(a, a)`-leapers on `ℕ²`. -/
def fqDiagEvenPath (a : Nat) (t : Nat) : Nat × Nat :=
  ((fqDiagEvenBase t).1 * a, (fqDiagEvenBase t).2 * a)

private theorem fqDiagOddBase_inj (i j : Nat) (hi : i ≤ 6) (hj : j ≤ 6)
    (h : fqDiagOddBase i = fqDiagOddBase j) : i = j := by
  have hcheck : (List.range 7).all (fun x => (List.range 7).all (fun y =>
      !(fqDiagOddBase x == fqDiagOddBase y) || (x == y))) = true := by decide
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
             beq_eq_false_iff_ne, beq_iff_eq] at hcheck
  rcases hcheck i (by omega) j (by omega) with hne | heq
  · exact absurd h hne
  · exact heq

private theorem fqDiagEvenBase_inj (i j : Nat) (hi : i ≤ 8) (hj : j ≤ 8)
    (h : fqDiagEvenBase i = fqDiagEvenBase j) : i = j := by
  have hcheck : (List.range 9).all (fun x => (List.range 9).all (fun y =>
      !(fqDiagEvenBase x == fqDiagEvenBase y) || (x == y))) = true := by decide
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
             beq_eq_false_iff_ne, beq_iff_eq] at hcheck
  rcases hcheck i (by omega) j (by omega) with hne | heq
  · exact absurd h hne
  · exact heq

/-- **Theorem 3C (Universal 6-Step Trapping of Odd Diagonal `(a, a)`-Leapers on `ℕ²`):**
For EVERY odd `a ≥ 1`, the `(a, a)`-leaper on the first-quadrant boustrophedon spiral is
trapped at exact step `6` at `(2a, 0)` (1-indexed spiral square `(2a + 1)²`). -/
theorem fq_diag_trapped_odd (a : Nat) (ha : a ≥ 1) (hodd : a % 2 = 1) :
    IsFiniteTrappedWalk (fqLeaperAdj a a) fqIdx (0, 0) 6 (fqDiagOddPath a) ∧
    fqIdx (fqDiagOddPath a 6) + 1 = (2 * a + 1) * (2 * a + 1) := by
  have hidx_end : fqIdx (fqDiagOddPath a 6) + 1 = (2 * a + 1) * (2 * a + 1) := by
    unfold fqDiagOddPath fqDiagOddBase fqIdx fqShell; dsimp only
    simp only [Nat.zero_mul]
    have h2a_even : ¬((2 * a) % 2 = 1) := by omega
    have hmax : max (2 * a) 0 = 2 * a := by omega
    rw [hmax, if_neg h2a_even, if_neg (by omega)]
    have hsq := fq_sq_succ (2 * a); omega
  refine ⟨?_, hidx_end⟩
  refine
    { start := by simp [fqDiagOddPath, fqDiagOddBase]
      step := fun t ht => by
        match t with
        | 0 | 1 | 2 | 3 | 4 | 5 =>
          unfold fqDiagOddPath fqDiagOddBase fqLeaperAdj; dsimp only
          simp only [Nat.zero_mul, Nat.one_mul]
          exact Or.inl ⟨by omega, by omega⟩
        | t + 6 => omega
      inj := fun i j hi hj heq => by
        unfold fqDiagOddPath at heq; simp only [Prod.mk.injEq] at heq
        have h1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) heq.1
        have h2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) heq.2
        exact fqDiagOddBase_inj i j hi hj (Prod.ext h1 h2)
      minimal := fun t v ht hadj hlt => by
        rcases v with ⟨vx, vy⟩
        unfold fqLeaperAdj at hadj
        match t with
        | 0 =>
          unfold fqDiagOddPath fqDiagOddBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hv : (vx, vy) = (a, a) := Prod.ext (by rcases hadj with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega)
                                                  (by rcases hadj with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega)
          rw [hv] at hlt; omega
        | 1 =>
          unfold fqDiagOddPath fqDiagOddBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = 0 ∧ vy = 0) ∨ (vx = 0 ∧ vy = 2 * a) ∨
                        (vx = 2 * a ∧ vy = 0) ∨ (vx = 2 * a ∧ vy = 2 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨0, by omega, by simp [fqDiagOddPath, fqDiagOddBase, hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have hm1 : max (2 * a) 0 = 2 * a := by omega
            have hm2 : max 0 (2 * a) = 2 * a := by omega
            simp only [hm1, hm2, if_neg (by omega : ¬((2 * a) % 2 = 1)),
                       if_neg (by omega : (0 : Nat) ≠ 2 * a), ↓reduceIte] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have hm1 : max (2 * a) (2 * a) = 2 * a := by omega
            have hm2 : max 0 (2 * a) = 2 * a := by omega
            simp only [hm1, hm2, if_neg (by omega : ¬((2 * a) % 2 = 1)), ↓reduceIte] at hlt; omega
        | 2 =>
          unfold fqDiagOddPath fqDiagOddBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = a ∧ vy = a) ∨ (vx = a ∧ vy = 3 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨1, by omega, by simp [fqDiagOddPath, fqDiagOddBase, hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
        | 3 =>
          unfold fqDiagOddPath fqDiagOddBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.one_mul] at hadj hlt
          have hcases : (vx = 0 ∧ vy = 2 * a) ∨ (vx = 2 * a ∧ vy = 2 * a) ∨
                        (vx = 0 ∧ vy = 4 * a) ∨ (vx = 2 * a ∧ vy = 4 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨2, by omega, by unfold fqDiagOddPath fqDiagOddBase; simp [hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (2 * a, 2 * a) (0, 4 * a) (by simp only [fqShell]; omega); omega
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (2 * a, 2 * a) (2 * a, 4 * a) (by simp only [fqShell]; omega); omega
        | 4 =>
          unfold fqDiagOddPath fqDiagOddBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.one_mul] at hadj hlt
          have hcases : (vx = a ∧ vy = a) ∨ (vx = a ∧ vy = 3 * a) ∨
                        (vx = 3 * a ∧ vy = a) ∨ (vx = 3 * a ∧ vy = 3 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨1, by omega, by simp [fqDiagOddPath, fqDiagOddBase, hvx, hvy]⟩
          · exact ⟨3, by omega, by unfold fqDiagOddPath fqDiagOddBase; simp [hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have h3a_odd : (3 * a) % 2 = 1 := by omega
            have hm1 : max (3 * a) (3 * a) = 3 * a := by omega
            have hm2 : max (3 * a) a = 3 * a := by omega
            simp only [hm1, hm2, if_pos h3a_odd, ↓reduceIte] at hlt; omega
        | 5 =>
          unfold fqDiagOddPath fqDiagOddBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = 2 * a ∧ vy = 0) ∨ (vx = 2 * a ∧ vy = 2 * a) ∨
                        (vx = 4 * a ∧ vy = 0) ∨ (vx = 4 * a ∧ vy = 2 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · rw [hvx, hvy] at hlt; omega
          · exact ⟨4, by omega, by unfold fqDiagOddPath fqDiagOddBase; simp [hvx, hvy]⟩
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (2 * a, 0) (4 * a, 0) (by simp only [fqShell]; omega); omega
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (2 * a, 0) (4 * a, 2 * a) (by simp only [fqShell]; omega); omega
        | t + 6 => omega
      trapped := fun ⟨vx, vy⟩ hadj => by
        unfold fqDiagOddPath fqDiagOddBase fqLeaperAdj at hadj; dsimp only at hadj
        simp only [Nat.zero_mul] at hadj
        have hcases : (vx = a ∧ vy = a) ∨ (vx = 3 * a ∧ vy = a) := by
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
        · exact ⟨1, by omega, by simp [fqDiagOddPath, fqDiagOddBase, hvx, hvy]⟩
        · exact ⟨5, by omega, by unfold fqDiagOddPath fqDiagOddBase; simp [hvx, hvy]⟩ }

set_option maxHeartbeats 400000 in
/-- **Theorem 3D (Universal 8-Step Trapping of Even Diagonal `(a, a)`-Leapers on `ℕ²`):**
For EVERY even `a ≥ 2`, the `(a, a)`-leaper on the first-quadrant boustrophedon spiral is
trapped at exact step `8` at `(0, 4a)` (1-indexed spiral square `16a² + 1`). -/
theorem fq_diag_trapped_even (a : Nat) (ha : a ≥ 2) (heven : a % 2 = 0) :
    IsFiniteTrappedWalk (fqLeaperAdj a a) fqIdx (0, 0) 8 (fqDiagEvenPath a) ∧
    fqIdx (fqDiagEvenPath a 8) + 1 = 16 * a * a + 1 := by
  have hidx_end : fqIdx (fqDiagEvenPath a 8) + 1 = 16 * a * a + 1 := by
    unfold fqDiagEvenPath fqDiagEvenBase fqIdx fqShell; dsimp only
    simp only [Nat.zero_mul]
    have h4a_even : ¬((4 * a) % 2 = 1) := by omega
    have hmax : max 0 (4 * a) = 4 * a := by omega
    rw [hmax, if_neg h4a_even, if_pos rfl]
    have h16 : (4 * a) * (4 * a) = 16 * a * a := by
      rw [Nat.mul_assoc, Nat.mul_comm a (4 * a), ← Nat.mul_assoc]
      have : 4 * (4 * a) = 16 * a := by omega
      rw [this]
    omega
  refine ⟨?_, hidx_end⟩
  refine
    { start := by simp [fqDiagEvenPath, fqDiagEvenBase]
      step := fun t ht => by
        match t with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
          unfold fqDiagEvenPath fqDiagEvenBase fqLeaperAdj; dsimp only
          try simp only [Nat.zero_mul, Nat.one_mul]
          exact Or.inl ⟨by omega, by omega⟩
        | t + 8 => omega
      inj := fun i j hi hj heq => by
        unfold fqDiagEvenPath at heq; simp only [Prod.mk.injEq] at heq
        have h1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) heq.1
        have h2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) heq.2
        exact fqDiagEvenBase_inj i j hi hj (Prod.ext h1 h2)
      minimal := fun t v ht hadj hlt => by
        rcases v with ⟨vx, vy⟩
        unfold fqLeaperAdj at hadj
        match t with
        | 0 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hv : (vx, vy) = (a, a) := Prod.ext (by rcases hadj with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega)
                                                  (by rcases hadj with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega)
          rw [hv] at hlt; omega
        | 1 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = 0 ∧ vy = 0) ∨ (vx = 0 ∧ vy = 2 * a) ∨
                        (vx = 2 * a ∧ vy = 0) ∨ (vx = 2 * a ∧ vy = 2 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨0, by omega, by simp [fqDiagEvenPath, fqDiagEvenBase, hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have hm1 : max (2 * a) 0 = 2 * a := by omega
            have hm2 : max 0 (2 * a) = 2 * a := by omega
            simp only [hm1, hm2, if_neg (by omega : ¬((2 * a) % 2 = 1)),
                       if_neg (by omega : (0 : Nat) ≠ 2 * a), ↓reduceIte] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have hm1 : max (2 * a) (2 * a) = 2 * a := by omega
            have hm2 : max 0 (2 * a) = 2 * a := by omega
            simp only [hm1, hm2, if_neg (by omega : ¬((2 * a) % 2 = 1)), ↓reduceIte] at hlt; omega
        | 2 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = a ∧ vy = a) ∨ (vx = a ∧ vy = 3 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨1, by omega, by simp [fqDiagEvenPath, fqDiagEvenBase, hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
        | 3 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.one_mul] at hadj hlt
          have hcases : (vx = 0 ∧ vy = 2 * a) ∨ (vx = 2 * a ∧ vy = 2 * a) ∨
                        (vx = 0 ∧ vy = 4 * a) ∨ (vx = 2 * a ∧ vy = 4 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨2, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (2 * a, 2 * a) (0, 4 * a) (by simp only [fqShell]; omega); omega
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (2 * a, 2 * a) (2 * a, 4 * a) (by simp only [fqShell]; omega); omega
        | 4 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          try simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = a ∧ vy = a) ∨ (vx = a ∧ vy = 3 * a) ∨
                        (vx = 3 * a ∧ vy = a) ∨ (vx = 3 * a ∧ vy = 3 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨1, by omega, by simp [fqDiagEvenPath, fqDiagEvenBase, hvx, hvy]⟩
          · exact ⟨3, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have h3a_even : ¬((3 * a) % 2 = 1) := by omega
            have hm1 : max (3 * a) a = 3 * a := by omega
            have hm2 : max (3 * a) (3 * a) = 3 * a := by omega
            simp only [hm1, hm2, if_neg h3a_even, if_neg (by omega : a ≠ 3 * a), ↓reduceIte] at hlt; omega
          · rw [hvx, hvy] at hlt; omega
        | 5 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          try simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = 2 * a ∧ vy = 2 * a) ∨ (vx = 2 * a ∧ vy = 4 * a) ∨
                        (vx = 4 * a ∧ vy = 2 * a) ∨ (vx = 4 * a ∧ vy = 4 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨4, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have h4a_even : ¬((4 * a) % 2 = 1) := by omega
            have hm1 : max (4 * a) (2 * a) = 4 * a := by omega
            have hm2 : max (2 * a) (4 * a) = 4 * a := by omega
            simp only [hm1, hm2, if_neg h4a_even, if_neg (by omega : 2 * a ≠ 4 * a), ↓reduceIte] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have h4a_even : ¬((4 * a) % 2 = 1) := by omega
            have hm1 : max (4 * a) (4 * a) = 4 * a := by omega
            have hm2 : max (2 * a) (4 * a) = 4 * a := by omega
            simp only [hm1, hm2, if_neg h4a_even, ↓reduceIte] at hlt; omega
        | 6 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.one_mul] at hadj hlt
          have hcases : (vx = a ∧ vy = 3 * a) ∨ (vx = 3 * a ∧ vy = 3 * a) ∨
                        (vx = a ∧ vy = 5 * a) ∨ (vx = 3 * a ∧ vy = 5 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · exact ⟨3, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
          · exact ⟨5, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
          · rw [hvx, hvy] at hlt; omega
          · exfalso; rw [hvx, hvy] at hlt
            unfold fqIdx fqShell at hlt; dsimp only at hlt
            have h5a_even : ¬((5 * a) % 2 = 1) := by omega
            have hm1 : max (3 * a) (5 * a) = 5 * a := by omega
            have hm2 : max a (5 * a) = 5 * a := by omega
            simp only [hm1, hm2, if_neg h5a_even, ↓reduceIte] at hlt; omega
        | 7 =>
          unfold fqDiagEvenPath fqDiagEvenBase at hadj hlt; dsimp only at hadj hlt
          simp only [Nat.zero_mul, Nat.one_mul] at hadj hlt
          have hcases : (vx = 0 ∧ vy = 4 * a) ∨ (vx = 2 * a ∧ vy = 4 * a) ∨
                        (vx = 0 ∧ vy = 6 * a) ∨ (vx = 2 * a ∧ vy = 6 * a) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
          · rw [hvx, hvy] at hlt; omega
          · exact ⟨6, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (0, 4 * a) (0, 6 * a) (by simp only [fqShell]; omega); omega
          · exfalso; rw [hvx, hvy] at hlt
            have := fqIdx_lt_of_shell_lt (0, 4 * a) (2 * a, 6 * a) (by simp only [fqShell]; omega); omega
        | t + 8 => omega
      trapped := fun ⟨vx, vy⟩ hadj => by
        unfold fqDiagEvenPath fqDiagEvenBase fqLeaperAdj at hadj; dsimp only at hadj
        simp only [Nat.zero_mul] at hadj
        have hcases : (vx = a ∧ vy = 3 * a) ∨ (vx = a ∧ vy = 5 * a) := by
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        rcases hcases with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
        · exact ⟨3, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩
        · exact ⟨7, by omega, by unfold fqDiagEvenPath fqDiagEvenBase; simp [hvx, hvy]⟩ }

-- ============================================================================
-- 5. Pure-Kernel Binary-Tree Certificate Verifier (Zero `native_decide`)
-- ============================================================================

/-- Balanced binary tree for `O(log M)` pure-kernel lookup (zero `native_decide`). -/
inductive BinTree (α : Type) where
  | leaf : α → BinTree α
  | node : BinTree α → BinTree α → BinTree α

/-- `O(depth)` lookup of index `k` in a `BinTree` of depth `d` (LSB-first branching). -/
def BinTree.get {α : Type} : BinTree α → Nat → α
  | .leaf x, _ => x
  | .node l r, k => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

/-- List of all 8 (or fewer) `(a, b)`-leaper offset vectors. -/
def leaperOffsetList (a b : Nat) : List (Int × Int) :=
  let ai : Int := a
  let bi : Int := b
  [(ai, bi), (ai, -bi), (-ai, bi), (-ai, -bi),
   (bi, ai), (bi, -ai), (-bi, ai), (-bi, -ai)]

private theorem leaperAdj_iff_mem_offsets (a b : Nat) (u v : Int × Int) :
    leaperAdj a b u v ↔
    ∃ m ∈ leaperOffsetList a b, v = (u.1 + m.1, u.2 + m.2) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  unfold leaperAdj leaperOffsetList; dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases (by omega : vx = ux + (a : Int) ∨ vx = ux + -(a : Int)) with hx | hx <;>
      rcases (by omega : vy = uy + (b : Int) ∨ vy = uy + -(b : Int)) with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))
    · rcases (by omega : vx = ux + (b : Int) ∨ vx = ux + -(b : Int)) with hx | hx <;>
      rcases (by omega : vy = uy + (a : Int) ∨ vy = uy + -(a : Int)) with hy | hy
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))))))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

private theorem fqLeaperAdj_iff_mem_offsets (a b : Nat) (u v : Nat × Nat) :
    fqLeaperAdj a b u v ↔
    ∃ m ∈ leaperOffsetList a b,
      (u.1 : Int) + m.1 = (v.1 : Int) ∧ (u.2 : Int) + m.2 = (v.2 : Int) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  unfold fqLeaperAdj leaperOffsetList; dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases (by omega : (ux : Int) + (a : Int) = (vx : Int) ∨ (ux : Int) + -(a : Int) = (vx : Int)) with hx | hx <;>
      rcases (by omega : (uy : Int) + (b : Int) = (vy : Int) ∨ (uy : Int) + -(b : Int) = (vy : Int)) with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))
    · rcases (by omega : (ux : Int) + (b : Int) = (vx : Int) ∨ (ux : Int) + -(b : Int) = (vx : Int)) with hx | hx <;>
      rcases (by omega : (uy : Int) + (a : Int) = (vy : Int) ∨ (uy : Int) + -(a : Int) = (vy : Int)) with hy | hy
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))))))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- Check `∀ i < n, P i` using tail-recursive countdown (O(n) kernel steps, zero List alloc). -/
def allBelow (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && allBelow P n

theorem allBelow_sound (P : Nat → Bool) (n : Nat) (h : allBelow P n = true) :
    ∀ i < n, P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    unfold allBelow at h
    simp only [Bool.and_eq_true] at h
    intro i hi
    by_cases him : i = m
    · subst him; exact h.1
    · exact ih h.2 i (by omega)

/-- Pure-kernel certificate checker for a finite trapped `(a, b)`-walk on `ℤ²`. -/
def verifyZ2Trapped (a b N : Nat) (pathT : BinTree (Int × Int)) (stepT : BinTree Nat) : Bool :=
  let offs := leaperOffsetList a b
  (pathT.get 0 == (0, 0)) &&
  allBelow (fun i => stepT.get (spiralIdx (pathT.get i)) == i) (N + 1) &&
  allBelow (fun t =>
    let u := pathT.get t
    let nxt := pathT.get (t + 1)
    let nxtIdx := spiralIdx nxt
    decide (leaperAdj a b u nxt) &&
    offs.all (fun m =>
      let v := (u.1 + m.1, u.2 + m.2)
      let vi := spiralIdx v
      if vi < nxtIdx then
        let j := stepT.get vi
        decide (j ≤ t) && (pathT.get j == v)
      else true)
  ) N &&
  offs.all (fun m =>
    let u := pathT.get N
    let v := (u.1 + m.1, u.2 + m.2)
    let j := stepT.get (spiralIdx v)
    decide (j ≤ N) && (pathT.get j == v))

/-- Soundness of `verifyZ2Trapped` (zero `native_decide`, standard axioms only). -/
theorem verifyZ2Trapped_sound (a b N : Nat) (pathT : BinTree (Int × Int)) (stepT : BinTree Nat)
    (h : verifyZ2Trapped a b N pathT stepT = true) :
    IsFiniteTrappedWalk (leaperAdj a b) spiralIdx (0, 0) N (fun t => pathT.get t) := by
  unfold verifyZ2Trapped at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, hinj⟩, hsteps⟩, htrap⟩
  have hinj' := allBelow_sound _ _ hinj
  have hsteps' := allBelow_sound _ _ hsteps
  refine
    { start := h0
      step := fun t ht => by
        have hst := hsteps' t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
        exact hst.1
      inj := fun i j hi hj heq => by
        have hi' := hinj' i (by omega)
        have hj' := hinj' j (by omega)
        simp only [beq_iff_eq] at hi' hj'
        rw [heq] at hi'
        omega
      minimal := fun t v ht hadj hlt => by
        have hst := hsteps' t ht
        simp only [Bool.and_eq_true, List.all_eq_true] at hst
        obtain ⟨m, hm, rfl⟩ := (leaperAdj_iff_mem_offsets a b _ _).mp hadj
        have hcell := hst.2 m hm
        rw [if_pos hlt] at hcell
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
        exact ⟨stepT.get (spiralIdx _), hcell.1, hcell.2⟩
      trapped := fun v hadj => by
        simp only [List.all_eq_true] at htrap
        obtain ⟨m, hm, rfl⟩ := (leaperAdj_iff_mem_offsets a b _ _).mp hadj
        have hcell := htrap m hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
        exact ⟨stepT.get (spiralIdx _), hcell.1, hcell.2⟩ }

/-- Pure-kernel certificate checker for a finite trapped `(a, b)`-walk on `ℕ²`. -/
def verifyFqTrapped (a b N : Nat) (pathT : BinTree (Nat × Nat)) (stepT : BinTree Nat) : Bool :=
  let offs := leaperOffsetList a b
  (pathT.get 0 == (0, 0)) &&
  allBelow (fun i => stepT.get (fqIdx (pathT.get i)) == i) (N + 1) &&
  allBelow (fun t =>
    let u := pathT.get t
    let nxt := pathT.get (t + 1)
    let nxtIdx := fqIdx nxt
    decide (fqLeaperAdj a b u nxt) &&
    offs.all (fun m =>
      let nx : Int := (u.1 : Int) + m.1
      let ny : Int := (u.2 : Int) + m.2
      if nx < 0 || ny < 0 then true
      else
        let v := (nx.toNat, ny.toNat)
        let vi := fqIdx v
        if vi < nxtIdx then
          let j := stepT.get vi
          decide (j ≤ t) && (pathT.get j == v)
        else true)
  ) N &&
  offs.all (fun m =>
    let u := pathT.get N
    let nx : Int := (u.1 : Int) + m.1
    let ny : Int := (u.2 : Int) + m.2
    if nx < 0 || ny < 0 then true
    else
      let v := (nx.toNat, ny.toNat)
      let j := stepT.get (fqIdx v)
      decide (j ≤ N) && (pathT.get j == v))

/-- Soundness of `verifyFqTrapped` (zero `native_decide`, standard axioms only). -/
theorem verifyFqTrapped_sound (a b N : Nat) (pathT : BinTree (Nat × Nat)) (stepT : BinTree Nat)
    (h : verifyFqTrapped a b N pathT stepT = true) :
    IsFiniteTrappedWalk (fqLeaperAdj a b) fqIdx (0, 0) N (fun t => pathT.get t) := by
  unfold verifyFqTrapped at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, hinj⟩, hsteps⟩, htrap⟩
  have hinj' := allBelow_sound _ _ hinj
  have hsteps' := allBelow_sound _ _ hsteps
  refine
    { start := h0
      step := fun t ht => by
        have hst := hsteps' t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
        exact hst.1
      inj := fun i j hi hj heq => by
        have hi' := hinj' i (by omega)
        have hj' := hinj' j (by omega)
        simp only [beq_iff_eq] at hi' hj'
        rw [heq] at hi'
        omega
      minimal := fun t v ht hadj hlt => by
        have hst := hsteps' t ht
        simp only [Bool.and_eq_true, List.all_eq_true] at hst
        obtain ⟨m, hm, hmx, hmy⟩ := (fqLeaperAdj_iff_mem_offsets a b _ _).mp hadj
        have hcell := hst.2 m hm
        have hnn : (decide (((pathT.get t).1 : Int) + m.1 < 0) ||
                    decide (((pathT.get t).2 : Int) + m.2 < 0)) = false := by
          simp [show ¬(((pathT.get t).1 : Int) + m.1 < 0) by omega,
                show ¬(((pathT.get t).2 : Int) + m.2 < 0) by omega]
        rw [if_neg (by rw [hnn]; decide)] at hcell
        have hv_eq : (((pathT.get t).1 : Int) + m.1).toNat = v.1 ∧
                     (((pathT.get t).2 : Int) + m.2).toNat = v.2 := by
          rw [hmx, hmy]; exact ⟨Int.toNat_natCast v.1, Int.toNat_natCast v.2⟩
        have hv_pair : ((((pathT.get t).1 : Int) + m.1).toNat,
                        (((pathT.get t).2 : Int) + m.2).toNat) = v := Prod.ext hv_eq.1 hv_eq.2
        rw [hv_pair, if_pos hlt] at hcell
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
        exact ⟨stepT.get (fqIdx v), hcell.1, hcell.2⟩
      trapped := fun v hadj => by
        simp only [List.all_eq_true] at htrap
        obtain ⟨m, hm, hmx, hmy⟩ := (fqLeaperAdj_iff_mem_offsets a b _ _).mp hadj
        have hcell := htrap m hm
        have hnn : (decide (((pathT.get N).1 : Int) + m.1 < 0) ||
                    decide (((pathT.get N).2 : Int) + m.2 < 0)) = false := by
          simp [show ¬(((pathT.get N).1 : Int) + m.1 < 0) by omega,
                show ¬(((pathT.get N).2 : Int) + m.2 < 0) by omega]
        rw [if_neg (by rw [hnn]; decide)] at hcell
        have hv_pair : ((((pathT.get N).1 : Int) + m.1).toNat,
                        (((pathT.get N).2 : Int) + m.2).toNat) = v := by
          rw [hmx, hmy]; exact Prod.ext (Int.toNat_natCast v.1) (Int.toNat_natCast v.2)
        rw [hv_pair] at hcell
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
        exact ⟨stepT.get (fqIdx v), hcell.1, hcell.2⟩ }

end Stendhal
