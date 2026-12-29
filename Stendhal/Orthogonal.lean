import Stendhal.LFMIS

/-
Stendhal.Orthogonal

Complete classification of 1-player greedy spiral placement (LFMIS) for the infinite family of
orthogonal `(a, 0)`-leapers (Vazir `(1,0)`, Satrap `(2,0)`, Spehbed `(3,0)`, ...) for ALL `a ≥ 1`.

Main Theorem (`orth_eq_lfmis`):
For every `a ≥ 1` and every `(x, y) ∈ ℤ × ℤ`:
  `lfmis (leaperAdj a 0) (x, y) = true`
  iff `((x + ((a - 1) / 2 : Nat)) / a + (y + ((a - 1) / 2 : Nat)) / a) % 2 == 0`
  (using Euclidean division `Int.ediv`).
-/

namespace Stendhal

/-- Closed-form block-checkerboard predicate for the `(a, 0)` orthogonal leaper (`a ≥ 1`). -/
def orthPred (a : Nat) (p : Int × Int) : Bool :=
  let off : Int := ((a - 1) / 2 : Nat)
  ((p.1 + off) / (a : Int) + (p.2 + off) / (a : Int)) % 2 == 0

private theorem ediv_add_self (z : Int) (a : Nat) (ha : a ≥ 1) :
    (z + (a : Int)) / (a : Int) = z / (a : Int) + 1 := by
  have ha0 : (a : Int) ≠ 0 := by omega
  have h1 : z + (a : Int) = z + (a : Int) * 1 := by omega
  rw [h1, Int.add_mul_ediv_left z 1 ha0]

private theorem ediv_sub_self (z : Int) (a : Nat) (ha : a ≥ 1) :
    (z - (a : Int)) / (a : Int) = z / (a : Int) - 1 := by
  have h1 := ediv_add_self (z - (a : Int)) a ha
  have h2 : z - (a : Int) + (a : Int) = z := by omega
  rw [h2] at h1
  omega

/-- Independence of `orthPred a` for `leaperAdj a 0` (all `a ≥ 1`). -/
theorem orthPred_indep (a : Nat) (ha : a ≥ 1) :
    ∀ u v : Int × Int, orthPred a u = true → orthPred a v = true → ¬leaperAdj a 0 u v := by
  intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
  simp only [orthPred, beq_iff_eq] at hu hv
  unfold leaperAdj at hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hvy : vy = uy := by omega
    subst hvy
    rcases (by omega : vx = ux + (a : Int) ∨ vx = ux - (a : Int)) with hvx | hvx
    · subst hvx
      have hdiv : (ux + (a : Int) + ↑((a - 1) / 2)) / ↑a = (ux + ↑((a - 1) / 2)) / ↑a + 1 := by
        have heq : ux + (a : Int) + ↑((a - 1) / 2) = (ux + ↑((a - 1) / 2)) + (a : Int) := by omega
        rw [heq, ediv_add_self _ a ha]
      omega
    · subst hvx
      have hdiv : (ux - (a : Int) + ↑((a - 1) / 2)) / ↑a = (ux + ↑((a - 1) / 2)) / ↑a - 1 := by
        have heq : ux - (a : Int) + ↑((a - 1) / 2) = (ux + ↑((a - 1) / 2)) - (a : Int) := by omega
        rw [heq, ediv_sub_self _ a ha]
      omega
  · have hvx : vx = ux := by omega
    subst hvx
    rcases (by omega : vy = uy + (a : Int) ∨ vy = uy - (a : Int)) with hvy | hvy
    · subst hvy
      have hdiv : (uy + (a : Int) + ↑((a - 1) / 2)) / ↑a = (uy + ↑((a - 1) / 2)) / ↑a + 1 := by
        have heq : uy + (a : Int) + ↑((a - 1) / 2) = (uy + ↑((a - 1) / 2)) + (a : Int) := by omega
        rw [heq, ediv_add_self _ a ha]
      omega
    · subst hvy
      have hdiv : (uy - (a : Int) + ↑((a - 1) / 2)) / ↑a = (uy + ↑((a - 1) / 2)) / ↑a - 1 := by
        have heq : uy - (a : Int) + ↑((a - 1) / 2) = (uy + ↑((a - 1) / 2)) - (a : Int) := by omega
        rw [heq, ediv_sub_self _ a ha]
      omega

private theorem ediv_zero_iff (z : Int) (a : Nat) (ha : a ≥ 1) :
    (z + ((a - 1) / 2 : Nat)) / (a : Int) = 0 ↔
    -(((a - 1) / 2 : Nat) : Int) ≤ z ∧ z ≤ (a : Int) - 1 - (((a - 1) / 2 : Nat) : Int) := by
  have ha0 : (0 : Int) < (a : Int) := by omega
  constructor
  · intro h
    have hmod := Int.emod_add_ediv (z + ((a - 1) / 2 : Nat)) (a : Int)
    rw [h] at hmod
    have hge := Int.emod_nonneg (z + ((a - 1) / 2 : Nat)) (by omega : (a : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (z + ((a - 1) / 2 : Nat)) ha0
    omega
  · intro ⟨h1, h2⟩
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Backward domination of `orthPred a` for `leaperAdj a 0` (all `a ≥ 1`). -/
theorem orthPred_dom (a : Nat) (ha : a ≥ 1) :
    ∀ u : Int × Int, orthPred a u = false →
      ∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ leaperAdj a 0 v u ∧ orthPred a v = true := by
  intro ⟨x, y⟩ hu
  simp only [orthPred, beq_eq_false_iff_ne] at hu
  let off : Int := ((a - 1) / 2 : Nat)
  change ((x + off) / (a : Int) + (y + off) / (a : Int)) % 2 ≠ 0 at hu
  have hnotboth : ¬((x + off) / (a : Int) = 0 ∧ (y + off) / (a : Int) = 0) := by
    intro ⟨hx0, hy0⟩; rw [hx0, hy0] at hu; omega
  have hstep_pos_x : (x + off) / (a : Int) ≥ 1 → (x - (a : Int)).natAbs < x.natAbs := by
    intro hq
    have hge : x + off ≥ (a : Int) := by
      have := Int.emod_add_ediv (x + off) (a : Int)
      have := Int.emod_nonneg (x + off) (by omega : (a : Int) ≠ 0)
      have : (a : Int) * 1 ≤ (a : Int) * ((x + off) / (a : Int)) :=
        Int.mul_le_mul_of_nonneg_left hq (by omega)
      omega
    omega
  have hstep_pos_y : (y + off) / (a : Int) ≥ 1 → (y - (a : Int)).natAbs < y.natAbs := by
    intro hq
    have hge : y + off ≥ (a : Int) := by
      have := Int.emod_add_ediv (y + off) (a : Int)
      have := Int.emod_nonneg (y + off) (by omega : (a : Int) ≠ 0)
      have : (a : Int) * 1 ≤ (a : Int) * ((y + off) / (a : Int)) :=
        Int.mul_le_mul_of_nonneg_left hq (by omega)
      omega
    omega
  have hstep_neg_x : (x + off) / (a : Int) ≤ -1 → (x + (a : Int)).natAbs ≤ x.natAbs := by
    intro hq
    have hle : x + off < 0 := by
      have := Int.emod_add_ediv (x + off) (a : Int)
      have := Int.emod_lt_of_pos (x + off) (by omega : (0 : Int) < (a : Int))
      have : (a : Int) * ((x + off) / (a : Int)) ≤ (a : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hq (by omega)
      omega
    omega
  have hstep_neg_y : (y + off) / (a : Int) ≤ -1 → (y + (a : Int)).natAbs ≤ y.natAbs := by
    intro hq
    have hle : y + off < 0 := by
      have := Int.emod_add_ediv (y + off) (a : Int)
      have := Int.emod_lt_of_pos (y + off) (by omega : (0 : Int) < (a : Int))
      have : (a : Int) * ((y + off) / (a : Int)) ≤ (a : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hq (by omega)
      omega
    omega
  have hflip_x_sub : orthPred a (x - (a : Int), y) = true := by
    simp only [orthPred, beq_iff_eq]
    have heq : x - (a : Int) + off = (x + off) - (a : Int) := by omega
    change ((x - ↑a + off) / ↑a + (y + off) / ↑a) % 2 = 0
    rw [heq, ediv_sub_self _ a ha]; omega
  have hflip_x_add : orthPred a (x + (a : Int), y) = true := by
    simp only [orthPred, beq_iff_eq]
    have heq : x + (a : Int) + off = (x + off) + (a : Int) := by omega
    change ((x + ↑a + off) / ↑a + (y + off) / ↑a) % 2 = 0
    rw [heq, ediv_add_self _ a ha]; omega
  have hflip_y_sub : orthPred a (x, y - (a : Int)) = true := by
    simp only [orthPred, beq_iff_eq]
    have heq : y - (a : Int) + off = (y + off) - (a : Int) := by omega
    change ((x + off) / ↑a + (y - ↑a + off) / ↑a) % 2 = 0
    rw [heq, ediv_sub_self _ a ha]; omega
  have hflip_y_add : orthPred a (x, y + (a : Int)) = true := by
    simp only [orthPred, beq_iff_eq]
    have heq : y + (a : Int) + off = (y + off) + (a : Int) := by omega
    change ((x + off) / ↑a + (y + ↑a + off) / ↑a) % 2 = 0
    rw [heq, ediv_add_self _ a ha]; omega
  by_cases hxy : y.natAbs < x.natAbs
  · have hqx_ne : (x + off) / (a : Int) ≠ 0 := by
      intro hqx0
      have hxb := (ediv_zero_iff x a ha).mp hqx0
      have hqy0 := (ediv_zero_iff y a ha).mpr (by omega)
      exact hnotboth ⟨hqx0, hqy0⟩
    by_cases hqx_pos : (x + off) / (a : Int) ≥ 1
    · refine ⟨(x - (a : Int), y), spiralIdx_lt_of_shell_lt _ _ ?_, Or.inl ⟨by omega, by omega⟩, hflip_x_sub⟩
      have := hstep_pos_x hqx_pos; simp only [shell]; omega
    · have hqx_neg : (x + off) / (a : Int) ≤ -1 := by omega
      have hle := hstep_neg_x hqx_neg
      by_cases hlt : (x + (a : Int)).natAbs < x.natAbs
      · refine ⟨(x + (a : Int), y), spiralIdx_lt_of_shell_lt _ _ ?_, Or.inl ⟨by omega, by omega⟩, hflip_x_add⟩
        simp only [shell]; omega
      · refine ⟨(x + (a : Int), y), ?_, Or.inl ⟨by omega, by omega⟩, hflip_x_add⟩
        have hsh_u : shell (x, y) = x.natAbs := by simp only [shell]; omega
        have hsh_v : shell (x + (a : Int), y) = x.natAbs := by simp only [shell]; omega
        have hk1 : x.natAbs ≥ 1 := by omega
        have hx_eq : x = -(x.natAbs : Int) := by omega
        have hva : x + (a : Int) = (x.natAbs : Int) := by omega
        rw [spiralIdx_east hsh_v hk1 ⟨hva, by omega⟩,
            spiralIdx_west hsh_u hk1 (by omega) (by omega) hx_eq]
        have hsq1 := sq_two_k_minus_one x.natAbs hk1
        have hge := sq_two_k_ge x.natAbs hk1
        omega
  · by_cases hyx : x.natAbs < y.natAbs
    · have hqy_ne : (y + off) / (a : Int) ≠ 0 := by
        intro hqy0
        have hyb := (ediv_zero_iff y a ha).mp hqy0
        have hqx0 := (ediv_zero_iff x a ha).mpr (by omega)
        exact hnotboth ⟨hqx0, hqy0⟩
      by_cases hqy_pos : (y + off) / (a : Int) ≥ 1
      · refine ⟨(x, y - (a : Int)), spiralIdx_lt_of_shell_lt _ _ ?_, Or.inr ⟨by omega, by omega⟩, hflip_y_sub⟩
        have := hstep_pos_y hqy_pos; simp only [shell]; omega
      · have hqy_neg : (y + off) / (a : Int) ≤ -1 := by omega
        have hle := hstep_neg_y hqy_neg
        by_cases hlt : (y + (a : Int)).natAbs < y.natAbs
        · refine ⟨(x, y + (a : Int)), spiralIdx_lt_of_shell_lt _ _ ?_, Or.inr ⟨by omega, by omega⟩, hflip_y_add⟩
          simp only [shell]; omega
        · refine ⟨(x, y + (a : Int)), ?_, Or.inr ⟨by omega, by omega⟩, hflip_y_add⟩
          have hsh_u : shell (x, y) = y.natAbs := by simp only [shell]; omega
          have hsh_v : shell (x, y + (a : Int)) = y.natAbs := by simp only [shell]; omega
          have hk1 : y.natAbs ≥ 1 := by omega
          have hy_eq : y = -(y.natAbs : Int) := by omega
          have hva : y + (a : Int) = (y.natAbs : Int) := by omega
          rw [spiralIdx_north hsh_v hk1 (by omega) hva,
              spiralIdx_south hsh_u hk1 (by omega) (by omega) (by omega)]
          have hge := sq_two_k_ge y.natAbs hk1
          omega
    · have hne_xy : x ≠ y := by intro heq; subst heq; apply hu; omega
      rcases (by omega : (x > 0 ∧ y = -x) ∨ (y > 0 ∧ x = -y)) with ⟨hxpos, hyneg⟩ | ⟨hypos, hxneg⟩
      · by_cases hqx_pos : (x + off) / (a : Int) ≥ 1
        · refine ⟨(x - (a : Int), y), ?_, Or.inl ⟨by omega, by omega⟩, hflip_x_sub⟩
          have hlt := hstep_pos_x hqx_pos
          have hsh_u : shell (x, y) = x.natAbs := by simp only [shell]; omega
          have hsh_v : shell (x - (a : Int), y) = x.natAbs := by simp only [shell]; omega
          have hk1 : x.natAbs ≥ 1 := by omega
          rw [spiralIdx_south hsh_v hk1 (by omega) (by omega) (by omega),
              spiralIdx_south hsh_u hk1 (by omega) (by omega) (by omega)]
          omega
        · have hqy_neg : (y + off) / (a : Int) ≤ -1 := by
            have hqx0 : (x + off) / (a : Int) = 0 := by
              have hge0 : 0 ≤ (x + off) / (a : Int) := Int.ediv_nonneg (by omega) (by omega)
              omega
            have hqy_le0 : (y + off) / (a : Int) ≤ 0 := by
              by_cases hneg : y + off < 0
              · exact Int.le_of_lt (Int.ediv_neg_of_neg_of_pos hneg (by omega))
              · have := Int.ediv_eq_zero_of_lt (by omega) (by omega : y + off < (a : Int)); omega
            omega
          refine ⟨(x, y + (a : Int)), ?_, Or.inr ⟨by omega, by omega⟩, hflip_y_add⟩
          have hle := hstep_neg_y hqy_neg
          have hsh_u : shell (x, y) = x.natAbs := by simp only [shell]; omega
          have hsh_v : shell (x, y + (a : Int)) = x.natAbs := by simp only [shell]; omega
          have hk1 : x.natAbs ≥ 1 := by omega
          rw [spiralIdx_east hsh_v hk1 ⟨by omega, by omega⟩,
              spiralIdx_south hsh_u hk1 (by omega) (by omega) (by omega)]
          have hsq1 := sq_two_k_minus_one x.natAbs hk1
          have hge := sq_two_k_ge x.natAbs hk1
          omega
      · have hqx_neg : (x + off) / (a : Int) ≤ -1 := by
          by_cases h0 : (x + off) / (a : Int) = 0
          · exfalso
            have hxb := (ediv_zero_iff x a ha).mp h0
            have hqy0 := (ediv_zero_iff y a ha).mpr (by omega)
            exact hnotboth ⟨h0, hqy0⟩
          · by_cases hneg : x + off < 0
            · have := Int.ediv_neg_of_neg_of_pos hneg (by omega : (0 : Int) < (a : Int))
              omega
            · exfalso; exact h0 (Int.ediv_eq_zero_of_lt (by omega) (by omega : x + off < (a : Int)))
        have hle := hstep_neg_x hqx_neg
        refine ⟨(x + (a : Int), y), ?_, Or.inl ⟨by omega, by omega⟩, hflip_x_add⟩
        have hsh_u : shell (x, y) = y.natAbs := by simp only [shell]; omega
        have hsh_v : shell (x + (a : Int), y) = y.natAbs := by simp only [shell]; omega
        have hk1 : y.natAbs ≥ 1 := by omega
        by_cases hne : x + (a : Int) = (y.natAbs : Int)
        · rw [spiralIdx_east hsh_v hk1 ⟨hne, by omega⟩,
              spiralIdx_north hsh_u hk1 (by omega) (by omega)]
          have hsq1 := sq_two_k_minus_one y.natAbs hk1
          have hge := sq_two_k_ge y.natAbs hk1
          omega
        · rw [spiralIdx_north hsh_v hk1 (by omega) (by omega),
              spiralIdx_north hsh_u hk1 (by omega) (by omega)]
          omega

/-- **Theorem B (Complete Classification of Orthogonal `(a, 0)`-Leapers):**
For every `a ≥ 1`, the spiral LFMIS of the `(a, 0)`-leaper equals `orthPred a` at every
lattice point `(x, y) ∈ ℤ × ℤ`. -/
theorem orth_eq_lfmis (a : Nat) (ha : a ≥ 1) :
    ∀ p : Int × Int, lfmis (leaperAdj a 0) p = orthPred a p :=
  lfmis_unique (leaperAdj a 0) (orthPred a) (orthPred_indep a ha) (orthPred_dom a ha)

/-- Exact density `1/2` involution: shifting by `(a, 0)` complements `orthPred a` everywhere,
so every `2a × 2a` fundamental cell has exact occupancy `2a^2 / (4a^2) = 1/2`. -/
theorem orthPred_shift_neg (a : Nat) (ha : a ≥ 1) (x y : Int) :
    orthPred a (x + (a : Int), y) = !orthPred a (x, y) := by
  have hx : (x + (a : Int) + ((a - 1) / 2 : Nat)) / (a : Int) =
            (x + ((a - 1) / 2 : Nat)) / (a : Int) + 1 := by
    have h1 : x + (a : Int) + ((a - 1) / 2 : Nat) = (x + ((a - 1) / 2 : Nat)) + (a : Int) := by omega
    rw [h1, ediv_add_self _ a ha]
  unfold orthPred
  dsimp only
  rw [hx]
  cases h : ((x + ↑((a - 1) / 2)) / ↑a + (y + ↑((a - 1) / 2)) / ↑a) % 2 == 0
  · simp only [beq_eq_false_iff_ne] at h
    simp only [Bool.not_false, beq_iff_eq]; omega
  · simp only [beq_iff_eq] at h
    simp only [Bool.not_true, beq_eq_false_iff_ne]; omega

/-- Exact `(2a, 2a)` periodicity of `orthPred a` on `ℤ × ℤ`. -/
theorem orthPred_periodic (a : Nat) (ha : a ≥ 1) (x y : Int) :
    orthPred a (x + 2 * (a : Int), y) = orthPred a (x, y) ∧
    orthPred a (x, y + 2 * (a : Int)) = orthPred a (x, y) := by
  have hy : (y + (a : Int) + ((a - 1) / 2 : Nat)) / (a : Int) =
            (y + ((a - 1) / 2 : Nat)) / (a : Int) + 1 := by
    have h1 : y + (a : Int) + ((a - 1) / 2 : Nat) = (y + ((a - 1) / 2 : Nat)) + (a : Int) := by omega
    rw [h1, ediv_add_self _ a ha]
  have hy_neg : ∀ y' : Int, orthPred a (x, y' + (a : Int)) = !orthPred a (x, y') := by
    intro y'
    have hy' : (y' + (a : Int) + ((a - 1) / 2 : Nat)) / (a : Int) =
               (y' + ((a - 1) / 2 : Nat)) / (a : Int) + 1 := by
      have h1 : y' + (a : Int) + ((a - 1) / 2 : Nat) = (y' + ((a - 1) / 2 : Nat)) + (a : Int) := by omega
      rw [h1, ediv_add_self _ a ha]
    unfold orthPred; dsimp only; rw [hy']
    cases h : ((x + ↑((a - 1) / 2)) / ↑a + (y' + ↑((a - 1) / 2)) / ↑a) % 2 == 0
    · simp only [beq_eq_false_iff_ne] at h
      simp only [Bool.not_false, beq_iff_eq]; omega
    · simp only [beq_iff_eq] at h
      simp only [Bool.not_true, beq_eq_false_iff_ne]; omega
  constructor
  · have h1 : x + 2 * (a : Int) = (x + (a : Int)) + (a : Int) := by omega
    rw [h1, orthPred_shift_neg a ha, orthPred_shift_neg a ha, Bool.not_not]
  · have h2 : y + 2 * (a : Int) = (y + (a : Int)) + (a : Int) := by omega
    rw [h2, hy_neg, hy_neg, Bool.not_not]

end Stendhal
