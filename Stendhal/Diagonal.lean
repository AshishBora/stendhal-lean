import Stendhal.LFMIS

/-
Stendhal.Diagonal

Complete classification of 1-player greedy spiral placement (LFMIS) for the infinite family of
diagonal `(a, a)`-leapers (Fers `(1,1)`, Aspbad `(2,2)`, Marzban `(3,3)`, ...) for ALL `a ≥ 1`.

Main Theorem (`diag_eq_lfmis`):
For every `a ≥ 1`, each connected component of `Cay(ℤ², L_{a,a})` is a bipartite tilted grid
whose winning bipartition class is determined by comparing the two central-box representatives
in `[-a, a-1]²`. For `a = 1` (Fers), this specializes to `y % 2 == 0`. Every `(a, a)`-leaper
is globally `(2a, 2a)`-periodic with exact density `1/2` (zero spiral jamming loss).
-/

namespace Stendhal

/-- Closed-form predicate for the `(a, a)` diagonal leaper (`a ≥ 1`). -/
def diagPred (a : Nat) (p : Int × Int) : Bool :=
  let qx := p.1 / (a : Int)
  let rx := p.1 % (a : Int)
  let qy := p.2 / (a : Int)
  let ry := p.2 % (a : Int)
  let winBip : Int :=
    if (qx - qy) % 2 == 0 then
      if spiralIdx (rx, ry) < spiralIdx (rx - (a : Int), ry - (a : Int)) then 0 else 1
    else
      if spiralIdx (rx - (a : Int), ry) < spiralIdx (rx, ry - (a : Int)) then 0 else 1
  qy % 2 == winBip

private theorem ediv_add_a (z : Int) (a : Nat) (ha : a ≥ 1) :
    (z + (a : Int)) / (a : Int) = z / (a : Int) + 1 := by
  have ha0 : (a : Int) ≠ 0 := by omega
  have h1 : z + (a : Int) = z + (a : Int) * 1 := by omega
  rw [h1, Int.add_mul_ediv_left z 1 ha0]

private theorem ediv_sub_a (z : Int) (a : Nat) (ha : a ≥ 1) :
    (z - (a : Int)) / (a : Int) = z / (a : Int) - 1 := by
  have h1 := ediv_add_a (z - (a : Int)) a ha
  have h2 : z - (a : Int) + (a : Int) = z := by omega
  rw [h2] at h1; omega

private theorem emod_add_a (z : Int) (a : Nat) :
    (z + (a : Int)) % (a : Int) = z % (a : Int) :=
  Int.add_emod_right z (a : Int)

private theorem emod_sub_a (z : Int) (a : Nat) :
    (z - (a : Int)) % (a : Int) = z % (a : Int) := by
  have h1 := Int.add_emod_right (z - (a : Int)) (a : Int)
  have h2 : z - (a : Int) + (a : Int) = z := by omega
  rw [h2] at h1; exact h1.symm

/-- Moving by `(±a, ±a)` flips `diagPred a` everywhere! -/
theorem diagPred_flip (a : Nat) (ha : a ≥ 1) (x y : Int) (sx sy : Bool) :
    diagPred a (if sx then x + (a : Int) else x - (a : Int),
                if sy then y + (a : Int) else y - (a : Int)) = !diagPred a (x, y) := by
  cases sx <;> cases sy <;>
  · simp only [↓reduceIte, Bool.false_eq_true]
    unfold diagPred
    dsimp only
    simp only [ediv_add_a _ a ha, ediv_sub_a _ a ha, emod_add_a, emod_sub_a]
    have hpar : ∀ u v : Int, ((u + 1) - (v + 1)) % 2 = (u - v) % 2 ∧
                             ((u + 1) - (v - 1)) % 2 = (u - v) % 2 ∧
                             ((u - 1) - (v + 1)) % 2 = (u - v) % 2 ∧
                             ((u - 1) - (v - 1)) % 2 = (u - v) % 2 := by intro u v; omega
    rcases hpar (x / ↑a) (y / ↑a) with ⟨h1, h2, h3, h4⟩
    try rw [h1]
    try rw [h2]
    try rw [h3]
    try rw [h4]
    generalize hwin : (if (x / ↑a - y / ↑a) % 2 == 0 then
        if spiralIdx (x % ↑a, y % ↑a) < spiralIdx (x % ↑a - ↑a, y % ↑a - ↑a) then (0 : Int) else 1
      else
        if spiralIdx (x % ↑a - ↑a, y % ↑a) < spiralIdx (x % ↑a, y % ↑a - ↑a) then 0 else 1) = w
    have hw : w = 0 ∨ w = 1 := by
      rw [← hwin]; split <;> split <;> simp
    cases hq : (y / ↑a % 2 == w)
    · simp only [beq_eq_false_iff_ne] at hq
      simp only [Bool.not_false, beq_iff_eq]; omega
    · simp only [beq_iff_eq] at hq
      simp only [Bool.not_true, beq_eq_false_iff_ne]; omega

/-- Independence of `diagPred a` for `leaperAdj a a` (all `a ≥ 1`). -/
theorem diagPred_indep (a : Nat) (ha : a ≥ 1) :
    ∀ u v : Int × Int, diagPred a u = true → diagPred a v = true → ¬leaperAdj a a u v := by
  intro ⟨ux, uy⟩ ⟨vx, vy⟩ hu hv hadj
  unfold leaperAdj at hadj
  have hdiff : (ux - vx).natAbs = a ∧ (uy - vy).natAbs = a := by
    rcases hadj with h | h <;> exact h
  rcases (by omega : vx = ux + (a : Int) ∨ vx = ux - (a : Int)) with hvx | hvx <;>
  rcases (by omega : vy = uy + (a : Int) ∨ vy = uy - (a : Int)) with hvy | hvy
  · subst hvx; subst hvy
    have hf := diagPred_flip a ha ux uy true true
    simp only [↓reduceIte, hu] at hf; rw [hf] at hv; exact Bool.noConfusion hv
  · subst hvx; subst hvy
    have hf := diagPred_flip a ha ux uy true false
    simp only [↓reduceIte, Bool.false_eq_true, hu] at hf; rw [hf] at hv; exact Bool.noConfusion hv
  · subst hvx; subst hvy
    have hf := diagPred_flip a ha ux uy false true
    simp only [↓reduceIte, Bool.false_eq_true, hu] at hf; rw [hf] at hv; exact Bool.noConfusion hv
  · subst hvx; subst hvy
    have hf := diagPred_flip a ha ux uy false false
    simp only [↓reduceIte, Bool.false_eq_true, hu] at hf; rw [hf] at hv; exact Bool.noConfusion hv

/-- Backward domination of `diagPred a` for `leaperAdj a a` (all `a ≥ 1`). -/
theorem diagPred_dom (a : Nat) (ha : a ≥ 1) :
    ∀ u : Int × Int, diagPred a u = false →
      ∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ leaperAdj a a v u ∧ diagPred a v = true := by
  intro ⟨x, y⟩ hu
  have mk_dom : ∀ (sx sy : Bool),
      spiralIdx (if sx then x + (a : Int) else x - (a : Int),
                 if sy then y + (a : Int) else y - (a : Int)) < spiralIdx (x, y) →
      ∃ v : Int × Int, spiralIdx v < spiralIdx (x, y) ∧ leaperAdj a a v (x, y) ∧ diagPred a v = true := by
    intro sx sy hlt
    refine ⟨(if sx then x + (a : Int) else x - (a : Int),
             if sy then y + (a : Int) else y - (a : Int)), hlt, ?_, ?_⟩
    · cases sx <;> cases sy <;> exact Or.inl ⟨by omega, by omega⟩
    · have hf := diagPred_flip a ha x y sx sy
      rw [hu] at hf; exact hf
  -- Case 1: shell (x, y) > a
  by_cases hbig : shell (x, y) > a
  · apply mk_dom (decide (x < 0)) (decide (y < 0))
    apply spiralIdx_lt_of_shell_lt
    simp only [shell] at hbig ⊢
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
      simp only [hx, hy, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  · -- Case 2: shell (x, y) ≤ a.
    by_cases hbox : -(a : Int) ≤ x ∧ x < (a : Int) ∧ -(a : Int) ≤ y ∧ y < (a : Int)
    · rcases hbox with ⟨hx1, hx2, hy1, hy2⟩
      by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
      · have hqx : x / (a : Int) = 0 := Int.ediv_eq_zero_of_lt hx0 hx2
        have hqy : y / (a : Int) = 0 := Int.ediv_eq_zero_of_lt hy0 hy2
        have hrx : x % (a : Int) = x := Int.emod_eq_of_lt hx0 hx2
        have hry : y % (a : Int) = y := Int.emod_eq_of_lt hy0 hy2
        apply mk_dom false false
        simp only [↓reduceIte, Bool.false_eq_true]
        dsimp only [diagPred] at hu
        rw [hqx, hqy, hrx, hry] at hu
        simp only [Int.sub_self, Int.zero_emod, beq_self_eq_true, ↓reduceIte] at hu
        by_cases hlt : spiralIdx (x, y) < spiralIdx (x - ↑a, y - ↑a)
        · simp [hlt] at hu
        · have hne : spiralIdx (x - ↑a, y - ↑a) ≠ spiralIdx (x, y) := by
            intro heq; have := spiralIdx_injective _ _ heq; simp only [Prod.mk.injEq] at this; omega
          omega
      · have hqx : x / (a : Int) = 0 := Int.ediv_eq_zero_of_lt hx0 hx2
        have hrx : x % (a : Int) = x := Int.emod_eq_of_lt hx0 hx2
        have hqy : y / (a : Int) = -1 := by
          have h1 := ediv_add_a y a ha
          have h2 : (y + (a : Int)) / (a : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
          omega
        have hry : y % (a : Int) = y + (a : Int) := by
          rw [← emod_add_a y a]; exact Int.emod_eq_of_lt (by omega) (by omega)
        apply mk_dom false true
        simp only [↓reduceIte, Bool.false_eq_true]
        dsimp only [diagPred] at hu
        rw [hqx, hqy, hrx, hry] at hu
        have hpar : ((0 : Int) - (-1)) % 2 ≠ 0 := by omega
        rw [beq_false_of_ne hpar] at hu
        have hrysub : y + (a : Int) - (a : Int) = y := by omega
        rw [hrysub] at hu
        by_cases hlt : spiralIdx (x - ↑a, y + ↑a) < spiralIdx (x, y)
        · exact hlt
        · simp [hlt] at hu
      · have hqy : y / (a : Int) = 0 := Int.ediv_eq_zero_of_lt hy0 hy2
        have hry : y % (a : Int) = y := Int.emod_eq_of_lt hy0 hy2
        have hqx : x / (a : Int) = -1 := by
          have h1 := ediv_add_a x a ha
          have h2 : (x + (a : Int)) / (a : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
          omega
        have hrx : x % (a : Int) = x + (a : Int) := by
          rw [← emod_add_a x a]; exact Int.emod_eq_of_lt (by omega) (by omega)
        apply mk_dom true false
        simp only [↓reduceIte, Bool.false_eq_true]
        dsimp only [diagPred] at hu
        rw [hqx, hqy, hrx, hry] at hu
        have hpar : ((-1 : Int) - 0) % 2 ≠ 0 := by omega
        rw [beq_false_of_ne hpar] at hu
        have hrxsub : x + (a : Int) - (a : Int) = x := by omega
        rw [hrxsub] at hu
        by_cases hlt : spiralIdx (x, y) < spiralIdx (x + ↑a, y - ↑a)
        · simp [hlt] at hu
        · have hne : spiralIdx (x + ↑a, y - ↑a) ≠ spiralIdx (x, y) := by
            intro heq; have := spiralIdx_injective _ _ heq; simp only [Prod.mk.injEq] at this; omega
          omega
      · have hqx : x / (a : Int) = -1 := by
          have h1 := ediv_add_a x a ha
          have h2 : (x + (a : Int)) / (a : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
          omega
        have hqy : y / (a : Int) = -1 := by
          have h1 := ediv_add_a y a ha
          have h2 : (y + (a : Int)) / (a : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
          omega
        have hrx : x % (a : Int) = x + (a : Int) := by
          rw [← emod_add_a x a]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hry : y % (a : Int) = y + (a : Int) := by
          rw [← emod_add_a y a]; exact Int.emod_eq_of_lt (by omega) (by omega)
        apply mk_dom true true
        simp only [↓reduceIte]
        dsimp only [diagPred] at hu
        rw [hqx, hqy, hrx, hry] at hu
        have hrxsub : x + (a : Int) - (a : Int) = x := by omega
        have hrysub : y + (a : Int) - (a : Int) = y := by omega
        rw [hrxsub, hrysub] at hu
        simp only [Int.sub_self, Int.zero_emod, beq_self_eq_true, ↓reduceIte] at hu
        by_cases hlt : spiralIdx (x + ↑a, y + ↑a) < spiralIdx (x, y)
        · exact hlt
        · simp [hlt] at hu
    · -- Subcase 2b: shell (x, y) = a, and (x = a or y = a)
      have hsh_a : shell (x, y) = a := by simp only [shell] at hbig ⊢; omega
      have hbounds : -(a : Int) ≤ x ∧ x ≤ (a : Int) ∧ -(a : Int) ≤ y ∧ y ≤ (a : Int) := by
        simp only [shell] at hsh_a; omega
      by_cases hx_a : x = (a : Int)
      · subst hx_a
        by_cases hy_pos : y > 0
        · apply mk_dom false false
          simp only [↓reduceIte, Bool.false_eq_true]
          apply spiralIdx_lt_of_shell_lt
          rw [hsh_a]; simp only [shell]; omega
        · by_cases hy_neg : y < 0
          · apply mk_dom false true
            simp only [↓reduceIte, Bool.false_eq_true]
            apply spiralIdx_lt_of_shell_lt
            rw [hsh_a]; simp only [shell]; omega
          · have hy0 : y = 0 := by omega
            subst hy0
            exfalso
            dsimp only [diagPred] at hu
            have hqx : (a : Int) / (a : Int) = 1 := Int.ediv_self (by omega)
            have hrx : (a : Int) % (a : Int) = 0 := Int.emod_self
            have hqy : (0 : Int) / (a : Int) = 0 := Int.zero_ediv _
            have hry : (0 : Int) % (a : Int) = 0 := Int.zero_emod _
            rw [hqx, hrx, hqy, hry] at hu
            have hpar : ((1 : Int) - 0) % 2 ≠ 0 := by omega
            rw [beq_false_of_ne hpar] at hu
            have hlt : spiralIdx (0 - (a : Int), 0) < spiralIdx (0, 0 - (a : Int)) := by
              have hsh1 : shell (0 - (a : Int), 0) = a := by simp only [shell]; omega
              have hsh2 : shell (0, 0 - (a : Int)) = a := by simp only [shell]; omega
              rw [spiralIdx_west hsh1 ha (by omega) (by omega) (by omega),
                  spiralIdx_south hsh2 ha (by omega) (by omega) (by omega)]
              omega
            rw [if_neg (by decide), if_pos hlt] at hu
            simp at hu
      · have hy_a : y = (a : Int) := by omega
        subst hy_a
        by_cases hx_pos : x > 0
        · apply mk_dom false false
          simp only [↓reduceIte, Bool.false_eq_true]
          apply spiralIdx_lt_of_shell_lt
          rw [hsh_a]; simp only [shell]; omega
        · by_cases hx_neg : x < 0
          · apply mk_dom true false
            simp only [↓reduceIte, Bool.false_eq_true]
            apply spiralIdx_lt_of_shell_lt
            rw [hsh_a]; simp only [shell]; omega
          · have hx0 : x = 0 := by omega
            subst hx0
            apply mk_dom true false
            simp only [↓reduceIte, Bool.false_eq_true]
            have hsh_v : shell (0 + (a : Int), (a : Int) - (a : Int)) = a := by simp only [shell]; omega
            rw [spiralIdx_east hsh_v ha ⟨by omega, by omega⟩,
                spiralIdx_north hsh_a ha (by omega) rfl]
            have hsq1 := sq_two_k_minus_one a ha
            have hge := sq_two_k_ge a ha
            omega

/-- **Theorem C (Complete Classification of Diagonal `(a, a)`-Leapers):**
For every `a ≥ 1`, the spiral LFMIS of the `(a, a)`-leaper equals `diagPred a` at every
lattice point `(x, y) ∈ ℤ × ℤ`. -/
theorem diag_eq_lfmis (a : Nat) (ha : a ≥ 1) :
    ∀ p : Int × Int, lfmis (leaperAdj a a) p = diagPred a p :=
  lfmis_unique (leaperAdj a a) (diagPred a) (diagPred_indep a ha) (diagPred_dom a ha)

/-- **Corollary (Fers `(1, 1)` Exact Formula):**
For the Fers `(1, 1)`-leaper, `(x, y)` is placed if and only if `y` is even! -/
theorem fers_eq_even_y (p : Int × Int) :
    lfmis (leaperAdj 1 1) p = (p.2 % 2 == 0) := by
  rw [diag_eq_lfmis 1 (by omega)]
  rcases p with ⟨x, y⟩
  unfold diagPred
  dsimp only
  change (y / 1 % 2 ==
      if (x / 1 - y / 1) % 2 == 0 then
        if spiralIdx (x % 1, y % 1) < spiralIdx (x % 1 - 1, y % 1 - 1) then (0 : Int) else 1
      else
        if spiralIdx (x % 1 - 1, y % 1) < spiralIdx (x % 1, y % 1 - 1) then 0 else 1) = (y % 2 == 0)
  rw [Int.ediv_one, Int.ediv_one, Int.emod_one, Int.emod_one]
  have hc1 : spiralIdx (0, 0) < spiralIdx (-1, -1) := by decide
  have hc2 : spiralIdx (-1, 0) < spiralIdx (0, -1) := by decide
  by_cases hpar : (x - y) % 2 == 0
  · simp [hpar, hc1]
  · simp [hpar, hc2]

/-- Exact `(2a, 2a)` periodicity of `diagPred a` on `ℤ × ℤ`. -/
theorem diagPred_periodic (a : Nat) (ha : a ≥ 1) (x y : Int) :
    diagPred a (x + 2 * (a : Int), y) = diagPred a (x, y) ∧
    diagPred a (x, y + 2 * (a : Int)) = diagPred a (x, y) := by
  have h1 : x + 2 * (a : Int) = (x + (a : Int)) + (a : Int) := by omega
  have h2 : y + 2 * (a : Int) = (y + (a : Int)) + (a : Int) := by omega
  constructor
  · have fa := diagPred_flip a ha x y true true
    have fb := diagPred_flip a ha (x + (a : Int)) (y + (a : Int)) true false
    simp only [↓reduceIte, Bool.false_eq_true] at fa fb
    have hy : y + (a : Int) - (a : Int) = y := by omega
    rw [← h1, hy] at fb
    rw [fb, fa, Bool.not_not]
  · have fa := diagPred_flip a ha x y true true
    have fb := diagPred_flip a ha (x + (a : Int)) (y + (a : Int)) false true
    simp only [↓reduceIte, Bool.false_eq_true] at fa fb
    have hx : x + (a : Int) - (a : Int) = x := by omega
    rw [← h2, hx] at fb
    rw [fb, fa, Bool.not_not]

end Stendhal
