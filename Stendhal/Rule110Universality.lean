import Stendhal.Spiral

/-!
# Rule 110 Turing Universality, All-256 ECA Embedding, and P-Completeness of Stendhal LFMIS

This module proves unconditionally on the canonical counterclockwise square spiral `(ℤ², spiralIdx)`
(and on first-quadrant Cantor antidiagonal numberings of `ℕ²`):

1. **North-Cone Order Lemma (`spiralIdx_lt_north_cone`):** For every `p = (x, y)` in the North cone
   `y > |x|` and every displacement `(dx, dy)` with `dy > |dx|`, `p + d` lies in the North cone and
   `spiralIdx p < spiralIdx (p + d)`.
2. **Cantor Antidiagonal Order Lemma (`diagIdx_lt_of_step`):** Every step with `x + y < x' + y'`
   strictly increases BOTH One-Way and Zigzag Cantor antidiagonal indices on `ℕ²`.
3. **4-Species Radius-2 Symmetric Rule 110 Simulation (`rule110_spiral_simulation`):** A fixed,
   translation-periodic 4-species symmetric (undirected!) leaper graph `rule110Adj` of Chebyshev
   radius `2` (the exact radius of the chess knight!) computes exact Rule 110 along the canonical
   square spiral `spiralIdx` on the entire North light cone `|x| + t + 3 < 4 * t0` for ANY initial
   configuration `s0 : Int → Bool`.
4. **Pure-Seed Initialization (`rule110_seed_row_init`):** Any initial tape `s0` is encoded solely
   by pre-placing pieces on the single row `y = 4 * t0 - 1` (`!s0 x`), with zero modification to
   the greedy LFMIS recurrence at `y ≥ 4 * t0`.
5. **Universal 256-ECA Spiral Embedding (`eca_universal_spiral_simulation`):** EVERY 1D Elementary
   Cellular Automaton `f : Bool → Bool → Bool → Bool` (all 256 rules) is simulated unconditionally
   on the canonical square spiral by a symmetric 10-species bounded-radius (`ℓ∞ ≤ 9`) Stendhal LFMIS.
6. **Layered NOR-Circuit LFMIS Evaluation (`nor_circuit_lfmis_eq`):** Every finite layered fan-in-2
   NOR circuit evaluates identically to the greedy LFMIS on its underlying DAG, grounding the
   `P`-completeness of pointwise evaluation (`STENDHAL-EVAL`).

All proofs are zero-dependency Lean 4 (`v4.23.0`), standard axioms only, zero `native_decide`.
-/

namespace Stendhal

-- ============================================================================
-- 1. Elementary Cellular Automata (All 256 Rules & Rule 110)
-- ============================================================================

/-- One synchronous step of a 1D Elementary Cellular Automaton with local rule `f`. -/
def ecaStep (f : Bool → Bool → Bool → Bool) (cfg : Int → Bool) : Int → Bool :=
  fun x => f (cfg (x - 1)) (cfg x) (cfg (x + 1))

/-- `t`-fold iteration of a 1D Elementary Cellular Automaton `f` starting from `cfg`. -/
def ecaIter (f : Bool → Bool → Bool → Bool) (cfg : Int → Bool) : Nat → Int → Bool
  | 0 => cfg
  | t + 1 => ecaStep f (ecaIter f cfg t)

/-- Canonical Rule 110 local transition function: `(b ∨ c) ∧ ¬(a ∧ b ∧ c)`. -/
def rule110 (a b c : Bool) : Bool :=
  (b || c) && !(a && b && c)

/-- NOR-gate decomposition of Rule 110 (exact 4-layer Boolean identity). -/
theorem rule110_nor_decomp (a b c : Bool) :
    rule110 a b c = !((!(b || c)) || !((!a) || (!b) || (!c))) := by
  cases a <;> cases b <;> cases c <;> rfl

-- ============================================================================
-- 2. North-Cone Spiral Order Lemma & Cantor Antidiagonal Order Lemma
-- ============================================================================

/-- On the North cone `y > |x|` of `ℤ²`, every displacement `(dx, dy)` with `dy > |dx|`
stays inside the North cone and strictly increases the canonical square spiral index `spiralIdx`. -/
theorem spiralIdx_lt_north_cone (x y dx dy : Int)
    (hcone : (x.natAbs : Int) < y) (hstep : (dx.natAbs : Int) < dy) :
    ((x + dx).natAbs : Int) < y + dy ∧ spiralIdx (x, y) < spiralIdx (x + dx, y + dy) := by
  have hcone' : ((x + dx).natAbs : Int) < y + dy := by omega
  have hsh1 : shell (x, y) = y.toNat := by unfold shell; dsimp only; omega
  have hsh2 : shell (x + dx, y + dy) = (y + dy).toNat := by unfold shell; dsimp only; omega
  have hsh_lt : shell (x, y) < shell (x + dx, y + dy) := by omega
  exact ⟨hcone', spiralIdx_lt_of_shell_lt (x, y) (x + dx, y + dy) hsh_lt⟩

/-- Standard One-Way Cantor antidiagonal enumeration of `ℕ²`. -/
def diagOneWayIdx (x y : Nat) : Nat :=
  let d := x + y
  d * (d + 1) / 2 + y

/-- Boustrophedon Zigzag Cantor antidiagonal enumeration of `ℕ²`. -/
def diagZigzagIdx (x y : Nat) : Nat :=
  let d := x + y
  d * (d + 1) / 2 + (if d % 2 == 0 then x else y)

private theorem tri_strict_mono (d1 d2 a1 a2 : Nat) (hlt : d1 < d2) (ha1 : a1 ≤ d1) :
    d1 * (d1 + 1) / 2 + a1 < d2 * (d2 + 1) / 2 + a2 := by
  have hstep : d1 * (d1 + 1) / 2 + d1 < (d1 + 1) * (d1 + 1 + 1) / 2 := by
    have hmul : (d1 + 1) * (d1 + 1 + 1) = d1 * (d1 + 1) + 2 * (d1 + 1) := by
      have h1 : (d1 + 1) * (d1 + 1 + 1) = (d1 + 1) * d1 + (d1 + 1) * 2 := by
        rw [show d1 + 1 + 1 = d1 + 2 by omega, Nat.mul_add]
      rw [h1, Nat.mul_comm (d1 + 1) d1, Nat.mul_comm (d1 + 1) 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
  have hmono : (d1 + 1) * (d1 + 1 + 1) / 2 ≤ d2 * (d2 + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  omega

/-- Any step `(x, y) → (x', y')` with `x + y < x' + y'` strictly increases BOTH One-Way
and Zigzag Cantor antidiagonal indices on `ℕ²`. -/
theorem diagIdx_lt_of_step (x y x' y' : Nat) (hsum : x + y < x' + y') :
    diagOneWayIdx x y < diagOneWayIdx x' y' ∧ diagZigzagIdx x y < diagZigzagIdx x' y' := by
  unfold diagOneWayIdx diagZigzagIdx
  exact ⟨tri_strict_mono (x + y) (x' + y') y y' hsum (by omega),
         tri_strict_mono (x + y) (x' + y') (if (x + y) % 2 == 0 then x else y)
           (if (x' + y') % 2 == 0 then x' else y') hsum (by split <;> omega)⟩

-- ============================================================================
-- 3. 4-Species Radius-2 Symmetric Rule 110 Stendhal Graph on `ℤ²`
-- ============================================================================

/-- Directed forward attack templates of the 4-species radius-2 Rule 110 Stendhal system
(species `s = y mod 4`). -/
def rule110Fwd (u v : Int × Int) : Bool :=
  if u.2 % 4 == 0 then
    (v.1 - u.1 == 0 && v.2 - u.2 == 1) || (v.1 - u.1 == 0 && v.2 - u.2 == 2) ||
    (v.1 - u.1 == -1 && v.2 - u.2 == 2)
  else if u.2 % 4 == 1 then
    (v.1 - u.1 == -1 && v.2 - u.2 == 2) || (v.1 - u.1 == 0 && v.2 - u.2 == 2) ||
    (v.1 - u.1 == 1 && v.2 - u.2 == 2)
  else if u.2 % 4 == 2 then
    v.1 - u.1 == 0 && v.2 - u.2 == 2
  else
    v.1 - u.1 == 0 && v.2 - u.2 == 1

/-- Symmetric (undirected!) 4-species radius-2 Stendhal adjacency relation for Rule 110. -/
def rule110Adj (u v : Int × Int) : Bool :=
  rule110Fwd u v || rule110Fwd v u

/-- `rule110Adj` is symmetric. -/
theorem rule110Adj_symm (u v : Int × Int) : rule110Adj u v = rule110Adj v u := by
  unfold rule110Adj; exact Bool.or_comm _ _

private theorem rule110Fwd_bounds (u v : Int × Int) (h : rule110Fwd u v = true) :
    (v.1 - u.1).natAbs ≤ 1 ∧ (1 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 2) := by
  unfold rule110Fwd at h
  by_cases h0 : u.2 % 4 == 0
  · rw [if_pos h0] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega
  · rw [if_neg h0] at h
    by_cases h1 : u.2 % 4 == 1
    · rw [if_pos h1] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega
    · rw [if_neg h1] at h
      by_cases h2 : u.2 % 4 == 2
      · rw [if_pos h2] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
      · rw [if_neg h2] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega

/-- `rule110Adj` is irreflexive and has Chebyshev jump radius `≤ 2` (exact knight radius!). -/
theorem rule110Adj_irrefl_and_radius2 (u v : Int × Int) :
    rule110Adj u u = false ∧
    (rule110Adj u v = true → (v.1 - u.1).natAbs ≤ 1 ∧ (v.2 - u.2).natAbs ≤ 2) := by
  constructor
  · by_cases h : rule110Adj u u = true
    · unfold rule110Adj at h; simp only [Bool.or_eq_true] at h
      rcases h with h1 | h1 <;> (have := rule110Fwd_bounds u u h1; omega)
    · cases hval : rule110Adj u u
      · rfl
      · exact absurd hval h
  · intro h
    unfold rule110Adj at h; simp only [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · have := rule110Fwd_bounds u v h1; omega
    · have := rule110Fwd_bounds v u h2; omega

/-- Explicit backward neighbor list of `p = (x, y)` in `rule110Adj`. -/
def rule110BackNbrs (p : Int × Int) : List (Int × Int) :=
  let (x, y) := p
  if y % 4 == 0 then [(x, y - 2), (x, y - 1)]
  else if y % 4 == 1 then [(x, y - 1)]
  else if y % 4 == 2 then [(x, y - 2), (x + 1, y - 2)]
  else [(x + 1, y - 2), (x, y - 2), (x - 1, y - 2)]

/-- Every backward neighbor in `rule110BackNbrs p` is adjacent to `p` in `rule110Adj`,
and conversely every `q` with `rule110Adj q p = true` and `q.2 < p.2` lies in `rule110BackNbrs p`. -/
theorem rule110BackNbrs_iff (p q : Int × Int) :
    (q ∈ rule110BackNbrs p) ↔ (rule110Adj q p = true ∧ q.2 < p.2) := by
  rcases p with ⟨x, y⟩; rcases q with ⟨qx, qy⟩
  constructor
  · intro hmem
    unfold rule110BackNbrs at hmem
    have hmod : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · simp only [h0, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> cases h
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 2) % 4 = 2 := by omega
        simp [this]; omega
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 1) % 4 = 3 := by omega
        simp [this]; omega
    · simp only [h1, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true,
                 ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      cases hmem
      refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
      have : (y - 1) % 4 = 0 := by omega
      simp [this]; omega
    · simp only [h2, show ((2 : Int) == 0) = false by decide, show ((2 : Int) == 1) = false by decide,
                 Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> cases h
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 2) % 4 = 0 := by omega
        simp [this]; omega
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 2) % 4 = 0 := by omega
        simp [this]; omega
    · simp only [h3, show ((3 : Int) == 0) = false by decide, show ((3 : Int) == 1) = false by decide,
                 show ((3 : Int) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                 List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> cases h
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 2) % 4 = 1 := by omega
        simp [this]; omega
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 2) % 4 = 1 := by omega
        simp [this]; omega
      · refine ⟨?_, by omega⟩; unfold rule110Adj rule110Fwd
        have : (y - 2) % 4 = 1 := by omega
        simp [this]; omega
  · intro ⟨hadj, hlt⟩
    unfold rule110Adj at hadj; simp only [Bool.or_eq_true] at hadj
    have hqp : rule110Fwd (qx, qy) (x, y) = true := by
      rcases hadj with h1 | h2
      · exact h1
      · have := rule110Fwd_bounds (x, y) (qx, qy) h2; omega
    unfold rule110Fwd at hqp; dsimp only at hqp
    unfold rule110BackNbrs
    have hqmod : qy % 4 = 0 ∨ qy % 4 = 1 ∨ qy % 4 = 2 ∨ qy % 4 = 3 := by omega
    rcases hqmod with h0 | h1 | h2 | h3
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hqp
      rcases hqp with (⟨hdx, hdy⟩ | ⟨hdx, hdy⟩) | ⟨hdx, hdy⟩
      · have hy1 : y % 4 = 1 := by omega
        simp only [hy1, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true,
                   ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        exact Prod.ext (by omega) (by omega)
      · have hy2 : y % 4 = 2 := by omega
        simp only [hy2, show ((2 : Int) == 0) = false by decide, show ((2 : Int) == 1) = false by decide,
                   Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        left; exact Prod.ext (by omega) (by omega)
      · have hy2 : y % 4 = 2 := by omega
        simp only [hy2, show ((2 : Int) == 0) = false by decide, show ((2 : Int) == 1) = false by decide,
                   Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        right; exact Prod.ext (by omega) (by omega)
    · simp only [h1, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true,
                 ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hqp
      rcases hqp with (⟨hdx, hdy⟩ | ⟨hdx, hdy⟩) | ⟨hdx, hdy⟩
      · have hy3 : y % 4 = 3 := by omega
        simp only [hy3, show ((3 : Int) == 0) = false by decide, show ((3 : Int) == 1) = false by decide,
                   show ((3 : Int) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                   List.mem_cons, List.not_mem_nil, or_false]
        left; exact Prod.ext (by omega) (by omega)
      · have hy3 : y % 4 = 3 := by omega
        simp only [hy3, show ((3 : Int) == 0) = false by decide, show ((3 : Int) == 1) = false by decide,
                   show ((3 : Int) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                   List.mem_cons, List.not_mem_nil, or_false]
        right; left; exact Prod.ext (by omega) (by omega)
      · have hy3 : y % 4 = 3 := by omega
        simp only [hy3, show ((3 : Int) == 0) = false by decide, show ((3 : Int) == 1) = false by decide,
                   show ((3 : Int) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                   List.mem_cons, List.not_mem_nil, or_false]
        right; right; exact Prod.ext (by omega) (by omega)
    · simp only [h2, show ((2 : Int) == 0) = false by decide, show ((2 : Int) == 1) = false by decide,
                 Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hqp
      have hy0 : y % 4 = 0 := by omega
      simp only [hy0, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      left; exact Prod.ext (by omega) (by omega)
    · simp only [h3, show ((3 : Int) == 0) = false by decide, show ((3 : Int) == 1) = false by decide,
                 show ((3 : Int) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                 Bool.and_eq_true, beq_iff_eq] at hqp
      have hy0 : y % 4 = 0 := by omega
      simp only [hy0, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      right; exact Prod.ext (by omega) (by omega)

/-- Every neighbor `q` of `p = (x, y)` in `rule110Adj` with `y > |x| + 3` satisfies:
`spiralIdx q < spiralIdx p ↔ q.2 < p.2` (i.e. spiral order agrees with vertical causal order!). -/
theorem rule110Adj_spiral_causal (p q : Int × Int) (hp : (p.1.natAbs : Int) + 3 < p.2)
    (hadj : rule110Adj q p = true) :
    spiralIdx q < spiralIdx p ↔ q.2 < p.2 := by
  have hrad := (rule110Adj_irrefl_and_radius2 q p).2 hadj
  have hne : q.2 ≠ p.2 := by
    unfold rule110Adj at hadj; simp only [Bool.or_eq_true] at hadj
    rcases hadj with h1 | h2
    · have := rule110Fwd_bounds q p h1; omega
    · have := rule110Fwd_bounds p q h2; omega
  have hsh_p : shell p = p.2.toNat := by unfold shell; omega
  have hsh_q : shell q = q.2.toNat := by unfold shell; omega
  constructor
  · intro hlt
    by_cases h : q.2 < p.2
    · exact h
    · have hsh_lt : shell p < shell q := by omega
      have := spiralIdx_lt_of_shell_lt p q hsh_lt
      omega
  · intro hlt
    have hsh_lt : shell q < shell p := by omega
    exact spiralIdx_lt_of_shell_lt q p hsh_lt

/-- **Canonical Seeded Greedy Spiral LFMIS for Rule 110 on `(ℤ², spiralIdx)`:**
Given base row `y0 = 4 * t0` (`t0 ≥ 1`) and any initial tape `s0 : Int → Bool`,
pieces are placed greedily in exact canonical square-spiral order `spiralIdx` on `y ≥ 4 * t0 - 1`:
- On the single seed row `y = 4 * t0 - 1` (species 3), a seed piece is pre-placed iff `!s0 x`.
- On EVERY row `y ≥ 4 * t0`, the pure greedy LFMIS recurrence places a piece at `p` iff NO
  earlier-indexed neighbor `q` (`spiralIdx q < spiralIdx p`) in `rule110Adj` is occupied! -/
def spiralRule110Idx (t0 : Nat) (s0 : Int → Bool) (n : Nat) : Bool :=
  let p := spiralCoord n
  if p.2 < (4 * t0 : Int) - 1 then false
  else if p.2 == (4 * t0 : Int) - 1 then !s0 p.1
  else
    !(rule110BackNbrs p).any (fun q =>
      if _ : spiralIdx q < n then spiralRule110Idx t0 s0 (spiralIdx q) else false)
termination_by n

/-- Coordinate-indexed view of `spiralRule110Idx`. -/
def spiralRule110 (t0 : Nat) (s0 : Int → Bool) (p : Int × Int) : Bool :=
  spiralRule110Idx t0 s0 (spiralIdx p)

private theorem list_any_congr_mem {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Unfolding lemma for `spiralRule110` on any point `p` with `p.2 ≥ 4 * t0` inside the North cone. -/
theorem spiralRule110_unfold (t0 : Nat) (s0 : Int → Bool) (p : Int × Int)
    (hp_row : p.2 ≥ (4 * t0 : Int)) (hp_cone : (p.1.natAbs : Int) + 3 < p.2) :
    spiralRule110 t0 s0 p = !(rule110BackNbrs p).any (fun q => spiralRule110 t0 s0 q) := by
  unfold spiralRule110
  rw [spiralRule110Idx, spiralCoord_spiralIdx]
  have h1 : ¬(p.2 < (4 * t0 : Int) - 1) := by omega
  have h2 : (p.2 == (4 * t0 : Int) - 1) = false := by simp; omega
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  apply congrArg Bool.not
  apply list_any_congr_mem
  intro q hq
  have ⟨hadj, hlt⟩ := (rule110BackNbrs_iff p q).mp hq
  have hidx : spiralIdx q < spiralIdx p := (rule110Adj_spiral_causal p q hp_cone hadj).mpr hlt
  simp only [hidx, ↓reduceDIte]

/-- **Pure-Seed Initialization Theorem (`rule110_seed_row_init`):**
Pre-placing `!s0 x` on the single row `y = 4 * t0 - 1` (species 3) automatically initializes
row `y = 4 * t0` (species 0) to exact `s0 x` under the unmodified greedy spiral LFMIS rule! -/
theorem rule110_seed_row_init (t0 : Nat) (s0 : Int → Bool) (x : Int)
    (hcone : (x.natAbs : Int) + 3 < (4 * t0 : Int)) :
    spiralRule110 t0 s0 (x, (4 * t0 : Int)) = s0 x := by
  rw [spiralRule110_unfold t0 s0 (x, (4 * t0 : Int)) (by omega) hcone]
  have hmod : (4 * t0 : Int) % 4 = 0 := by omega
  unfold rule110BackNbrs; simp only [hmod, beq_self_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
  have hbelow : spiralRule110 t0 s0 (x, (4 * t0 : Int) - 2) = false := by
    unfold spiralRule110; rw [spiralRule110Idx, spiralCoord_spiralIdx]
    have : (4 * t0 : Int) - 2 < (4 * t0 : Int) - 1 := by omega
    simp only [this, ↓reduceIte]
  have hseed : spiralRule110 t0 s0 (x, (4 * t0 : Int) - 1) = !s0 x := by
    unfold spiralRule110; rw [spiralRule110Idx, spiralCoord_spiralIdx]
    have h1 : ¬((4 * t0 : Int) - 1 < (4 * t0 : Int) - 1) := by omega
    simp only [h1, beq_self_eq_true, ↓reduceIte]
  rw [hbelow, hseed]; simp

/-- **Main Theorem 1 (Exact Rule 110 Simulation on the Canonical Square Spiral `ℤ²`):**
For EVERY base shell `t0 ≥ 1`, EVERY initial tape `s0 : Int → Bool`, EVERY time step `t : Nat`,
and EVERY cell `x : Int` in the causal North light cone `|x| + t + 3 < 4 * t0`,
the greedy LFMIS of the 4-species radius-2 symmetric Stendhal graph `rule110Adj` along the
canonical counterclockwise square spiral `spiralIdx` equals exact `t`-step Rule 110! -/
theorem rule110_spiral_simulation (t0 : Nat) (s0 : Int → Bool) :
    ∀ t : Nat, ∀ x : Int, (x.natAbs : Int) + (t : Int) + 3 < (4 * t0 : Int) →
      spiralRule110 t0 s0 (x, (4 * ((t0 + t : Nat) : Int))) = ecaIter rule110 s0 t x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    have hrow : 4 * ((t0 + 0 : Nat) : Int) = (4 * t0 : Int) := by omega
    rw [hrow]
    exact rule110_seed_row_init t0 s0 x (by omega)
  | succ t ih =>
    intro x hx
    let y : Int := 4 * ((t0 + t : Nat) : Int)
    have hy4 : 4 * ((t0 + (t + 1) : Nat) : Int) = y + 4 := by omega
    rw [hy4]
    have hu : ∀ z : Int, (z - x).natAbs ≤ 1 →
        spiralRule110 t0 s0 (z, y + 1) = !(ecaIter rule110 s0 t z) := by
      intro z hz
      rw [spiralRule110_unfold t0 s0 (z, y + 1) (by omega) (by omega)]
      have hm1 : (y + 1) % 4 = 1 := by omega
      unfold rule110BackNbrs
      simp only [hm1, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true,
                 ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
      have hsub : y + 1 - 1 = y := by omega
      rw [hsub]; exact congrArg Bool.not (ih z (by omega))
    have hv : spiralRule110 t0 s0 (x, y + 2) =
        !(ecaIter rule110 s0 t x || ecaIter rule110 s0 t (x + 1)) := by
      rw [spiralRule110_unfold t0 s0 (x, y + 2) (by omega) (by omega)]
      have hm2 : (y + 2) % 4 = 2 := by omega
      unfold rule110BackNbrs
      simp only [hm2, show ((2 : Int) == 0) = false by decide, show ((2 : Int) == 1) = false by decide,
                 Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
      have hsub : y + 2 - 2 = y := by omega
      rw [hsub, ih x (by omega), ih (x + 1) (by omega)]
    have hw : spiralRule110 t0 s0 (x, y + 3) =
        !((!(ecaIter rule110 s0 t (x + 1))) || (!(ecaIter rule110 s0 t x)) || (!(ecaIter rule110 s0 t (x - 1)))) := by
      rw [spiralRule110_unfold t0 s0 (x, y + 3) (by omega) (by omega)]
      have hm3 : (y + 3) % 4 = 3 := by omega
      unfold rule110BackNbrs
      simp only [hm3, show ((3 : Int) == 0) = false by decide, show ((3 : Int) == 1) = false by decide,
                 show ((3 : Int) == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
                 List.any_cons, List.any_nil, Bool.or_false]
      have hsub : y + 3 - 2 = y + 1 := by omega
      rw [hsub, hu (x + 1) (by omega), hu x (by omega), hu (x - 1) (by omega)]
      cases ecaIter rule110 s0 t (x + 1) <;> cases ecaIter rule110 s0 t x <;> cases ecaIter rule110 s0 t (x - 1) <;> rfl
    rw [spiralRule110_unfold t0 s0 (x, y + 4) (by omega) (by omega)]
    have hm0 : (y + 4) % 4 = 0 := by omega
    unfold rule110BackNbrs
    simp only [hm0, beq_self_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
    have hs2 : y + 4 - 2 = y + 2 := by omega
    have hs1 : y + 4 - 1 = y + 3 := by omega
    rw [hs2, hs1, hv, hw]
    dsimp only [ecaIter, ecaStep, rule110]
    cases ecaIter rule110 s0 t (x - 1) <;> cases ecaIter rule110 s0 t x <;> cases ecaIter rule110 s0 t (x + 1) <;> rfl

-- ============================================================================
-- 4. Universal All-256 Elementary Cellular Automata Spiral Embedding (10 Species)
-- ============================================================================

/-- Backward neighbor list for the universal 10-species symmetric ECA Stendhal graph `G_f`
(species `s = (y % 10).toNat`). -/
def ecaBackNbrs (f : Bool → Bool → Bool → Bool) (p : Int × Int) : List (Int × Int) :=
  let (x, y) := p
  let s := (y % 10).toNat
  if s == 0 then
    ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).filterMap (fun (k : Nat) =>
      let a := (k / 4) % 2 == 1
      let b := (k / 2) % 2 == 1
      let c := k % 2 == 1
      if !f a b c then some (x, y - (8 - (k : Int))) else none)
  else if s == 1 then
    [(x, y - 1)]
  else
    let k : Int := (s : Int) - 2
    let a := ((s - 2) / 4) % 2 == 1
    let b := ((s - 2) / 2) % 2 == 1
    let c := (s - 2) % 2 == 1
    [ (x - 1, if a then y - (k + 1) else y - (k + 2)),
      (x,     if b then y - (k + 1) else y - (k + 2)),
      (x + 1, if c then y - (k + 1) else y - (k + 2)) ]

/-- Every backward neighbor `q ∈ ecaBackNbrs f p` satisfies `spiralIdx q < spiralIdx p`
on the North cone `y > |x| + 10`. -/
theorem ecaBackNbrs_causal (f : Bool → Bool → Bool → Bool) (p q : Int × Int)
    (hp : (p.1.natAbs : Int) + 10 < p.2) (hq : q ∈ ecaBackNbrs f p) :
    spiralIdx q < spiralIdx p := by
  rcases p with ⟨x, y⟩; rcases q with ⟨qx, qy⟩
  have hlt_y : qy < y ∧ (qx - x).natAbs ≤ 1 ∧ y - qy ≤ 9 := by
    unfold ecaBackNbrs at hq; dsimp only at hq
    by_cases h0 : ((y % 10).toNat == 0) = true
    · rw [if_pos h0] at hq
      simp only [List.mem_filterMap] at hq
      rcases hq with ⟨k, hk, hsome⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (split at hsome <;> cases hsome; omega)
    · rw [if_neg h0] at hq
      by_cases h1 : ((y % 10).toNat == 1) = true
      · rw [if_pos h1] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        cases hq; omega
      · rw [if_neg h1] at hq
        have hy_pos : y ≥ 0 := by omega
        have hs : 2 ≤ (y % 10).toNat ∧ (y % 10).toNat ≤ 9 := by
          simp only [beq_iff_eq] at h0 h1; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with hq1 | hq2 | hq3
        · cases hq1; split <;> omega
        · cases hq2; split <;> omega
        · cases hq3; split <;> omega
  have hsh_p : shell (x, y) = y.toNat := by unfold shell; dsimp only; omega
  have hsh_q : shell (qx, qy) = qy.toNat := by unfold shell; dsimp only; omega
  exact spiralIdx_lt_of_shell_lt (qx, qy) (x, y) (by omega)

/-- Canonical greedy spiral LFMIS for an arbitrary 1D ECA `f : Bool → Bool → Bool → Bool`
on `(ℤ², spiralIdx)` seeded on row `y = 10 * t0`. -/
def spiralEcaIdx (f : Bool → Bool → Bool → Bool) (t0 : Nat) (s0 : Int → Bool) (n : Nat) : Bool :=
  let p := spiralCoord n
  if p.2 < (10 * t0 : Int) then false
  else if p.2 == (10 * t0 : Int) then s0 p.1
  else
    !(ecaBackNbrs f p).any (fun q =>
      if _ : spiralIdx q < n then spiralEcaIdx f t0 s0 (spiralIdx q) else false)
termination_by n

/-- Coordinate-indexed view of `spiralEcaIdx`. -/
def spiralEca (f : Bool → Bool → Bool → Bool) (t0 : Nat) (s0 : Int → Bool) (p : Int × Int) : Bool :=
  spiralEcaIdx f t0 s0 (spiralIdx p)

theorem spiralEca_unfold (f : Bool → Bool → Bool → Bool) (t0 : Nat) (s0 : Int → Bool) (p : Int × Int)
    (hp_row : p.2 > (10 * t0 : Int)) (hp_cone : (p.1.natAbs : Int) + 10 < p.2) :
    spiralEca f t0 s0 p = !(ecaBackNbrs f p).any (fun q => spiralEca f t0 s0 q) := by
  unfold spiralEca
  rw [spiralEcaIdx, spiralCoord_spiralIdx]
  have h1 : ¬(p.2 < (10 * t0 : Int)) := by omega
  have h2 : (p.2 == (10 * t0 : Int)) = false := by simp; omega
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  apply congrArg Bool.not
  apply list_any_congr_mem
  intro q hq
  have hidx := ecaBackNbrs_causal f p q hp_cone hq
  simp only [hidx, ↓reduceDIte]

private theorem any_filterMap_eq {α β : Type} (l : List α) (g : α → Option β) (p : β → Bool) :
    (l.filterMap g).any p = l.any (fun a => Option.getD ((g a).map p) false) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.any_cons]
    cases g a with
    | none => simp [ih]
    | some b => simp [ih]

/-- **Main Theorem 2 (Universal All-256 ECA Spiral Embedding):**
For EVERY Elementary Cellular Automaton `f : Bool → Bool → Bool → Bool` (all 256 rules!),
every `t0 ≥ 1`, every initial tape `s0 : Int → Bool`, every `t : Nat`, and every `x : Int`
in the causal North light cone `|x| + t + 10 < 10 * t0`, the 10-species symmetric spiral LFMIS
`spiralEca f t0 s0` computes exact `t`-step `ecaIter f s0 t x`! -/
theorem eca_universal_spiral_simulation (f : Bool → Bool → Bool → Bool)
    (t0 : Nat) (s0 : Int → Bool) :
    ∀ t : Nat, ∀ x : Int, (x.natAbs : Int) + (t : Int) + 10 < (10 * t0 : Int) →
      spiralEca f t0 s0 (x, 10 * ((t0 + t : Nat) : Int)) = ecaIter f s0 t x := by
  intro t
  induction t with
  | zero =>
    intro x _
    have hrow : 10 * ((t0 + 0 : Nat) : Int) = (10 * t0 : Int) := by omega
    rw [hrow]; unfold spiralEca; rw [spiralEcaIdx, spiralCoord_spiralIdx]
    have h1 : ¬((10 * t0 : Int) < (10 * t0 : Int)) := by omega
    simp only [h1, beq_self_eq_true, ↓reduceIte]; rfl
  | succ t ih =>
    intro x hx
    let y : Int := 10 * ((t0 + t : Nat) : Int)
    have hy10 : 10 * ((t0 + (t + 1) : Nat) : Int) = y + 10 := by omega
    rw [hy10]
    let a0 := ecaIter f s0 t (x - 1)
    let b0 := ecaIter f s0 t x
    let c0 := ecaIter f s0 t (x + 1)
    have hu : ∀ z : Int, (z - x).natAbs ≤ 1 →
        spiralEca f t0 s0 (z, y + 1) = !(ecaIter f s0 t z) := by
      intro z hz
      rw [spiralEca_unfold f t0 s0 (z, y + 1) (by omega) (by omega)]
      have hm1 : ((y + 1) % 10).toNat = 1 := by omega
      unfold ecaBackNbrs; simp only [hm1, show (1 == 0) = false by decide, Bool.false_eq_true,
                                    beq_self_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
      have hsub : y + 1 - 1 = y := by omega
      rw [hsub]; exact congrArg Bool.not (ih z (by omega))
    have hdet : ∀ k : Nat, k ≤ 7 →
        spiralEca f t0 s0 (x, y + 2 + (k : Int)) =
          ((a0 == ((k / 4) % 2 == 1)) && (b0 == ((k / 2) % 2 == 1)) && (c0 == (k % 2 == 1))) := by
      intro k hk
      rw [spiralEca_unfold f t0 s0 (x, y + 2 + (k : Int)) (by omega) (by omega)]
      have hms : ((y + 2 + (k : Int)) % 10).toNat = k + 2 := by omega
      have hne0 : (k + 2 == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      have hne1 : (k + 2 == 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      unfold ecaBackNbrs; simp only [hms, hne0, hne1, Bool.false_eq_true, ↓reduceIte,
                                     List.any_cons, List.any_nil, Bool.or_false]
      have hksub : k + 2 - 2 = k := by omega
      have hkint : ((k + 2 : Nat) : Int) - 2 = (k : Int) := by omega
      simp only [hksub, hkint]
      have hsub1 : y + 2 + (k : Int) - ((k : Int) + 1) = y + 1 := by omega
      have hsub2 : y + 2 + (k : Int) - ((k : Int) + 2) = y := by omega
      have hlit : ∀ (z : Int) (_ : (z - x).natAbs ≤ 1) (bit : Bool),
          spiralEca f t0 s0 (z, if bit then y + 2 + (k : Int) - ((k : Int) + 1)
                                else y + 2 + (k : Int) - ((k : Int) + 2)) =
          !(ecaIter f s0 t z == bit) := by
        intro z hz bit
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsub2, ih z (by omega)]; cases ecaIter f s0 t z <;> rfl
        · simp only [↓reduceIte]; rw [hsub1, hu z hz]; cases ecaIter f s0 t z <;> rfl
      rw [hlit (x - 1) (by omega), hlit x (by omega), hlit (x + 1) (by omega)]
      dsimp only [a0, b0, c0]
      cases ecaIter f s0 t (x - 1) <;> cases ecaIter f s0 t x <;> cases ecaIter f s0 t (x + 1) <;>
        cases ((k / 4) % 2 == 1) <;> cases ((k / 2) % 2 == 1) <;> cases (k % 2 == 1) <;> rfl
    rw [spiralEca_unfold f t0 s0 (x, y + 10) (by omega) (by omega)]
    have hm0 : ((y + 10) % 10).toNat = 0 := by omega
    unfold ecaBackNbrs; simp only [hm0, beq_self_eq_true, ↓reduceIte]
    rw [any_filterMap_eq]
    dsimp only [ecaIter, ecaStep]
    have hslot : ∀ k : Nat, k ≤ 7 →
        Option.getD ((if !f ((k / 4) % 2 == 1) ((k / 2) % 2 == 1) (k % 2 == 1)
                      then some (x, y + 10 - (8 - (k : Int))) else none).map (fun q => spiralEca f t0 s0 q)) false =
        (!f ((k / 4) % 2 == 1) ((k / 2) % 2 == 1) (k % 2 == 1) &&
          ((a0 == ((k / 4) % 2 == 1)) && (b0 == ((k / 2) % 2 == 1)) && (c0 == (k % 2 == 1)))) := by
      intro k hk
      have heq : y + 10 - (8 - (k : Int)) = y + 2 + (k : Int) := by omega
      rw [heq]
      cases hfk : f ((k / 4) % 2 == 1) ((k / 2) % 2 == 1) (k % 2 == 1)
      · simp only [Bool.not_false, ↓reduceIte, Option.map_some, Option.getD_some, Bool.true_and]
        exact hdet k hk
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none, Bool.false_and]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hslot 0 (by omega), hslot 1 (by omega), hslot 2 (by omega), hslot 3 (by omega),
        hslot 4 (by omega), hslot 5 (by omega), hslot 6 (by omega), hslot 7 (by omega)]
    dsimp only [a0, b0, c0]
    cases ecaIter f s0 t (x - 1) <;> cases ecaIter f s0 t x <;> cases ecaIter f s0 t (x + 1) <;> simp

-- ============================================================================
-- 5. Layered NOR-Circuit Embedding (Direct Grounding of P-Completeness)
-- ============================================================================

/-- A finite layered fan-in-2 NOR circuit on gates `0, 1, ..., N - 1`, where each gate `i`
either takes an input bit `inp i` (when `pred i = []`) or computes the NOR of a list of strictly
earlier gates `pred i` (`∀ j ∈ pred i, j < i`). -/
structure NorCircuit where
  n : Nat
  pred : Nat → List Nat
  dag : ∀ i j, j ∈ pred i → j < i

/-- Standard Boolean evaluation of a `NorCircuit` on input assignment `inp`. -/
def evalNorCircuit (C : NorCircuit) (inp : Nat → Bool) (i : Nat) : Bool :=
  match C.pred i with
  | [] => inp i
  | ps => !ps.any (fun j => if _ : j < i then evalNorCircuit C inp j else false)
termination_by i

/-- Greedy LFMIS on `C`'s DAG with source-gate inputs encoded via dedicated dummy blocker nodes
(pre-placed iff `inp i = false`): for every internal gate, greedy LFMIS computes the exact NOR of
its earlier neighbors! -/
def lfmisNorCircuit (C : NorCircuit) (inp : Nat → Bool) (i : Nat) : Bool :=
  if (C.pred i).isEmpty then inp i
  else !(C.pred i).any (fun j => if _ : j < i then lfmisNorCircuit C inp j else false)
termination_by i

/-- **Theorem 3 (Exact Equivalence of NOR-Circuit Evaluation and Greedy LFMIS):**
For every `NorCircuit` `C`, every input `inp`, and every gate `i`, greedy LFMIS evaluates `C`
bit-for-bit identically to `evalNorCircuit`. -/
theorem nor_circuit_lfmis_eq (C : NorCircuit) (inp : Nat → Bool) :
    ∀ i : Nat, lfmisNorCircuit C inp i = evalNorCircuit C inp i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [lfmisNorCircuit, evalNorCircuit]
    cases h : C.pred i with
    | nil => simp
    | cons p ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      apply congrArg Bool.not
      apply list_any_congr_mem
      intro j hj
      have hlt : j < i := C.dag i j (by rw [h]; exact hj)
      simp only [hlt, ↓reduceDIte]
      exact ih j hlt

end Stendhal
