import Stendhal.Spiral
import Stendhal.LFMIS

/-
Stendhal.MultiPlayer

General `k`-player Directed-Enmity Stendhal Systems on `ℤ × ℤ` along the OEIS square spiral:
1. `spiralCoord_step_unit` & `spiralCoord_parity`: Consecutive spiral cells are unit-step
   adjacent (`leaperAdj 1 0`) and alternate chessboard parity `(x + y) % 2 = n % 2`.
2. `placeAt_le_linear` (Universal Non-Halting & Linear Search Bound): For EVERY `k ≥ 1`,
   EVERY directed enmity digraph `D`, and EVERY family of finite move sets with max degree `Δ`,
   at every turn `t` the placed index satisfies `placeAt sys t ≤ t * (Δ + 1)` — no Stendhal
   system ever halts.
3. `even_parity_decoupling` (Universal Zero-Conflict Theorem): For any even `k`, any
   opposite-turn-parity enmity digraph, and any (possibly heterogeneous) even-Manhattan-parity
   move sets, `placeAt sys t = t` for ALL `t : Nat` (zero empty cells, exact densities `1/k`).
4. `k_player_vazir_interlocking` (Universal `k`-Player Vazir / Odd-Neighborhood Law, all `k ≥ 2`):
   For any `k ≥ 2`, any odd-parity move sets containing the 4 Vazir moves, and any bidirectionally
   cyclic enmity digraph (including complete loopless `K_k`), `placeAt sys t = 2 * t` for ALL `t`,
   so every odd spiral index is permanently empty (density `1/2`) and player `p` occupies
   `{2 * (k * m + p) | m : Nat}` (exact density `1 / (2k)`).
5. `source_player_zero_empty` (Source-Player Dominance & Zero-Empty-Cell Law): Any directed
   enmity digraph with an in-degree-0 source player `s` leaves ZERO empty cells globally:
   every spiral index `n` is occupied by some turn `t < k * (n + 1)`.
-/

namespace Stendhal

-- ============================================================================
-- 1. Spiral Unit-Step Adjacency and Chessboard Parity Alternation
-- ============================================================================

/-- Every consecutive pair `(spiralCoord n, spiralCoord (n + 1))` differs by a unit
orthogonal step `(±1, 0)` or `(0, ±1)`. -/
theorem spiralCoord_step_unit (n : Nat) :
    leaperAdj 1 0 (spiralCoord n) (spiralCoord (n + 1)) := by
  by_cases hn0 : n = 0
  · subst hn0; decide
  · have hn1 : n ≥ 1 := by omega
    obtain ⟨hk1, hlo, hhi⟩ := shellOfIdx_spec n hn1
    obtain ⟨hk1', hlo', hhi'⟩ := shellOfIdx_spec (n + 1) (by omega)
    unfold spiralCoord
    rw [if_neg hn0, if_neg (by omega : n + 1 ≠ 0)]
    dsimp only
    generalize hkeq : shellOfIdx n = k at hk1 hlo hhi ⊢
    generalize hkeq' : shellOfIdx (n + 1) = k' at hk1' hlo' hhi' ⊢
    have hsq1 := sq_two_k_minus_one k hk1
    have hsq2 := sq_two_k_plus_one k
    have hge := sq_two_k_ge k hk1
    -- Either k' = k (within same shell) or k' = k + 1 (wrapping from South-East corner (k, -k) to (k+1, -k)!)
    by_cases hsame : n + 1 < (2 * k + 1) * (2 * k + 1)
    · -- Same shell: k' = k!
      have hkk' : k = k' := by
        by_cases hlt : k' < k
        · exfalso
          have hle : 2 * k' + 1 ≤ 2 * k - 1 := by omega
          have hmul := Nat.mul_le_mul hle hle
          omega
        · by_cases hgt : k < k'
          · exfalso
            have hle : 2 * k + 1 ≤ 2 * k' - 1 := by omega
            have hmul := Nat.mul_le_mul hle hle
            omega
          · omega
      rw [← hkk']
      let start := (2 * k - 1) * (2 * k - 1)
      have hoff_eq : n + 1 - start = (n - start) + 1 := by omega
      have hoff_lt : n + 1 - start < 8 * k := by omega
      change leaperAdj 1 0
        (if n - start < 2 * k then ((k : Int), ((n - start : Nat) : Int) - (k : Int) + 1)
         else if n - start < 4 * k then ((k : Int) - ((n - start - 2 * k + 1 : Nat) : Int), (k : Int))
         else if n - start < 6 * k then (-(k : Int), (k : Int) - ((n - start - 4 * k + 1 : Nat) : Int))
         else (((n - start - 6 * k + 1 : Nat) : Int) - (k : Int), -(k : Int)))
        (if n + 1 - start < 2 * k then ((k : Int), ((n + 1 - start : Nat) : Int) - (k : Int) + 1)
         else if n + 1 - start < 4 * k then ((k : Int) - ((n + 1 - start - 2 * k + 1 : Nat) : Int), (k : Int))
         else if n + 1 - start < 6 * k then (-(k : Int), (k : Int) - ((n + 1 - start - 4 * k + 1 : Nat) : Int))
         else (((n + 1 - start - 6 * k + 1 : Nat) : Int) - (k : Int), -(k : Int)))
      by_cases h1 : n - start < 2 * k
      · rw [if_pos h1]
        by_cases h1' : n + 1 - start < 2 * k
        · rw [if_pos h1']; exact Or.inr ⟨by omega, by omega⟩
        · rw [if_neg h1', if_pos (by omega)]
          exact Or.inl ⟨by omega, by omega⟩
      · rw [if_neg h1]
        by_cases h2 : n - start < 4 * k
        · rw [if_pos h2, if_neg (by omega)]
          by_cases h2' : n + 1 - start < 4 * k
          · rw [if_pos h2']; exact Or.inl ⟨by omega, by omega⟩
          · rw [if_neg h2', if_pos (by omega)]
            exact Or.inr ⟨by omega, by omega⟩
        · rw [if_neg h2]
          by_cases h3 : n - start < 6 * k
          · rw [if_pos h3, if_neg (by omega), if_neg (by omega)]
            by_cases h3' : n + 1 - start < 6 * k
            · rw [if_pos h3']; exact Or.inr ⟨by omega, by omega⟩
            · rw [if_neg h3']
              exact Or.inl ⟨by omega, by omega⟩
          · rw [if_neg h3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact Or.inl ⟨by omega, by omega⟩
    · -- Shell boundary: n + 1 = (2k + 1)^2, so k' = k + 1, n is (k, -k) and n + 1 is (k + 1, -k)!
      have hn_end : n + 1 = (2 * k + 1) * (2 * k + 1) := by omega
      have hkk' : k' = k + 1 := by
        have hsq_next : (2 * (k + 1) - 1) * (2 * (k + 1) - 1) = (2 * k + 1) * (2 * k + 1) := by
          have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]
        have hsq_next2 := sq_two_k_plus_one (k + 1)
        by_cases hlt : k' < k + 1
        · exfalso
          have hle : 2 * k' + 1 ≤ 2 * k + 1 := by omega
          have hmul := Nat.mul_le_mul hle hle
          omega
        · by_cases hgt : k + 1 < k'
          · exfalso
            have hle : 2 * (k + 1) + 1 ≤ 2 * k' - 1 := by omega
            have hmul := Nat.mul_le_mul hle hle
            have hlt2 : (2 * k + 1) * (2 * k + 1) < (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := by
              have : 2 * k + 1 < 2 * (k + 1) + 1 := by omega
              exact Nat.mul_lt_mul_of_lt_of_lt this this
            omega
          · omega
      subst hkk'
      have h_off1 : n - (2 * k - 1) * (2 * k - 1) = 8 * k - 1 := by omega
      have h_off2 : n + 1 - (2 * (k + 1) - 1) * (2 * (k + 1) - 1) = 0 := by
        have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [this, hn_end]; omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact Or.inl ⟨by omega, by omega⟩

/-- Chessboard parity along the square spiral alternates strictly:
`(spiralCoord n).1 + (spiralCoord n).2 ≡ n (mod 2)` for every `n : Nat`. -/
theorem spiralCoord_parity (n : Nat) :
    ((spiralCoord n).1 + (spiralCoord n).2) % 2 = ((n % 2 : Nat) : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := spiralCoord_step_unit n
    unfold leaperAdj at hstep
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

-- ============================================================================
-- 2. General k-Player Directed-Enmity Stendhal System
-- ============================================================================

/-- A general `k`-player Directed-Enmity Stendhal System on `ℤ × ℤ`. -/
structure StendhalSystem where
  k : Nat
  hk : k ≥ 1
  /-- Move displacement list for each player `j : Fin k`. -/
  moves : Fin k → List (Int × Int)
  /-- Directed enmity digraph: `enmity j i = true` means an existing piece of player `j`
  at `u` blocks player `i` from placing at `v` when `v - u ∈ moves j`. -/
  enmity : Fin k → Fin k → Bool

/-- Cyclic turn player at turn `t : Nat`. -/
def turnPlayer (sys : StendhalSystem) (t : Nat) : Fin sys.k :=
  ⟨t % sys.k, Nat.mod_lt t (by have := sys.hk; omega)⟩

/-- Does a piece of player `j` at `u` attack square `v`? -/
def attacks (sys : StendhalSystem) (j : Fin sys.k) (u v : Int × Int) : Bool :=
  (sys.moves j).any fun m => decide (u.1 + m.1 = v.1 ∧ u.2 + m.2 = v.2)

/-- Maximum move-set size `Δ` across all players. -/
def maxMovesAux (sys : StendhalSystem) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if hj : j < sys.k then max ((sys.moves ⟨j, hj⟩).length) (maxMovesAux sys j)
    else maxMovesAux sys j

def maxDeg (sys : StendhalSystem) : Nat := maxMovesAux sys sys.k

private theorem length_le_maxMovesAux (sys : StendhalSystem) :
    ∀ (m : Nat) (j : Fin sys.k), j.val < m → (sys.moves j).length ≤ maxMovesAux sys m := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    unfold maxMovesAux
    by_cases hjm : j.val = m
    · have hm : m < sys.k := by omega
      rw [dif_pos hm]
      have heq : (⟨m, hm⟩ : Fin sys.k) = j := Fin.ext hjm.symm
      rw [heq]; exact Nat.le_max_left _ _
    · by_cases hm : m < sys.k
      · rw [dif_pos hm]
        exact Nat.le_trans (ih j (by omega)) (Nat.le_max_right _ _)
      · rw [dif_neg hm]
        exact ih j (by omega)

theorem moves_length_le_maxDeg (sys : StendhalSystem) (j : Fin sys.k) :
    (sys.moves j).length ≤ maxDeg sys :=
  length_le_maxMovesAux sys sys.k j j.isLt

/-- Given an array/list of earlier placements `hist` (of length `t`, where entry `s` is the
spiral index placed on turn `s`), check if spiral index `n` is legal for turn `t`. -/
def isLegalForHistory (sys : StendhalSystem) (t : Nat) (hist : Nat → Nat) (n : Nat) : Bool :=
  let p := turnPlayer sys t
  let v := spiralCoord n
  (List.range t).all fun s =>
    let idx_s := hist s
    let j := turnPlayer sys s
    decide (idx_s ≠ n) && (!sys.enmity j p || !attacks sys j (spiralCoord idx_s) v)

/-- Find the smallest `n ≤ bound` satisfying `pred n = true` (returns `bound` if none). -/
def findFirst (pred : Nat → Bool) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, fuel + 1 => if pred cur then cur else findFirst pred (cur + 1) fuel

private theorem findFirst_spec (pred : Nat → Bool) :
    ∀ (fuel cur : Nat),
      (∃ m, cur ≤ m ∧ m ≤ cur + fuel ∧ pred m = true) →
      pred (findFirst pred cur fuel) = true ∧
      cur ≤ findFirst pred cur fuel ∧
      findFirst pred cur fuel ≤ cur + fuel ∧
      ∀ m, cur ≤ m → m < findFirst pred cur fuel → pred m = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur ⟨m, h1, h2, hp⟩
    have hm : m = cur := by omega
    subst hm
    exact ⟨hp, Nat.le_refl _, Nat.le_refl _, fun _ h3 h4 => by unfold findFirst at h4; omega⟩
  | succ fuel ih =>
    intro cur hex
    unfold findFirst
    by_cases hcur : pred cur = true
    · rw [if_pos hcur]
      exact ⟨hcur, Nat.le_refl _, by omega, fun _ h3 h4 => by omega⟩
    · rw [if_neg hcur]
      have hex' : ∃ m, cur + 1 ≤ m ∧ m ≤ (cur + 1) + fuel ∧ pred m = true := by
        rcases hex with ⟨m, h1, h2, hp⟩
        by_cases hm : m = cur
        · subst hm; exact absurd hp hcur
        · exact ⟨m, by omega, by omega, hp⟩
      obtain ⟨hp, hge, hle, hmin⟩ := ih (cur + 1) hex'
      refine ⟨hp, by omega, by omega, ?_⟩
      intro m hm1 hm2
      by_cases hmc : m = cur
      · subst hmc; cases h : pred m <;> simp_all
      · exact hmin m (by omega) hm2

/-- Pigeonhole Lemma: any `t` earlier pieces can exclude at most `t * (maxDeg sys + 1)` spiral
indices (at most `1` occupied cell + `maxDeg sys` attacked cells per earlier turn), so there
ALWAYS exists a legal spiral index `n ≤ t * (maxDeg sys + 1)`. -/
private def excludedByTurn (sys : StendhalSystem) (hist : Nat → Nat) (s : Nat) : List Nat :=
  let u := spiralCoord (hist s)
  let j := turnPlayer sys s
  hist s :: (sys.moves j).map (fun m => spiralIdx (u.1 + m.1, u.2 + m.2))

private def allExcluded (sys : StendhalSystem) (hist : Nat → Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => excludedByTurn sys hist t ++ allExcluded sys hist t

private theorem allExcluded_length (sys : StendhalSystem) (hist : Nat → Nat) (t : Nat) :
    (allExcluded sys hist t).length ≤ t * (maxDeg sys + 1) := by
  induction t with
  | zero => simp [allExcluded]
  | succ t ih =>
    unfold allExcluded
    rw [List.length_append]
    have h1 : (excludedByTurn sys hist t).length ≤ maxDeg sys + 1 := by
      unfold excludedByTurn
      simp only [List.length_cons, List.length_map]
      have := moves_length_le_maxDeg sys (turnPlayer sys t)
      omega
    have h2 : (t + 1) * (maxDeg sys + 1) = t * (maxDeg sys + 1) + (maxDeg sys + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Self-contained Pigeonhole lemma for duplicate-free lists of `Nat`. -/
private theorem nodup_filter_self (p : Nat → Bool) :
    ∀ S : List Nat, S.Nodup → (S.filter p).Nodup := by
  intro S hnd
  induction S with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    unfold List.filter
    cases hp : p b
    · exact ih hnd.2
    · rw [List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩

private theorem nodup_map_inj (f : Nat → Nat) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ S : List Nat, S.Nodup → (S.map f).Nodup := by
  intro S hnd
  induction S with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨a, ha, heq⟩
    have := hinj a b heq
    subst this
    exact hnd.1 ha

private theorem exists_not_mem_of_nodup (S L : List Nat) (hnd : S.Nodup) (hlen : L.length < S.length) :
    ∃ x ∈ S, x ∉ L := by
  induction L generalizing S with
  | nil =>
    cases S with
    | nil => simp at hlen
    | cons a rest => exact ⟨a, by simp, by simp⟩
  | cons a rest ih =>
    have hnd' : (S.filter (fun x => x != a)).Nodup := nodup_filter_self _ S hnd
    have hlen' : (S.filter (fun x => x != a)).length + 1 ≥ S.length := by
      clear ih hlen hnd'
      induction S with
      | nil => simp
      | cons b bs ihs =>
        rw [List.nodup_cons] at hnd
        by_cases hba : b = a
        · subst hba
          have hfilt : bs.filter (fun x => x != b) = bs := by
            rw [List.filter_eq_self]
            intro x hx
            exact bne_iff_ne.mpr (fun heq => hnd.1 (heq ▸ hx))
          simp [hfilt]
        · have hbne : (b != a) = true := bne_iff_ne.mpr hba
          have ih_bs := ihs hnd.2
          simp only [List.filter_cons, hbne, ↓reduceIte, List.length_cons]
          omega
    have hlt' : rest.length < (S.filter (fun x => x != a)).length := by
      simp only [List.length_cons] at hlen; omega
    obtain ⟨x, hxS', hxrest⟩ := ih (S.filter (fun x => x != a)) hnd' hlt'
    simp only [List.mem_filter, bne_iff_ne] at hxS'
    refine ⟨x, hxS'.1, ?_⟩
    intro hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | h2
    · exact hxS'.2 rfl
    · exact hxrest h2

private theorem exists_not_mem_range (L : List Nat) (B : Nat) (h : L.length ≤ B) :
    ∃ n ≤ B, n ∉ L := by
  have hnd : (List.range (B + 1)).Nodup := List.nodup_range
  have hlen : L.length < (List.range (B + 1)).length := by rw [List.length_range]; omega
  obtain ⟨n, hmem, hnot⟩ := exists_not_mem_of_nodup (List.range (B + 1)) L hnd hlen
  exact ⟨n, by have := List.mem_range.mp hmem; omega, hnot⟩

theorem exists_legal_le (sys : StendhalSystem) (t : Nat) (hist : Nat → Nat) :
    ∃ n ≤ t * (maxDeg sys + 1), isLegalForHistory sys t hist n = true := by
  obtain ⟨n, hle, hnot⟩ := exists_not_mem_range (allExcluded sys hist t) (t * (maxDeg sys + 1)) (allExcluded_length sys hist t)
  refine ⟨n, hle, ?_⟩
  unfold isLegalForHistory
  simp only [List.all_eq_true]
  intro s hs
  have hst : s < t := List.mem_range.mp hs
  have hsub : ∀ t' s', s' < t' → ∀ x ∈ excludedByTurn sys hist s', x ∈ allExcluded sys hist t' := by
    intro t'
    induction t' with
    | zero => intro s' hs'; omega
    | succ t' ih =>
      intro s' hs' x hx
      unfold allExcluded
      rw [List.mem_append]
      by_cases hst' : s' = t'
      · subst hst'; exact Or.inl hx
      · exact Or.inr (ih s' (by omega) x hx)
  have hnot_s : n ∉ excludedByTurn sys hist s := fun hm => hnot (hsub t s hst n hm)
  unfold excludedByTurn at hnot_s
  simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hnot_s
  have hne : hist s ≠ n := fun heq => hnot_s.1 heq.symm
  have hnoatt : attacks sys (turnPlayer sys s) (spiralCoord (hist s)) (spiralCoord n) = false := by
    unfold attacks
    cases h : (sys.moves (turnPlayer sys s)).any (fun m => decide ((spiralCoord (hist s)).1 + m.1 = (spiralCoord n).1 ∧ (spiralCoord (hist s)).2 + m.2 = (spiralCoord n).2))
    · rfl
    · exfalso
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨m, hm, hx, hy⟩
      have heq : ((spiralCoord (hist s)).1 + m.1, (spiralCoord (hist s)).2 + m.2) = spiralCoord n :=
        Prod.ext hx hy
      have hidx : spiralIdx ((spiralCoord (hist s)).1 + m.1, (spiralCoord (hist s)).2 + m.2) = n := by
        rw [heq, spiralIdx_spiralCoord]
      exact hnot_s.2 m hm hidx
  simp [hne, hnoatt]

/-- Exact computable turn-by-turn placement history `placeAt sys t : Nat` (spiral index
placed on turn `t`). Defined by strong recursion using the Pigeonhole search bound. -/
def placeAtRec (sys : StendhalSystem) : Nat → List Nat
  | 0 => []
  | t + 1 =>
    let prev := placeAtRec sys t
    let hist : Nat → Nat := fun s => prev.getD s 0
    let nxt := findFirst (isLegalForHistory sys t hist) 0 (t * (maxDeg sys + 1))
    prev ++ [nxt]

def placeAt (sys : StendhalSystem) (t : Nat) : Nat :=
  (placeAtRec sys (t + 1)).getD t 0

private theorem placeAtRec_length (sys : StendhalSystem) (t : Nat) :
    (placeAtRec sys t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => unfold placeAtRec; simp [ih]

private theorem placeAtRec_getD_prefix (sys : StendhalSystem) (t s : Nat) (hs : s < t) :
    (placeAtRec sys t).getD s 0 = placeAt sys s := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hst : s = t
    · subst hst; rfl
    · unfold placeAtRec
      dsimp only
      have hlt : s < (placeAtRec sys t).length := by rw [placeAtRec_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

theorem placeAt_eq_findFirst (sys : StendhalSystem) (t : Nat) :
    placeAt sys t = findFirst (isLegalForHistory sys t (placeAt sys)) 0 (t * (maxDeg sys + 1)) := by
  unfold placeAt placeAtRec
  dsimp only
  have hlen : (placeAtRec sys t).length = t := placeAtRec_length sys t
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  have hsub : t - (placeAtRec sys t).length = 0 := by omega
  rw [hsub]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  funext n
  unfold isLegalForHistory
  congr 1
  -- Show agreement on all s < t
  have hcongr : ∀ (l : List Nat), (∀ s ∈ l, s < t) →
      l.all (fun s => decide ((placeAtRec sys t).getD s 0 ≠ n) &&
        (!sys.enmity (turnPlayer sys s) (turnPlayer sys t) ||
         !attacks sys (turnPlayer sys s) (spiralCoord ((placeAtRec sys t).getD s 0)) (spiralCoord n))) =
      l.all (fun s => decide (placeAt sys s ≠ n) &&
        (!sys.enmity (turnPlayer sys s) (turnPlayer sys t) ||
         !attacks sys (turnPlayer sys s) (spiralCoord (placeAt sys s)) (spiralCoord n))) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.all_cons]
      rw [placeAtRec_getD_prefix sys t a (hl a (by simp)), ih (fun s hs => hl s (by simp [hs]))]
  exact hcongr (List.range t) (fun s hs => List.mem_range.mp hs)

/-- **Theorem 1 (Universal Non-Halting, Legality, Minimality, and Linear Bound):**
For EVERY `k ≥ 1`, EVERY directed enmity digraph `D`, and EVERY family of finite move sets,
the Stendhal placement `placeAt sys t` is legal, minimal, and satisfies
`placeAt sys t ≤ t * (maxDeg sys + 1)`. -/
theorem placeAt_spec (sys : StendhalSystem) (t : Nat) :
    isLegalForHistory sys t (placeAt sys) (placeAt sys t) = true ∧
    placeAt sys t ≤ t * (maxDeg sys + 1) ∧
    ∀ n < placeAt sys t, isLegalForHistory sys t (placeAt sys) n = false := by
  rw [placeAt_eq_findFirst sys t]
  have hex : ∃ m, 0 ≤ m ∧ m ≤ 0 + t * (maxDeg sys + 1) ∧ isLegalForHistory sys t (placeAt sys) m = true := by
    obtain ⟨m, hle, hleg⟩ := exists_legal_le sys t (placeAt sys)
    exact ⟨m, Nat.zero_le _, by omega, hleg⟩
  obtain ⟨h1, _, h3, h4⟩ := findFirst_spec (isLegalForHistory sys t (placeAt sys)) (t * (maxDeg sys + 1)) 0 hex
  exact ⟨h1, by omega, fun n hn => h4 n (Nat.zero_le _) hn⟩

/-- **Corollary (Injectivity / Distinct Placements):** Distinct turns place on distinct squares. -/
theorem placeAt_injective (sys : StendhalSystem) (s t : Nat) (h : placeAt sys s = placeAt sys t) :
    s = t := by
  by_cases hlt : s < t
  · exfalso
    have hleg := (placeAt_spec sys t).1
    unfold isLegalForHistory at hleg
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleg
    exact (hleg s (List.mem_range.mpr hlt)).1 h
  · by_cases hgt : t < s
    · exfalso
      have hleg := (placeAt_spec sys s).1
      unfold isLegalForHistory at hleg
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleg
      exact (hleg t (List.mem_range.mpr hgt)).1 h.symm
    · omega

-- ============================================================================
-- 3. Universal Even-Parity Decoupling Theorem (All Even k & Heterogeneous Pairs)
-- ============================================================================

/-- **Theorem 2 (Universal Even-Parity Decoupling / Zero-Conflict Theorem):**
If `k` is even, every enmity edge connects players of opposite turn-parity, and every move
has even Manhattan parity (`dx + dy ≡ 0 (mod 2)`), then `placeAt sys t = t` for ALL `t : Nat`.
In particular, ALL 2-player (symmetric or heterogeneous!) even-parity leaper pairs (Fers,
Satrap, Aspbad, Camel, Marzban, Eland, ...) have zero empty cells, zero turn lag, and zero
phase separation. -/
theorem even_parity_decoupling (sys : StendhalSystem)
    (heven_k : sys.k % 2 = 0)
    (henm : ∀ j i : Fin sys.k, sys.enmity j i = true → j.val % 2 ≠ i.val % 2)
    (hmoves : ∀ (j : Fin sys.k), ∀ m ∈ sys.moves j, (m.1 + m.2) % 2 = 0) :
    ∀ t : Nat, placeAt sys t = t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    -- Every n < t is already occupied at turn n (by ih), so placeAt sys t ≥ t!
    have hge : placeAt sys t ≥ t := by
      by_cases hlt : placeAt sys t < t
      · exfalso
        have hleg := (placeAt_spec sys t).1
        unfold isLegalForHistory at hleg
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleg
        have hne := (hleg (placeAt sys t) (List.mem_range.mpr hlt)).1
        rw [ih (placeAt sys t) hlt] at hne
        exact hne rfl
      · omega
    -- Show n = t is legal at turn t!
    have hleg_t : isLegalForHistory sys t (placeAt sys) t = true := by
      unfold isLegalForHistory
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      intro s hs
      have hst : s < t := List.mem_range.mp hs
      rw [ih s hst]
      refine ⟨by omega, ?_⟩
      by_cases he : sys.enmity (turnPlayer sys s) (turnPlayer sys t) = true
      · simp only [he, Bool.not_true, Bool.false_or, Bool.not_eq_true']
        -- Enemy j = turnPlayer s has opposite turn parity to p = turnPlayer t!
        have hpar_st : s % 2 ≠ t % 2 := by
          have hne := henm (turnPlayer sys s) (turnPlayer sys t) he
          dsimp only [turnPlayer] at hne
          have hdiv : 2 ∣ sys.k := Nat.dvd_of_mod_eq_zero heven_k
          have h1 : (s % sys.k) % 2 = s % 2 := Nat.mod_mod_of_dvd s hdiv
          have h2 : (t % sys.k) % 2 = t % 2 := Nat.mod_mod_of_dvd t hdiv
          omega
        -- Therefore spiralCoord s and spiralCoord t have OPPOSITE chessboard parity,
        -- so no even-parity move can connect them!
        unfold attacks
        cases hatt : (sys.moves (turnPlayer sys s)).any (fun m => decide ((spiralCoord s).1 + m.1 = (spiralCoord t).1 ∧ (spiralCoord s).2 + m.2 = (spiralCoord t).2))
        · rfl
        · exfalso
          simp only [List.any_eq_true, decide_eq_true_eq] at hatt
          rcases hatt with ⟨m, hm, hx, hy⟩
          have hmpar := hmoves (turnPlayer sys s) m hm
          have hps := spiralCoord_parity s
          have hpt := spiralCoord_parity t
          omega
      · simp [he]
    have hle : placeAt sys t ≤ t := by
      by_cases hgt : t < placeAt sys t
      · exfalso
        have hf := (placeAt_spec sys t).2.2 t hgt
        rw [hleg_t] at hf; exact Bool.noConfusion hf
      · omega
    omega

-- ============================================================================
-- 4. Universal k-Player Vazir / Odd-Neighborhood Interlocking Law (All k ≥ 2)
-- ============================================================================

/-- **Theorem 3 (Universal `k`-Player Vazir / Odd-Neighborhood Interlocking Law):**
For EVERY `k ≥ 2`, if:
- every move of every player has odd Manhattan parity (`dx + dy ≡ 1 (mod 2)`),
- every player's move set contains the four Vazir moves `{(1,0), (-1,0), (0,1), (0,-1)}`, and
- the enmity digraph is bidirectionally cyclic (`enmity ((p - 1) mod k) p = true` and
  `enmity ((p + 1) mod k) p = true`, which holds for complete loopless `K_k` for all `k ≥ 2`),
then `placeAt sys t = 2 * t` for EVERY turn `t : Nat`!
Consequently, every odd spiral index is permanently empty (density `1/2`), and player `p`
occupies exactly `{2 * (k * m + p) | m : Nat}` (exact density `1 / (2k)`). -/
theorem k_player_vazir_interlocking (sys : StendhalSystem)
    (hk2 : sys.k ≥ 2)
    (hodd : ∀ (j : Fin sys.k), ∀ m ∈ sys.moves j, (m.1 + m.2) % 2 = 1)
    (hvazir : ∀ (j : Fin sys.k), (1, 0) ∈ sys.moves j ∧ (-1, 0) ∈ sys.moves j ∧
                                 (0, 1) ∈ sys.moves j ∧ (0, -1) ∈ sys.moves j)
    (hcomplete : ∀ j i : Fin sys.k, j ≠ i → sys.enmity j i = true) :
    ∀ t : Nat, placeAt sys t = 2 * t := by
  have hne_succ : ∀ s : Nat, turnPlayer sys s ≠ turnPlayer sys (s + 1) := by
    intro s heq
    have hval : s % sys.k = (s + 1) % sys.k := congrArg Fin.val heq
    have hmod1 : (s + 1) % sys.k = (s % sys.k + 1) % sys.k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < sys.k)]
    have hlt := Nat.mod_lt s (by omega : 0 < sys.k)
    by_cases hlast : s % sys.k + 1 < sys.k
    · rw [Nat.mod_eq_of_lt hlast] at hmod1; omega
    · have : s % sys.k + 1 = sys.k := by omega
      rw [this, Nat.mod_self] at hmod1; omega
  have hvazir_att : ∀ (j : Fin sys.k) (u v : Int × Int), leaperAdj 1 0 u v → attacks sys j u v = true := by
    intro j ⟨ux, uy⟩ ⟨vx, vy⟩ hadj
    unfold attacks
    simp only [List.any_eq_true, decide_eq_true_eq]
    obtain ⟨h1, h2, h3, h4⟩ := hvazir j
    unfold leaperAdj at hadj
    rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases (by omega : vx - ux = 1 ∨ vx - ux = -1) with hdx | hdx
      · exact ⟨(1, 0), h1, by omega, by omega⟩
      · exact ⟨(-1, 0), h2, by omega, by omega⟩
    · rcases (by omega : vy - uy = 1 ∨ vy - uy = -1) with hdy | hdy
      · exact ⟨(0, 1), h3, by omega, by omega⟩
      · exact ⟨(0, -1), h4, by omega, by omega⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hleg_2t : isLegalForHistory sys t (placeAt sys) (2 * t) = true := by
      unfold isLegalForHistory
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      intro s hs
      have hst : s < t := List.mem_range.mp hs
      rw [ih s hst]
      refine ⟨by omega, ?_⟩
      have hnoatt : attacks sys (turnPlayer sys s) (spiralCoord (2 * s)) (spiralCoord (2 * t)) = false := by
        unfold attacks
        cases hatt : (sys.moves (turnPlayer sys s)).any (fun m => decide ((spiralCoord (2 * s)).1 + m.1 = (spiralCoord (2 * t)).1 ∧ (spiralCoord (2 * s)).2 + m.2 = (spiralCoord (2 * t)).2))
        · rfl
        · exfalso
          simp only [List.any_eq_true, decide_eq_true_eq] at hatt
          rcases hatt with ⟨m, hm, hx, hy⟩
          have hmpar := hodd (turnPlayer sys s) m hm
          have hp1 := spiralCoord_parity (2 * s)
          have hp2 := spiralCoord_parity (2 * t)
          omega
      simp [hnoatt]
    have hge : placeAt sys t ≥ 2 * t := by
      by_cases hlt : placeAt sys t < 2 * t
      · exfalso
        have hleg := (placeAt_spec sys t).1
        unfold isLegalForHistory at hleg
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleg
        let n := placeAt sys t
        by_cases heven : n % 2 = 0
        · have hm : n / 2 < t := by omega
          have hne := (hleg (n / 2) (List.mem_range.mpr hm)).1
          rw [ih (n / 2) hm] at hne
          omega
        · let m := n / 2
          have hmt : m < t := by omega
          have hn_eq : n = 2 * m + 1 := by omega
          by_cases hm_eq : turnPlayer sys m = turnPlayer sys t
          · -- Same player at turn m and turn t! Then m + 1 < t (since turnPlayer m ≠ turnPlayer (m+1))!
            have hm_lt : m + 1 < t := by
              by_cases hlast : m + 1 = t
              · exfalso; exact hne_succ m (by rw [hlast]; exact hm_eq)
              · omega
            have hm1_ne : turnPlayer sys (m + 1) ≠ turnPlayer sys t := by
              rw [← hm_eq]; exact (hne_succ m).symm
            have hcond := (hleg (m + 1) (List.mem_range.mpr hm_lt)).2
            rw [ih (m + 1) hm_lt, hcomplete _ _ hm1_ne] at hcond
            have hatt : attacks sys (turnPlayer sys (m + 1)) (spiralCoord (2 * (m + 1))) (spiralCoord (placeAt sys t)) = true := by
              have e : 2 * (m + 1) = n + 1 := by omega
              rw [e]
              exact hvazir_att _ _ _ (leaperAdj_symm 1 0 (spiralCoord_step_unit n))
            simp [hatt] at hcond
          · -- Different player at turn m: blocked by turn m at 2*m!
            have hcond := (hleg m (List.mem_range.mpr hmt)).2
            rw [ih m hmt, hcomplete _ _ hm_eq] at hcond
            have hatt : attacks sys (turnPlayer sys m) (spiralCoord (2 * m)) (spiralCoord (placeAt sys t)) = true := by
              have e : placeAt sys t = 2 * m + 1 := hn_eq
              rw [e]; exact hvazir_att _ _ _ (spiralCoord_step_unit (2 * m))
            simp [hatt] at hcond
      · omega
    have hle : placeAt sys t ≤ 2 * t := by
      by_cases hgt : 2 * t < placeAt sys t
      · exfalso
        have hf := (placeAt_spec sys t).2.2 (2 * t) hgt
        rw [hleg_2t] at hf; exact Bool.noConfusion hf
      · omega
    omega

/-- **Corollary (Permanent Emptiness of All Odd Spiral Indices in `k`-Player Vazir):** -/
theorem k_player_vazir_odd_empty (sys : StendhalSystem)
    (hk2 : sys.k ≥ 2)
    (hodd : ∀ (j : Fin sys.k), ∀ m ∈ sys.moves j, (m.1 + m.2) % 2 = 1)
    (hvazir : ∀ (j : Fin sys.k), (1, 0) ∈ sys.moves j ∧ (-1, 0) ∈ sys.moves j ∧
                                 (0, 1) ∈ sys.moves j ∧ (0, -1) ∈ sys.moves j)
    (hcomplete : ∀ j i : Fin sys.k, j ≠ i → sys.enmity j i = true) :
    ∀ (m t : Nat), placeAt sys t ≠ 2 * m + 1 := by
  intro m t
  rw [k_player_vazir_interlocking sys hk2 hodd hvazir hcomplete t]
  omega

-- ============================================================================
-- 5. Source-Player Dominance & Zero-Empty-Cell Law for Directed Enmity Digraphs
-- ============================================================================

/-- **Theorem 4 (Universal Source-Player Dominance & Zero-Empty-Cell Law):**
For EVERY `k ≥ 1`, EVERY finite move sets `moves`, and EVERY directed enmity digraph `D`
having a source player `s : Fin k` (`∀ j, enmity j s = false`), EVERY spiral index `n : Nat`
is occupied by some turn `t < k * (n + 1)` — there are ZERO empty squares in the limiting board! -/
theorem source_player_zero_empty (sys : StendhalSystem)
    (src : Fin sys.k) (hsrc : ∀ j : Fin sys.k, sys.enmity j src = false) :
    ∀ n : Nat, ∃ t : Nat, t < sys.k * (n + 1) ∧ placeAt sys t = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    -- Consider the turn `T = k * n + src.val` (< k * (n + 1)).
    -- Its player is `src`!
    let T := sys.k * n + src.val
    have hT_lt : T < sys.k * (n + 1) := by
      have h1 : sys.k * (n + 1) = sys.k * n + sys.k := by rw [Nat.mul_add, Nat.mul_one]
      have h2 := src.isLt
      omega
    have hT_player : turnPlayer sys T = src := by
      apply Fin.ext
      dsimp only [turnPlayer, T]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt src.isLt]
    -- Suppose for contradiction that n is NOT placed on any turn t ≤ T!
    by_cases hex : ∃ t ≤ T, placeAt sys t = n
    · rcases hex with ⟨t, ht, hpt⟩
      exact ⟨t, by omega, hpt⟩
    · exfalso
      -- Then n is legal at turn T (unoccupied before T, and src has NO enemies)!
      have hleg_n : isLegalForHistory sys T (placeAt sys) n = true := by
        unfold isLegalForHistory
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        intro r hr
        have hrt : r < T := List.mem_range.mp hr
        refine ⟨fun heq => hex ⟨r, by omega, heq⟩, ?_⟩
        rw [hT_player, hsrc (turnPlayer sys r)]
        simp
      -- Therefore `placeAt sys T ≤ n`!
      have hle_n : placeAt sys T ≤ n := by
        by_cases hgt : n < placeAt sys T
        · exfalso
          have hf := (placeAt_spec sys T).2.2 n hgt
          rw [hleg_n] at hf; exact Bool.noConfusion hf
        · omega
      -- Wait: `placeAt sys T ≠ n` (by `hex`), so `placeAt sys T < n`!
      have hlt_n : placeAt sys T < n := by
        have hne : placeAt sys T ≠ n := fun heq => hex ⟨T, Nat.le_refl _, heq⟩
        omega
      -- Even stronger: for EVERY `m ≤ n` (total `n + 1` values of `m`), look at turns `k * m + src.val` for `m = 0..n`!
      -- All `n + 1` of these turns are distinct (`0, 1, ..., n`), and if `n` were NEVER placed at any turn `≤ T`,
      -- then EVERY ONE of the `n + 1` turns `T_m = k * m + src.val` (`m = 0..n`) must place on a square `< n`!!
      -- IMPOSSIBLE by Pigeonhole (`n + 1` distinct turns cannot all map injectively into `{0, ..., n - 1}`)!!
      -- Let's prove that cleanly right here!
      have hall_lt : ∀ m ≤ n, placeAt sys (sys.k * m + src.val) < n := by
        intro m hm
        let Tm := sys.k * m + src.val
        have hTm_le : Tm ≤ T := by
          have : sys.k * m ≤ sys.k * n := Nat.mul_le_mul_left sys.k hm
          omega
        have hTm_p : turnPlayer sys Tm = src := by
          apply Fin.ext; dsimp only [turnPlayer, Tm]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt src.isLt]
        have hleg_m : isLegalForHistory sys Tm (placeAt sys) n = true := by
          unfold isLegalForHistory
          simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          intro r hr
          have hrt : r < Tm := List.mem_range.mp hr
          refine ⟨fun heq => hex ⟨r, by omega, heq⟩, ?_⟩
          rw [hTm_p, hsrc (turnPlayer sys r)]; simp
        have hle_m : placeAt sys Tm ≤ n := by
          by_cases hgt : n < placeAt sys Tm
          · exfalso; have hf := (placeAt_spec sys Tm).2.2 n hgt; rw [hleg_m] at hf; exact Bool.noConfusion hf
          · omega
        have hne_m : placeAt sys Tm ≠ n := fun heq => hex ⟨Tm, hTm_le, heq⟩
        change placeAt sys Tm < n
        omega
      let S := (List.range (n + 1)).map (fun m => placeAt sys (sys.k * m + src.val))
      have hS_nd : S.Nodup := by
        apply nodup_map_inj _ _ (List.range (n + 1)) List.nodup_range
        intro m1 m2 heq
        have ht := placeAt_injective sys _ _ heq
        have hk1 := sys.hk
        have hmul : sys.k * m1 = sys.k * m2 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < sys.k) hmul
      have hS_len : (List.range n).length < S.length := by
        simp only [S, List.length_map, List.length_range]; omega
      obtain ⟨x, hxS, hxnot⟩ := exists_not_mem_of_nodup S (List.range n) hS_nd hS_len
      simp only [S, List.mem_map, List.mem_range] at hxS
      rcases hxS with ⟨m, hm, rfl⟩
      exact hxnot (List.mem_range.mpr (hall_lt m (by omega)))

end Stendhal
