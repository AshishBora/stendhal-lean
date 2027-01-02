import Stendhal.Spiral
import Stendhal.LFMIS
import Stendhal.Knight

/-!
# Track 2A: Seed-Induced Unjamming, Rectangular-Spiral Trichotomy, & Hexagonal Glinski Rosette

Zero-dependency Lean 4 (`v4.23.0`) formalization of four unconditional global theorems:
1. **Zero-Defect 1-Knight Seed Unjamming on `ℤ²`:** Pre-placing a single knight at `(-1, -1)`
   under the standard OEIS square spiral yields the exact even checkerboard `(x + y) % 2 == 0`
   on all of `ℤ²` with zero defects; pre-placing a single knight at `(2, -1)` or `(-1, 2)` yields
   the exact odd checkerboard `(x + y) % 2 == 1` on all of `ℤ²` with zero defects (density `1/2`
   vs. unseeded `A308885` density `1/3`).
2. **Universal Rectangular-Spiral Classification for ALL `n ≥ 3`:** On the rectangular spiral `R_n`
   starting with the horizontal bar `(0, 0), …, (n - 1, 0)`, for every `n ≥ 3` and every `(x, y) ∈ ℤ²`,
   `rectLfmis n (leaperAdj 2 1) (x, y) = (y % 3 == 0)` (zero defects, exact density `1/3`).
3. **Unique `n = 2` Rectangular-Spiral Anomaly (`ρ = 5/12`):** On `R_2`,
   `rectLfmis 2 (leaperAdj 2 1) (x, y)` equals `(x + y) % 2 == 0` for `x + y ≤ -3` and
   `knightTile (x - 1) y` for `x + y > -3` (zero mismatches on all of `ℤ²`!), with exact period-3
   shell counts, box count `C_{R_2}(3m) = 15m² + 5m + 3`, and exact density `5/12`.
4. **Hexagonal Glinski 1P Knight Exact Period-5 Rosette (`ρ = 7/25 < 1/3`):** On the hexagonal
   lattice (axial coordinates `(q, r)`, 12 Glinski knight moves, counterclockwise hex spiral),
   `hexLfmis glinskiAdj (q, r)` equals the global period-5 radius-1 hexagonal rosette
   `H_0 = {(0,0),(1,0),(0,1),(4,1),(4,0),(0,4),(1,4)} (mod 5)` on all of `ℤ²` with zero defects
   and zero seams, exact box count `C_Hex(5m) = 21m² + 9m + 1`, and exact density `7/25 < 1/3`.
-/

namespace Stendhal

-- ============================================================================
-- 1. Seeded LFMIS on ℤ² & Zero-Defect 1-Knight Unjamming (Theorem 1)
-- ============================================================================

def anyEarlierSeeded (Adj : Int × Int → Int × Int → Bool) (n : Nat)
    (f : ∀ m < n, Bool) : Bool :=
  let u := spiralCoord n
  let rec go (m : Nat) (hm : m ≤ n) : Bool :=
    match m with
    | 0 => false
    | m' + 1 =>
      if Adj (spiralCoord m') u && f m' (by omega) then true
      else go m' (by omega)
  go n (Nat.le_refl n)

private theorem anyEarlierSeeded_true_iff (Adj : Int × Int → Int × Int → Bool) (n : Nat)
    (f : ∀ m < n, Bool) :
    anyEarlierSeeded Adj n f = true ↔
    ∃ (m : Nat) (hm : m < n), Adj (spiralCoord m) (spiralCoord n) = true ∧ f m hm = true := by
  unfold anyEarlierSeeded
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      anyEarlierSeeded.go Adj n f (spiralCoord n) k hk = true ↔
      ∃ (m : Nat) (hm : m < n), m < k ∧ Adj (spiralCoord m) (spiralCoord n) = true ∧ f m hm = true := by
    intro k
    induction k with
    | zero =>
      intro hk; unfold anyEarlierSeeded.go; simp
    | succ k' ih =>
      intro hk; unfold anyEarlierSeeded.go
      by_cases h : (Adj (spiralCoord k') (spiralCoord n) && f k' (by omega)) = true
      · rw [if_pos h]
        simp only [Bool.and_eq_true] at h
        exact ⟨fun _ => ⟨k', by omega, by omega, h.1, h.2⟩, fun _ => rfl⟩
      · rw [if_neg h, ih (by omega)]
        constructor
        · rintro ⟨m, hm, hmk, ha, hf⟩; exact ⟨m, hm, by omega, ha, hf⟩
        · rintro ⟨m, hm, hmk, ha, hf⟩
          by_cases heq : m = k'
          · subst heq; exfalso; apply h; simp [ha, hf]
          · exact ⟨m, hm, by omega, ha, hf⟩
  rw [hgo n (Nat.le_refl n)]
  constructor
  · rintro ⟨m, hm, _, ha, hf⟩; exact ⟨m, hm, ha, hf⟩
  · rintro ⟨m, hm, ha, hf⟩; exact ⟨m, hm, hm, ha, hf⟩

/-- Seeded LFMIS on `ℤ²`: every cell in `seeds` is pre-occupied (`true`); every other cell `u`
is occupied iff no seed attacks `u` and no earlier-indexed occupied cell attacks `u`. -/
noncomputable def seededLfmisIdx (Adj : Int × Int → Int × Int → Bool) (seeds : List (Int × Int)) :
    Nat → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    let u := spiralCoord n
    if u ∈ seeds then true
    else if seeds.any (fun s => Adj s u) then false
    else !(anyEarlierSeeded Adj n rec)

noncomputable def seededLfmis (Adj : Int × Int → Int × Int → Bool) (seeds : List (Int × Int))
    (p : Int × Int) : Bool :=
  seededLfmisIdx Adj seeds (spiralIdx p)

/-- Universal uniqueness criterion for `seededLfmis`. -/
theorem seededLfmis_unique (Adj : Int × Int → Int × Int → Bool) (seeds : List (Int × Int))
    (P : Int × Int → Bool)
    (hseed : ∀ s ∈ seeds, P s = true)
    (hindep : ∀ u v : Int × Int, P u = true → P v = true → Adj u v = false)
    (hbdom : ∀ u : Int × Int, P u = false →
      (∃ s ∈ seeds, Adj s u = true) ∨
      (∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ Adj v u = true ∧ P v = true)) :
    ∀ p : Int × Int, seededLfmis Adj seeds p = P p := by
  have hIdx : ∀ n : Nat, seededLfmisIdx Adj seeds n = P (spiralCoord n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have heq : seededLfmisIdx Adj seeds n =
          if spiralCoord n ∈ seeds then true
          else if seeds.any (fun s => Adj s (spiralCoord n)) then false
          else !(anyEarlierSeeded Adj n (fun m _ => seededLfmisIdx Adj seeds m)) :=
        WellFounded.fix_eq Nat.lt_wfRel.wf _ n
      rw [heq]
      by_cases hmem : spiralCoord n ∈ seeds
      · rw [if_pos hmem, hseed _ hmem]
      · rw [if_neg hmem]
        cases hP : P (spiralCoord n)
        · -- P u = false
          rcases hbdom (spiralCoord n) hP with ⟨s, hs, hadj⟩ | ⟨v, hvlt, hadj, hPv⟩
          · have hany : seeds.any (fun s => Adj s (spiralCoord n)) = true :=
              List.any_eq_true.mpr ⟨s, hs, hadj⟩
            rw [if_pos hany]
          · by_cases hany : seeds.any (fun s => Adj s (spiralCoord n)) = true
            · rw [if_pos hany]
            · rw [if_neg hany]
              have hlt : spiralIdx v < n := by rw [spiralIdx_spiralCoord] at hvlt; exact hvlt
              have hex : anyEarlierSeeded Adj n (fun m _ => seededLfmisIdx Adj seeds m) = true := by
                rw [anyEarlierSeeded_true_iff]
                refine ⟨spiralIdx v, hlt, ?_, ?_⟩
                · rw [spiralCoord_spiralIdx]; exact hadj
                · rw [ih _ hlt, spiralCoord_spiralIdx]; exact hPv
              rw [hex]; rfl
        · -- P u = true
          have hnoSeed : seeds.any (fun s => Adj s (spiralCoord n)) = false := by
            cases h : seeds.any (fun s => Adj s (spiralCoord n))
            · rfl
            · exfalso
              obtain ⟨s, hs, hadj⟩ := List.any_eq_true.mp h
              have h0 := hindep s (spiralCoord n) (hseed s hs) hP
              rw [hadj] at h0; exact Bool.noConfusion h0
          rw [if_neg (by rw [hnoSeed]; decide)]
          cases hex : anyEarlierSeeded Adj n (fun m _ => seededLfmisIdx Adj seeds m)
          · rfl
          · exfalso
            obtain ⟨m, hm, hadj, hfm⟩ := (anyEarlierSeeded_true_iff _ _ _).mp hex
            rw [ih m hm] at hfm
            have h0 := hindep (spiralCoord m) (spiralCoord n) hfm hP
            rw [hadj] at h0; exact Bool.noConfusion h0
  intro p
  unfold seededLfmis
  rw [hIdx (spiralIdx p), spiralCoord_spiralIdx]

/-- Boolean knight adjacency matching `leaperAdj 2 1`. -/
def knightAdjB (u v : Int × Int) : Bool := decide (leaperAdj 2 1 u v)

/-- Even and odd checkerboards on `ℤ²`. -/
def evenCb (p : Int × Int) : Bool := (p.1 + p.2) % 2 == 0
def oddCb (p : Int × Int) : Bool := (p.1 + p.2) % 2 == 1

private theorem evenCb_knight_indep (u v : Int × Int)
    (hu : evenCb u = true) (hv : evenCb v = true) : knightAdjB u v = false := by
  unfold evenCb at hu hv; unfold knightAdjB leaperAdj
  simp only [beq_iff_eq] at hu hv
  simp only [decide_eq_false_iff_not]; omega

private theorem oddCb_knight_indep (u v : Int × Int)
    (hu : oddCb u = true) (hv : oddCb v = true) : knightAdjB u v = false := by
  unfold oddCb at hu hv; unfold knightAdjB leaperAdj
  simp only [beq_iff_eq] at hu hv
  simp only [decide_eq_false_iff_not]; omega

/-- Every point `u` with `shell u ≥ 3` has a knight neighbor `v` with strictly smaller shell
(and therefore strictly smaller `spiralIdx` and opposite checkerboard parity!). -/
private theorem exists_inward_knight_of_shell_ge3 (u : Int × Int) (h : shell u ≥ 3) :
    ∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ knightAdjB v u = true ∧
      (v.1 + v.2) % 2 ≠ (u.1 + u.2) % 2 := by
  rcases u with ⟨x, y⟩
  unfold shell at h
  by_cases hxy : x.natAbs ≥ y.natAbs
  · have hx3 : x ≥ 3 ∨ x ≤ -3 := by omega
    rcases hx3 with hx | hx
    · by_cases hy : y ≥ 0
      · refine ⟨(x - 2, y - 1), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega
      · refine ⟨(x - 2, y + 1), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega
    · by_cases hy : y ≥ 0
      · refine ⟨(x + 2, y - 1), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega
      · refine ⟨(x + 2, y + 1), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega
  · have hy3 : y ≥ 3 ∨ y ≤ -3 := by omega
    rcases hy3 with hy | hy
    · by_cases hx : x ≥ 0
      · refine ⟨(x - 1, y - 2), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega
      · refine ⟨(x + 1, y - 2), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega
    · by_cases hx : x ≥ 0
      · refine ⟨(x - 1, y + 2), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega
      · refine ⟨(x + 1, y + 2), spiralIdx_lt_of_shell_lt _ _ (by unfold shell; omega), ?_, by omega⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega

private def checkSeedBox (seeds : List (Int × Int)) (P : Int × Int → Bool) : Bool :=
  let coords : List Int := [-2, -1, 0, 1, 2]
  coords.all fun x => coords.all fun y =>
    let u := (x, y)
    if P u then true
    else
      seeds.any (fun s => knightAdjB s u) ||
      knightMoves.any (fun d =>
        let v := (x + d.1, y + d.2)
        decide (spiralIdx v < spiralIdx u) && P v)

private theorem checkSeedBox_m1_m1 : checkSeedBox [(-1, -1)] evenCb = true := by decide
private theorem checkSeedBox_2_m1 : checkSeedBox [(2, -1)] oddCb = true := by decide
private theorem checkSeedBox_m1_2 : checkSeedBox [(-1, 2)] oddCb = true := by decide

private theorem bdom_of_checkSeedBox (seeds : List (Int × Int)) (P : Int × Int → Bool)
    (hchk : checkSeedBox seeds P = true) (u : Int × Int) (hu : shell u ≤ 2) (hPu : P u = false) :
    (∃ s ∈ seeds, knightAdjB s u = true) ∨
    (∃ v : Int × Int, spiralIdx v < spiralIdx u ∧ knightAdjB v u = true ∧ P v = true) := by
  rcases u with ⟨x, y⟩
  have hx : x ∈ ([-2, -1, 0, 1, 2] : List Int) := by
    unfold shell at hu; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hy : y ∈ ([-2, -1, 0, 1, 2] : List Int) := by
    unfold shell at hu; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  unfold checkSeedBox at hchk
  have h1 := List.all_eq_true.mp hchk x hx
  have h2 := List.all_eq_true.mp h1 y hy
  simp only [hPu, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h2
  rcases h2 with hseed | hkn
  · left; exact List.any_eq_true.mp hseed
  · right
    obtain ⟨d, hd, hcond⟩ := List.any_eq_true.mp hkn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    refine ⟨(x + d.1, y + d.2), hcond.1, ?_, hcond.2⟩
    simp only [knightMoves, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; omega)

/-- **Theorem 1A (Zero-Defect 1-Knight Unjamming to Even Checkerboard):**
Pre-placing a single knight at `(-1, -1)` turns `A308885` (density `1/3`) into the exact even
checkerboard on all of `ℤ²` with zero defects (density `1/2`). -/
theorem seed_m1_m1_eq_even_cb :
    ∀ p : Int × Int, seededLfmis knightAdjB [(-1, -1)] p = evenCb p := by
  apply seededLfmis_unique knightAdjB [(-1, -1)] evenCb
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; decide
  · exact evenCb_knight_indep
  · intro u hPu
    by_cases hle : shell u ≤ 2
    · exact bdom_of_checkSeedBox [(-1, -1)] evenCb checkSeedBox_m1_m1 u hle hPu
    · right
      obtain ⟨v, hvlt, hadj, hpar⟩ := exists_inward_knight_of_shell_ge3 u (by omega)
      refine ⟨v, hvlt, hadj, ?_⟩
      unfold evenCb at hPu ⊢; simp only [beq_eq_false_iff_ne] at hPu; simp only [beq_iff_eq]; omega

/-- **Theorem 1B (Zero-Defect 1-Knight Unjamming to Odd Checkerboard via `(2, -1)`):** -/
theorem seed_2_m1_eq_odd_cb :
    ∀ p : Int × Int, seededLfmis knightAdjB [(2, -1)] p = oddCb p := by
  apply seededLfmis_unique knightAdjB [(2, -1)] oddCb
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; decide
  · exact oddCb_knight_indep
  · intro u hPu
    by_cases hle : shell u ≤ 2
    · exact bdom_of_checkSeedBox [(2, -1)] oddCb checkSeedBox_2_m1 u hle hPu
    · right
      obtain ⟨v, hvlt, hadj, hpar⟩ := exists_inward_knight_of_shell_ge3 u (by omega)
      refine ⟨v, hvlt, hadj, ?_⟩
      unfold oddCb at hPu ⊢; simp only [beq_eq_false_iff_ne] at hPu; simp only [beq_iff_eq]; omega

/-- **Theorem 1C (Zero-Defect 1-Knight Unjamming to Odd Checkerboard via `(-1, 2)`):** -/
theorem seed_m1_2_eq_odd_cb :
    ∀ p : Int × Int, seededLfmis knightAdjB [(-1, 2)] p = oddCb p := by
  apply seededLfmis_unique knightAdjB [(-1, 2)] oddCb
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; decide
  · exact oddCb_knight_indep
  · intro u hPu
    by_cases hle : shell u ≤ 2
    · exact bdom_of_checkSeedBox [(-1, 2)] oddCb checkSeedBox_m1_2 u hle hPu
    · right
      obtain ⟨v, hvlt, hadj, hpar⟩ := exists_inward_knight_of_shell_ge3 u (by omega)
      refine ⟨v, hvlt, hadj, ?_⟩
      unfold oddCb at hPu ⊢; simp only [beq_eq_false_iff_ne] at hPu; simp only [beq_iff_eq]; omega

-- ============================================================================
-- 2. Rectangular Spiral R_n (n ≥ 1) & Universal n ≥ 3 Classification (Theorem 2A)
-- ============================================================================

/-- Rectangular shell of `(x, y)` around the horizontal bar `[0, n - 1] × {0}`. -/
def rectShell (n : Nat) (p : Int × Int) : Nat :=
  let dx : Nat :=
    if p.1 < 0 then (-p.1).toNat
    else if p.1 ≥ (n : Int) then (p.1 - ((n : Int) - 1)).toNat
    else 0
  max dx p.2.natAbs

/-- Cumulative number of cells in shells `0 .. k` of `R_n`: `(2k + 1) * (n + 2k)`. -/
def rectCellsUpTo (n k : Nat) : Nat := (2 * k + 1) * (n + 2 * k)

/-- Counterclockwise rectangular spiral `R_n` (`n ≥ 1`): starts with `(0,0), …, (n-1,0)` (shell 0),
then traverses shell `k ≥ 1` (boundary of `[-k, n-1+k] × [-k, k]`) counterclockwise. -/
def rectIdx (n : Nat) (p : Int × Int) : Nat :=
  let k := rectShell n p
  if k = 0 then p.1.toNat
  else
    let base := (2 * k - 1) * (n + 2 * k - 2)
    let xmax : Int := (n : Int) - 1 + (k : Int)
    let xmin : Int := -(k : Int)
    let ymax : Int := (k : Int)
    let ymin : Int := -(k : Int)
    if p.1 = xmax && p.2 > ymin then
      base + (p.2 - ymin - 1).toNat
    else if p.2 = ymax then
      base + 2 * k + (xmax - 1 - p.1).toNat
    else if p.1 = xmin then
      base + 4 * k + (n - 1) + (ymax - 1 - p.2).toNat
    else
      base + 6 * k + (n - 1) + (p.1 - xmin - 1).toNat

/-- Explicit inverse `rectCoord n : Nat → Int × Int` (defined for `n ≥ 1`). -/
def rectCoord (n : Nat) (m : Nat) : Int × Int :=
  if m < n then ((m : Int), 0)
  else
    -- Find shell k ≥ 1 such that (2k-1)(n+2k-2) ≤ m < (2k+1)(n+2k)
    let rec findShell (k : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => k
      | f + 1 =>
        if m < (2 * k + 1) * (n + 2 * k) then k
        else findShell (k + 1) f
    let k := findShell 1 (m + 1)
    let base := (2 * k - 1) * (n + 2 * k - 2)
    let off := m - base
    let hLen := n - 1 + 2 * k
    let xmax : Int := (n : Int) - 1 + (k : Int)
    let xmin : Int := -(k : Int)
    let ymax : Int := (k : Int)
    let ymin : Int := -(k : Int)
    if off < 2 * k then
      (xmax, ymin + 1 + (off : Int))
    else if off < 2 * k + hLen then
      (xmax - 1 - ((off - 2 * k : Nat) : Int), ymax)
    else if off < 4 * k + hLen then
      (xmin, ymax - 1 - ((off - (2 * k + hLen) : Nat) : Int))
    else
      (xmin + 1 + ((off - (4 * k + hLen) : Nat) : Int), ymin)

private theorem rectShell_eq_cases (n : Nat) (x y : Int) :
    (x < 0 ∧ rectShell n (x, y) = max (-x).toNat y.natAbs) ∨
    (0 ≤ x ∧ x < (n : Int) ∧ rectShell n (x, y) = y.natAbs) ∨
    ((n : Int) ≤ x ∧ rectShell n (x, y) = max (x - ((n : Int) - 1)).toNat y.natAbs) := by
  unfold rectShell; dsimp only
  by_cases h1 : x < 0
  · left; simp [h1]
  · by_cases h2 : x ≥ (n : Int)
    · right; right; simp [h1, h2]
    · right; left; simp [h1, h2]; omega

private theorem rectBase_add_shell (n k : Nat) (hn : n ≥ 1) (hk : k ≥ 1) :
    (2 * k - 1) * (n + 2 * k - 2) + (8 * k + 2 * n - 2) = (2 * k + 1) * (n + 2 * k) := by
  have h1 : 2 * k + 1 = (2 * k - 1) + 2 := by omega
  have h2 : n + 2 * k = (n + 2 * k - 2) + 2 := by omega
  calc (2 * k - 1) * (n + 2 * k - 2) + (8 * k + 2 * n - 2)
      = (2 * k - 1) * (n + 2 * k - 2) + (2 * k - 1) * 2 + (2 * (n + 2 * k - 2) + 2 * 2) := by omega
    _ = (2 * k - 1) * ((n + 2 * k - 2) + 2) + 2 * ((n + 2 * k - 2) + 2) := by rw [Nat.mul_add, Nat.mul_add]
    _ = ((2 * k - 1) + 2) * ((n + 2 * k - 2) + 2) := by rw [← Nat.add_mul]
    _ = (2 * k + 1) * (n + 2 * k) := by rw [← h1, ← h2]

theorem rectIdx_bounds (n : Nat) (hn : n ≥ 1) (p : Int × Int) :
    let k := rectShell n p
    (if k = 0 then 0 else (2 * k - 1) * (n + 2 * k - 2)) ≤ rectIdx n p ∧
    rectIdx n p < (2 * k + 1) * (n + 2 * k) := by
  rcases p with ⟨x, y⟩
  dsimp only
  generalize hkeq : rectShell n (x, y) = k
  unfold rectIdx; rw [hkeq]
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    unfold rectShell at hkeq; dsimp only at hkeq
    constructor
    · omega
    · split at hkeq
      · omega
      · split at hkeq <;> omega
  · simp only [hk0, ↓reduceIte]
    have hk1 : k ≥ 1 := by omega
    have hstep := rectBase_add_shell n k hn hk1
    have hxy : -(k : Int) ≤ x ∧ x ≤ (n : Int) - 1 + (k : Int) ∧ -(k : Int) ≤ y ∧ y ≤ (k : Int) := by
      unfold rectShell at hkeq; dsimp only at hkeq
      split at hkeq
      · omega
      · split at hkeq <;> omega
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · split
      · next h1 h2 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1
        have hxlt : x < (n : Int) - 1 + (k : Int) := by
          by_cases hxe : x = (n : Int) - 1 + (k : Int)
          · exfalso; exact absurd (by omega : y > -(k : Int)) (h1 hxe)
          · omega
        omega
      · split
        · next h1 h2 h3 => omega
        · next h1 h2 h3 =>
          have hys : y = -(k : Int) := by
            rcases rectShell_eq_cases n x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
            · omega
            · omega
            · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1; omega
          omega

private theorem rectCells_mono (n k1 k2 : Nat) (_hn : n ≥ 1) (h : k1 ≤ k2) :
    (2 * k1 + 1) * (n + 2 * k1) ≤ (2 * k2 + 1) * (n + 2 * k2) := by
  exact Nat.mul_le_mul (by omega) (by omega)

theorem rectIdx_lt_of_shell_lt (n : Nat) (hn : n ≥ 1) (u v : Int × Int)
    (h : rectShell n u < rectShell n v) : rectIdx n u < rectIdx n v := by
  have hu := (rectIdx_bounds n hn u).2
  have hv := (rectIdx_bounds n hn v).1
  have hv1 : rectShell n v ≠ 0 := by omega
  simp only [hv1, ↓reduceIte] at hv
  have hle : rectShell n u ≤ rectShell n v - 1 := by omega
  have hm := rectCells_mono n (rectShell n u) (rectShell n v - 1) hn hle
  have heq1 : 2 * (rectShell n v - 1) + 1 = 2 * rectShell n v - 1 := by omega
  have heq2 : n + 2 * (rectShell n v - 1) = n + 2 * rectShell n v - 2 := by omega
  rw [heq1, heq2] at hm
  omega

/-- Generic well-founded LFMIS along any injective index function `idx : Int × Int → Nat`
with inverse `coord : Nat → Int × Int` (we state uniqueness directly on `idx`, avoiding
redundant `coord` bijection boilerplate!). -/
def anyEarlierBy (_idx : Int × Int → Nat) (coord : Nat → Int × Int)
    (Adj : Int × Int → Int × Int → Bool) (m : Nat) (f : ∀ j < m, Bool) : Bool :=
  let u := coord m
  let rec go (k : Nat) (hk : k ≤ m) : Bool :=
    match k with
    | 0 => false
    | k' + 1 =>
      if Adj (coord k') u && f k' (by omega) then true
      else go k' (by omega)
  go m (Nat.le_refl m)

private theorem anyEarlierBy_true_iff (idx : Int × Int → Nat) (coord : Nat → Int × Int)
    (Adj : Int × Int → Int × Int → Bool) (m : Nat) (f : ∀ j < m, Bool) :
    anyEarlierBy idx coord Adj m f = true ↔
    ∃ (j : Nat) (hj : j < m), Adj (coord j) (coord m) = true ∧ f j hj = true := by
  unfold anyEarlierBy
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      anyEarlierBy.go coord Adj m f (coord m) k hk = true ↔
      ∃ (j : Nat) (hj : j < m), j < k ∧ Adj (coord j) (coord m) = true ∧ f j hj = true := by
    intro k
    induction k with
    | zero => intro hk; unfold anyEarlierBy.go; simp
    | succ k' ih =>
      intro hk; unfold anyEarlierBy.go
      by_cases h : (Adj (coord k') (coord m) && f k' (by omega)) = true
      · rw [if_pos h]; simp only [Bool.and_eq_true] at h
        exact ⟨fun _ => ⟨k', by omega, by omega, h.1, h.2⟩, fun _ => rfl⟩
      · rw [if_neg h, ih (by omega)]
        constructor
        · rintro ⟨j, hj, hjk, ha, hf⟩; exact ⟨j, hj, by omega, ha, hf⟩
        · rintro ⟨j, hj, hjk, ha, hf⟩
          by_cases heq : j = k'
          · subst heq; exfalso; apply h; simp [ha, hf]
          · exact ⟨j, hj, by omega, ha, hf⟩
  rw [hgo m (Nat.le_refl m)]
  exact ⟨fun ⟨j, hj, _, ha, hf⟩ => ⟨j, hj, ha, hf⟩, fun ⟨j, hj, ha, hf⟩ => ⟨j, hj, hj, ha, hf⟩⟩

noncomputable def lfmisByIdx (idx : Int × Int → Nat) (coord : Nat → Int × Int)
    (Adj : Int × Int → Int × Int → Bool) : Nat → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec =>
    !(anyEarlierBy idx coord Adj m rec)

noncomputable def lfmisBy (idx : Int × Int → Nat) (coord : Nat → Int × Int)
    (Adj : Int × Int → Int × Int → Bool) (p : Int × Int) : Bool :=
  lfmisByIdx idx coord Adj (idx p)

theorem lfmisBy_unique (idx : Int × Int → Nat) (coord : Nat → Int × Int)
    (hIC : ∀ m, idx (coord m) = m) (hCI : ∀ p, coord (idx p) = p)
    (Adj : Int × Int → Int × Int → Bool) (P : Int × Int → Bool)
    (hindep : ∀ u v : Int × Int, P u = true → P v = true → Adj u v = false)
    (hbdom : ∀ u : Int × Int, P u = false →
      ∃ v : Int × Int, idx v < idx u ∧ Adj v u = true ∧ P v = true) :
    ∀ p : Int × Int, lfmisBy idx coord Adj p = P p := by
  have hIdx : ∀ m : Nat, lfmisByIdx idx coord Adj m = P (coord m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have heq : lfmisByIdx idx coord Adj m =
          !(anyEarlierBy idx coord Adj m (fun j _ => lfmisByIdx idx coord Adj j)) :=
        WellFounded.fix_eq Nat.lt_wfRel.wf _ m
      rw [heq]
      cases hP : P (coord m)
      · obtain ⟨v, hvlt, hadj, hPv⟩ := hbdom (coord m) hP
        have hlt : idx v < m := by rw [hIC] at hvlt; exact hvlt
        have hex : anyEarlierBy idx coord Adj m (fun j _ => lfmisByIdx idx coord Adj j) = true := by
          rw [anyEarlierBy_true_iff]
          refine ⟨idx v, hlt, ?_, ?_⟩
          · rw [hCI]; exact hadj
          · rw [ih _ hlt, hCI]; exact hPv
        rw [hex]; rfl
      · cases hex : anyEarlierBy idx coord Adj m (fun j _ => lfmisByIdx idx coord Adj j)
        · rfl
        · exfalso
          obtain ⟨j, hj, hadj, hfj⟩ := (anyEarlierBy_true_iff _ _ _ _ _).mp hex
          rw [ih j hj] at hfj
          have h0 := hindep (coord j) (coord m) hfj hP
          rw [hadj] at h0; exact Bool.noConfusion h0
  intro p; unfold lfmisBy; rw [hIdx (idx p), hCI]

-- Bijection of `rectIdx` and `rectCoord` for `n ≥ 1`
private theorem rectFindShell_spec (n m : Nat) (_hn : n ≥ 1) (_hm : m ≥ n) :
    ∀ (k fuel : Nat), (2 * k - 1) * (n + 2 * k - 2) ≤ m →
      m < (2 * (k + fuel) + 1) * (n + 2 * (k + fuel)) → k ≥ 1 →
      let s := rectCoord.findShell n m k fuel
      s ≥ 1 ∧ (2 * s - 1) * (n + 2 * s - 2) ≤ m ∧ m < (2 * s + 1) * (n + 2 * s) := by
  intro k fuel
  induction fuel generalizing k with
  | zero =>
    intro hlo hhi hk; unfold rectCoord.findShell; simp only [Nat.add_zero] at hhi; exact ⟨hk, hlo, hhi⟩
  | succ f ih =>
    intro hlo hhi hk; unfold rectCoord.findShell
    by_cases hlt : m < (2 * k + 1) * (n + 2 * k)
    · rw [if_pos hlt]; exact ⟨hk, hlo, hlt⟩
    · rw [if_neg hlt]
      have hlo' : (2 * (k + 1) - 1) * (n + 2 * (k + 1) - 2) ≤ m := by
        have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have e2 : n + 2 * (k + 1) - 2 = n + 2 * k := by omega
        rw [e1, e2]; omega
      have hhi' : m < (2 * (k + 1 + f) + 1) * (n + 2 * (k + 1 + f)) := by
        have e : k + 1 + f = k + (f + 1) := by omega
        rw [e]; exact hhi
      exact ih (k + 1) hlo' hhi' (by omega)

theorem rectIdx_rectCoord (n : Nat) (hn : n ≥ 1) (m : Nat) :
    rectIdx n (rectCoord n m) = m := by
  unfold rectCoord
  by_cases hmn : m < n
  · rw [if_pos hmn]
    have hsh : rectShell n ((m : Int), 0) = 0 := by
      unfold rectShell; dsimp only; split
      · omega
      · split <;> omega
    unfold rectIdx; rw [hsh]; simp
  · rw [if_neg hmn]
    have hbound : m < (2 * (1 + (m + 1)) + 1) * (n + 2 * (1 + (m + 1))) := by
      have h1 : m + 1 ≤ 2 * (1 + (m + 1)) + 1 := by omega
      have h2 : 1 ≤ n + 2 * (1 + (m + 1)) := by omega
      have h3 := Nat.mul_le_mul h1 h2
      omega
    have hfs := rectFindShell_spec n m hn (by omega) 1 (m + 1) (by simp; omega) hbound (by omega)
    dsimp only at hfs ⊢
    generalize hkeq : rectCoord.findShell n m 1 (m + 1) = k at hfs ⊢
    rcases hfs with ⟨hk1, hlo, hhi⟩
    have hstep := rectBase_add_shell n k hn hk1
    split
    · next h1 =>
      have hsh : rectShell n ((n : Int) - 1 + (k : Int), -(k : Int) + 1 + ((m - (2 * k - 1) * (n + 2 * k - 2) : Nat) : Int)) = k := by
        rcases rectShell_eq_cases n ((n : Int) - 1 + (k : Int)) (-(k : Int) + 1 + ((m - (2 * k - 1) * (n + 2 * k - 2) : Nat) : Int)) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
      unfold rectIdx; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
      rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨trivial, by omega⟩)]; omega
    · split
      · next h1 h2 =>
        have hsh : rectShell n ((n : Int) - 1 + (k : Int) - 1 - ((m - (2 * k - 1) * (n + 2 * k - 2) - 2 * k : Nat) : Int), (k : Int)) = k := by
          rcases rectShell_eq_cases n ((n : Int) - 1 + (k : Int) - 1 - ((m - (2 * k - 1) * (n + 2 * k - 2) - 2 * k : Nat) : Int)) (k : Int) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        unfold rectIdx; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
        rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]; omega
      · split
        · next h1 h2 h3 =>
          have hsh : rectShell n (-(k : Int), (k : Int) - 1 - ((m - (2 * k - 1) * (n + 2 * k - 2) - (2 * k + (n - 1 + 2 * k)) : Nat) : Int)) = k := by
            rcases rectShell_eq_cases n (-(k : Int)) ((k : Int) - 1 - ((m - (2 * k - 1) * (n + 2 * k - 2) - (2 * k + (n - 1 + 2 * k)) : Nat) : Int)) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
          unfold rectIdx; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
          rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              if_neg (by omega)]; omega
        · next h1 h2 h3 =>
          have hsh : rectShell n (-(k : Int) + 1 + ((m - (2 * k - 1) * (n + 2 * k - 2) - (4 * k + (n - 1 + 2 * k)) : Nat) : Int), -(k : Int)) = k := by
            rcases rectShell_eq_cases n (-(k : Int) + 1 + ((m - (2 * k - 1) * (n + 2 * k - 2) - (4 * k + (n - 1 + 2 * k)) : Nat) : Int)) (-(k : Int)) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
          unfold rectIdx; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
          rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              if_neg (by omega), if_neg (by omega)]; omega

private def rectOff (n : Nat) (p : Int × Int) : Nat :=
  let k := rectShell n p
  let x := p.1; let y := p.2
  let xmax : Int := (n : Int) - 1 + (k : Int)
  let xmin : Int := -(k : Int)
  let ymax : Int := (k : Int)
  let ymin : Int := -(k : Int)
  if decide (x = xmax) && decide (y > ymin) then (y - ymin - 1).toNat
  else if y = ymax then 2 * k + (xmax - 1 - x).toNat
  else if x = xmin then 4 * k + (n - 1) + (ymax - 1 - y).toNat
  else 6 * k + (n - 1) + (x - xmin - 1).toNat

private theorem rectOff_spec (n : Nat) (hn : n ≥ 1) (p : Int × Int) (hk : rectShell n p ≥ 1) :
    let k := rectShell n p
    let off := rectOff n p
    let hLen := n - 1 + 2 * k
    (off < 2 * k → p = ((n : Int) - 1 + (k : Int), -(k : Int) + 1 + (off : Int))) ∧
    (2 * k ≤ off ∧ off < 2 * k + hLen → p = ((n : Int) - 1 + (k : Int) - 1 - ((off - 2 * k : Nat) : Int), (k : Int))) ∧
    (2 * k + hLen ≤ off ∧ off < 4 * k + hLen → p = (-(k : Int), (k : Int) - 1 - ((off - (2 * k + hLen) : Nat) : Int))) ∧
    (4 * k + hLen ≤ off → p = (-(k : Int) + 1 + ((off - (4 * k + hLen) : Nat) : Int), -(k : Int))) := by
  rcases p with ⟨x, y⟩; dsimp only [rectOff]
  generalize hkeq : rectShell n (x, y) = k at hk ⊢
  have hb : -(k : Int) ≤ x ∧ x ≤ (n : Int) - 1 + (k : Int) ∧ -(k : Int) ≤ y ∧ y ≤ (k : Int) := by
    rcases rectShell_eq_cases n x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  by_cases h1 : (decide (x = (n : Int) - 1 + (k : Int)) && decide (y > -(k : Int))) = true
  · rw [if_pos h1]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨fun _ => Prod.ext (by omega) (by omega), fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  · rw [if_neg h1]; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1
    by_cases h2 : y = (k : Int)
    · rw [if_pos h2]
      have hxlt : x < (n : Int) - 1 + (k : Int) := by
        by_cases hx : x = (n : Int) - 1 + (k : Int)
        · exact absurd (by omega) (h1 hx)
        · omega
      exact ⟨fun _ => by omega, fun _ => Prod.ext (by omega) (by omega), fun _ => by omega, fun _ => by omega⟩
    · rw [if_neg h2]
      by_cases h3 : x = -(k : Int)
      · rw [if_pos h3]
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => Prod.ext (by omega) (by omega), fun _ => by omega⟩
      · rw [if_neg h3]
        have hys : y = -(k : Int) := by
          rcases rectShell_eq_cases n x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => Prod.ext (by omega) (by omega)⟩

theorem rectIdx_injective (n : Nat) (hn : n ≥ 1) (p q : Int × Int)
    (h : rectIdx n p = rectIdx n q) : p = q := by
  have hsh : rectShell n p = rectShell n q := by
    by_cases hlt : rectShell n p < rectShell n q
    · exfalso; have := rectIdx_lt_of_shell_lt n hn p q hlt; omega
    · by_cases hgt : rectShell n q < rectShell n p
      · exfalso; have := rectIdx_lt_of_shell_lt n hn q p hgt; omega
      · omega
  by_cases hk0 : rectShell n p = 0
  · have hk0' : rectShell n q = 0 := by omega
    rcases p with ⟨x1, y1⟩; rcases q with ⟨x2, y2⟩
    unfold rectIdx at h; rw [hk0, hk0'] at h; simp only [↓reduceIte] at h
    rcases rectShell_eq_cases n x1 y1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
    rcases rectShell_eq_cases n x2 y2 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;>
    exact Prod.ext (by omega) (by omega)
  · have hk1 : rectShell n p ≥ 1 := by omega
    have hk2 : rectShell n q ≥ 1 := by omega
    have hoff : rectOff n p = rectOff n q := by
      have hp : rectIdx n p = (2 * rectShell n p - 1) * (n + 2 * rectShell n p - 2) + rectOff n p := by
        unfold rectIdx rectOff; simp only [hk0, ↓reduceIte]
        by_cases h1 : (decide (p.1 = (n : Int) - 1 + (rectShell n p : Int)) && decide (p.2 > -(rectShell n p : Int))) = true
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : p.2 = (rectShell n p : Int)
          · rw [if_pos h2, if_pos h2]; omega
          · rw [if_neg h2, if_neg h2]
            by_cases h3 : p.1 = -(rectShell n p : Int)
            · rw [if_pos h3, if_pos h3]; omega
            · rw [if_neg h3, if_neg h3]; omega
      have hq : rectIdx n q = (2 * rectShell n q - 1) * (n + 2 * rectShell n q - 2) + rectOff n q := by
        unfold rectIdx rectOff; simp only [show rectShell n q ≠ 0 by omega, ↓reduceIte]
        by_cases h1 : (decide (q.1 = (n : Int) - 1 + (rectShell n q : Int)) && decide (q.2 > -(rectShell n q : Int))) = true
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : q.2 = (rectShell n q : Int)
          · rw [if_pos h2, if_pos h2]; omega
          · rw [if_neg h2, if_neg h2]
            by_cases h3 : q.1 = -(rectShell n q : Int)
            · rw [if_pos h3, if_pos h3]; omega
            · rw [if_neg h3, if_neg h3]; omega
      rw [hp, hq, hsh] at h; omega
    have sp := rectOff_spec n hn p hk1
    have sq := rectOff_spec n hn q hk2
    rw [hsh, hoff] at sp
    by_cases h1 : rectOff n q < 2 * rectShell n q
    · exact (sp.1 h1).trans (sq.1 h1).symm
    · by_cases h2 : rectOff n q < 2 * rectShell n q + (n - 1 + 2 * rectShell n q)
      · exact (sp.2.1 ⟨by omega, h2⟩).trans (sq.2.1 ⟨by omega, h2⟩).symm
      · by_cases h3 : rectOff n q < 4 * rectShell n q + (n - 1 + 2 * rectShell n q)
        · exact (sp.2.2.1 ⟨by omega, h3⟩).trans (sq.2.2.1 ⟨by omega, h3⟩).symm
        · exact (sp.2.2.2 (by omega)).trans (sq.2.2.2 (by omega)).symm

theorem rectCoord_rectIdx (n : Nat) (hn : n ≥ 1) (p : Int × Int) :
    rectCoord n (rectIdx n p) = p :=
  rectIdx_injective n hn _ _ (rectIdx_rectCoord n hn (rectIdx n p))

noncomputable def rectLfmis (n : Nat) (Adj : Int × Int → Int × Int → Bool) (p : Int × Int) : Bool :=
  lfmisBy (rectIdx n) (rectCoord n) Adj p

/-- **Theorem 2A (Universal Rectangular-Spiral Classification for ALL `n ≥ 3`):**
For EVERY integer `n ≥ 3` and EVERY `(x, y) ∈ ℤ²`, the 1-player greedy knight placement
along the rectangular spiral `R_n` is identically `y % 3 == 0` (zero defects, exact density `1/3`). -/
theorem rect_knight_ge3_eq (n : Nat) (hn : n ≥ 3) :
    ∀ p : Int × Int, rectLfmis n knightAdjB p = (p.2 % 3 == 0) := by
  apply lfmisBy_unique (rectIdx n) (rectCoord n)
    (rectIdx_rectCoord n (by omega)) (rectCoord_rectIdx n (by omega))
    knightAdjB (fun p => p.2 % 3 == 0)
  · intro u v hu hv
    simp only [beq_iff_eq] at hu hv
    unfold knightAdjB leaperAdj
    simp only [decide_eq_false_iff_not]; omega
  · intro ⟨x, y⟩ hy
    simp only [beq_eq_false_iff_ne] at hy
    have hyn0 : y ≠ 0 := by omega
    have hlt_sh : ∀ a b : Int × Int, rectShell n a < rectShell n b → rectIdx n a < rectIdx n b :=
      rectIdx_lt_of_shell_lt n (by omega)
    by_cases hypos : y > 0
    · by_cases hmod : y % 3 = 1
      · by_cases hx2 : x ≥ 2
        · refine ⟨(x - 2, y - 1), ?_, by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega, by simp; omega⟩
          exact hlt_sh _ _ (by
            rcases rectShell_eq_cases n (x - 2) (y - 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega)
        · refine ⟨(x + 2, y - 1), ?_, by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega, by simp; omega⟩
          by_cases hshlt : rectShell n (x + 2, y - 1) < rectShell n (x, y)
          · exact hlt_sh _ _ hshlt
          · have hcase : x = 1 ∧ y = 1 ∧ n = 3 := by
              rcases rectShell_eq_cases n (x + 2) (y - 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
              rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
            rcases hcase with ⟨rfl, rfl, rfl⟩; decide
      · by_cases hx1 : x ≥ 1
        · refine ⟨(x - 1, y - 2), hlt_sh _ _ (by
            rcases rectShell_eq_cases n (x - 1) (y - 2) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega),
                  by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega, by simp; omega⟩
        · refine ⟨(x + 1, y - 2), hlt_sh _ _ (by
            rcases rectShell_eq_cases n (x + 1) (y - 2) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega),
                  by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega, by simp; omega⟩
    · by_cases hmod : y % 3 = 2
      · by_cases hx2 : x ≥ 2
        · refine ⟨(x - 2, y + 1), hlt_sh _ _ (by
            rcases rectShell_eq_cases n (x - 2) (y + 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega),
                  by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega, by simp; omega⟩
        · refine ⟨(x + 2, y + 1), ?_, by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; left; omega, by simp; omega⟩
          by_cases hshlt : rectShell n (x + 2, y + 1) < rectShell n (x, y)
          · exact hlt_sh _ _ hshlt
          · have hcase : x = 1 ∧ y = -1 ∧ n = 3 := by
              rcases rectShell_eq_cases n (x + 2) (y + 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
              rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
            rcases hcase with ⟨rfl, rfl, rfl⟩; decide
      · by_cases hx1 : x ≥ 1
        · refine ⟨(x - 1, y + 2), hlt_sh _ _ (by
            rcases rectShell_eq_cases n (x - 1) (y + 2) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega),
                  by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega, by simp; omega⟩
        · refine ⟨(x + 1, y + 2), hlt_sh _ _ (by
            rcases rectShell_eq_cases n (x + 1) (y + 2) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases n x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega),
                  by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega, by simp; omega⟩

-- ============================================================================
-- 3. Hexagonal Glinski 1P Knight Exact Period-5 Rosette (Theorem 4)
-- ============================================================================

/-- Hexagonal shell `k = max(|q|, |r|, |q + r|)` in axial coordinates `(q, r)`. -/
def hexShell (p : Int × Int) : Nat :=
  max (max p.1.natAbs p.2.natAbs) (p.1 + p.2).natAbs

/-- Counterclockwise hexagonal spiral index: shell `0` is `(0, 0) ↦ 0`; shell `k ≥ 1` has `6k`
cells starting at `(k, 0)` with base `1 + 3(k-1)k`. -/
def hexIdx (p : Int × Int) : Nat :=
  let k := hexShell p
  if k = 0 then 0
  else
    let base := 1 + 3 * (k - 1) * k
    let q := p.1; let r := p.2
    if q + r == (k : Int) && decide (q > 0) && decide (r ≥ 0) then base + r.toNat
    else if r == (k : Int) && decide (q ≤ 0) && decide (q > -(k : Int)) then base + k + (-q).toNat
    else if q == -(k : Int) && decide (r > 0) && decide (r ≤ (k : Int)) then base + 2 * k + ((k : Int) - r).toNat
    else if q + r == -(k : Int) && decide (q < 0) && decide (r ≤ 0) then base + 3 * k + (-r).toNat
    else if r == -(k : Int) && decide (q ≥ 0) && decide (q < (k : Int)) then base + 4 * k + q.toNat
    else base + 5 * k + ((k : Int) + r).toNat

/-- Explicit inverse `hexCoord : Nat → Int × Int`. -/
def hexCoord (m : Nat) : Int × Int :=
  if m = 0 then (0, 0)
  else
    let rec findHexShell (k : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => k
      | f + 1 =>
        if m < 1 + 3 * k * (k + 1) then k
        else findHexShell (k + 1) f
    let k := findHexShell 1 m
    let base := 1 + 3 * (k - 1) * k
    let off := m - base
    if off < k then ((k : Int) - (off : Int), (off : Int))
    else if off < 2 * k then (-((off - k : Nat) : Int), (k : Int))
    else if off < 3 * k then (-(k : Int), (k : Int) - ((off - 2 * k : Nat) : Int))
    else if off < 4 * k then (-(k : Int) + ((off - 3 * k : Nat) : Int), -((off - 3 * k : Nat) : Int))
    else if off < 5 * k then (((off - 4 * k : Nat) : Int), -(k : Int))
    else ((k : Int), -(k : Int) + ((off - 5 * k : Nat) : Int))

/-- The 12 Glinski hexagonal knight moves in axial coordinates `(q, r)`. -/
def glinskiMoves : List (Int × Int) :=
  [(2, 1), (1, 2), (-1, 3), (-2, 3), (-3, 2), (-3, 1),
   (-2, -1), (-1, -2), (1, -3), (2, -3), (3, -2), (3, -1)]

def glinskiAdj (u v : Int × Int) : Bool :=
  let dq := v.1 - u.1
  let dr := v.2 - u.2
  glinskiMoves.any (fun m => m.1 == dq && m.2 == dr)

/-- Global period-5 radius-1 hexagonal rosette `H_0` (7 occupied cells per 25, density `7/25`). -/
def hexRosette (p : Int × Int) : Bool :=
  let qm := p.1 % 5
  let rm := p.2 % 5
  (qm == 0 && (rm == 0 || rm == 1 || rm == 4)) ||
  (qm == 1 && (rm == 0 || rm == 4)) ||
  (qm == 4 && (rm == 0 || rm == 1))

/-- 3-coloring upper benchmark `(q - r) % 3 == 0` (density `1/3`) is an independent set for
all 12 Glinski hexagonal knight moves! -/
theorem hex_glinski_3col_indep (u v : Int × Int)
    (hu : (u.1 - u.2) % 3 = 0) (hv : (v.1 - v.2) % 3 = 0) : glinskiAdj u v = false := by
  unfold glinskiAdj glinskiMoves
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
             Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem hexRosette_indep (u v : Int × Int)
    (hu : hexRosette u = true) (hv : hexRosette v = true) : glinskiAdj u v = false := by
  unfold glinskiAdj glinskiMoves
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
             Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  unfold hexRosette at hu hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hu hv
  omega

private theorem hexBase_add_shell (k : Nat) (hk : k ≥ 1) :
    1 + 3 * (k - 1) * k + 6 * k = 1 + 3 * k * (k + 1) := by
  have h1 : k = (k - 1) + 1 := by omega
  have h2 : 3 * k * (k + 1) = 3 * k * k + 3 * k := by rw [Nat.mul_add, Nat.mul_one]
  have h3 : 3 * k * k = 3 * (k - 1) * k + 3 * k := by
    have ha : 3 * ((k - 1) + 1) * k = (3 * (k - 1) + 3) * k := by rw [Nat.mul_add, Nat.mul_one]
    have hb : (3 * (k - 1) + 3) * k = 3 * (k - 1) * k + 3 * k := Nat.add_mul _ _ _
    rw [← h1] at ha; omega
  omega

theorem hexIdx_bounds (p : Int × Int) :
    let k := hexShell p
    (if k = 0 then 0 else 1 + 3 * (k - 1) * k) ≤ hexIdx p ∧
    hexIdx p < 1 + 3 * k * (k + 1) := by
  rcases p with ⟨q, r⟩; dsimp only
  generalize hkeq : hexShell (q, r) = k
  unfold hexIdx; rw [hkeq]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ↓reduceIte]
    have hstep := hexBase_add_shell k (by omega)
    have hb : -(k : Int) ≤ q ∧ q ≤ (k : Int) ∧ -(k : Int) ≤ r ∧ r ≤ (k : Int) ∧
              -(k : Int) ≤ q + r ∧ q + r ≤ (k : Int) := by
      unfold hexShell at hkeq; dsimp only at hkeq; omega
    split
    · next h => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
    · split
      · next h1 h2 => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2; omega
      · split
        · next h1 h2 h3 => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3; omega
        · split
          · next h1 h2 h3 h4 => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4; omega
          · split
            · next h1 h2 h3 h4 h5 => simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h5; omega
            · next h1 h2 h3 h4 h5 =>
              have hq : q = (k : Int) ∧ r < 0 := by
                unfold hexShell at hkeq; dsimp only at hkeq
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at h1 h2 h3 h4 h5
                omega
              omega

theorem hexIdx_lt_of_shell_lt (u v : Int × Int) (h : hexShell u < hexShell v) :
    hexIdx u < hexIdx v := by
  have hu := (hexIdx_bounds u).2
  have hv := (hexIdx_bounds v).1
  have hv1 : hexShell v ≠ 0 := by omega
  simp only [hv1, ↓reduceIte] at hv
  have hle : hexShell u ≤ hexShell v - 1 := by omega
  have hmul : hexShell u * (hexShell u + 1) ≤ (hexShell v - 1) * hexShell v := by
    have : hexShell u + 1 ≤ hexShell v := by omega
    exact Nat.mul_le_mul hle this
  have h3 : 3 * (hexShell u * (hexShell u + 1)) ≤ 3 * ((hexShell v - 1) * hexShell v) :=
    Nat.mul_le_mul_left 3 hmul
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h3
  omega

private theorem findHexShell_spec (m : Nat) (_hm : m ≥ 1) :
    ∀ (k fuel : Nat), 1 + 3 * (k - 1) * k ≤ m → m < 1 + 3 * (k + fuel) * (k + fuel + 1) → k ≥ 1 →
      let s := hexCoord.findHexShell m k fuel
      s ≥ 1 ∧ 1 + 3 * (s - 1) * s ≤ m ∧ m < 1 + 3 * s * (s + 1) := by
  intro k fuel
  induction fuel generalizing k with
  | zero => intro hlo hhi hk; unfold hexCoord.findHexShell; simp only [Nat.add_zero] at hhi; exact ⟨hk, hlo, hhi⟩
  | succ f ih =>
    intro hlo hhi hk; unfold hexCoord.findHexShell
    by_cases hlt : m < 1 + 3 * k * (k + 1)
    · rw [if_pos hlt]; exact ⟨hk, hlo, hlt⟩
    · rw [if_neg hlt]
      have hlo' : 1 + 3 * (k + 1 - 1) * (k + 1) ≤ m := by
        simp only [Nat.add_sub_cancel]; omega
      have hhi' : m < 1 + 3 * (k + 1 + f) * (k + 1 + f + 1) := by
        have e : k + 1 + f = k + (f + 1) := by omega
        rw [e]; exact hhi
      exact ih (k + 1) hlo' hhi' (by omega)

theorem hexIdx_hexCoord (m : Nat) : hexIdx (hexCoord m) = m := by
  unfold hexCoord
  by_cases hm0 : m = 0
  · subst hm0; decide
  · rw [if_neg hm0]
    have hbound : m < 1 + 3 * (1 + m) * (1 + m + 1) := by
      have h1 : 1 + m ≤ (1 + m) * (1 + m + 1) := Nat.le_mul_of_pos_right (1 + m) (by omega)
      have h2 : 3 * (1 + m) ≤ 3 * ((1 + m) * (1 + m + 1)) := Nat.mul_le_mul_left 3 h1
      rw [← Nat.mul_assoc] at h2; omega
    have hfs := findHexShell_spec m (by omega) 1 m (by simp; omega) hbound (by omega)
    dsimp only at hfs ⊢
    generalize hkeq : hexCoord.findHexShell m 1 m = k at hfs ⊢
    rcases hfs with ⟨hk1, hlo, hhi⟩
    have hstep := hexBase_add_shell k hk1
    split
    · next h1 =>
      have hsh : hexShell ((k : Int) - ((m - (1 + 3 * (k - 1) * k) : Nat) : Int), ((m - (1 + 3 * (k - 1) * k) : Nat) : Int)) = k := by
        unfold hexShell; dsimp only; omega
      unfold hexIdx; dsimp only; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
      rw [if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; refine ⟨⟨by omega, by omega⟩, by omega⟩)]; omega
    · split
      · next h1 h2 =>
        have hsh : hexShell (-((m - (1 + 3 * (k - 1) * k) - k : Nat) : Int), (k : Int)) = k := by
          unfold hexShell; dsimp only; omega
        unfold hexIdx; dsimp only; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
        rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
            if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; refine ⟨⟨trivial, by omega⟩, by omega⟩)]; omega
      · split
        · next h1 h2 h3 =>
          have hsh : hexShell (-(k : Int), (k : Int) - ((m - (1 + 3 * (k - 1) * k) - 2 * k : Nat) : Int)) = k := by
            unfold hexShell; dsimp only; omega
          unfold hexIdx; dsimp only; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
          rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
              if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
              if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; refine ⟨⟨trivial, by omega⟩, by omega⟩)]; omega
        · split
          · next h1 h2 h3 h4 =>
            have hsh : hexShell (-(k : Int) + ((m - (1 + 3 * (k - 1) * k) - 3 * k : Nat) : Int), -((m - (1 + 3 * (k - 1) * k) - 3 * k : Nat) : Int)) = k := by
              unfold hexShell; dsimp only; omega
            unfold hexIdx; dsimp only; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
            rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; refine ⟨⟨by omega, by omega⟩, by omega⟩)]; omega
          · split
            · next h1 h2 h3 h4 h5 =>
              have hsh : hexShell (((m - (1 + 3 * (k - 1) * k) - 4 * k : Nat) : Int), -(k : Int)) = k := by
                unfold hexShell; dsimp only; omega
              unfold hexIdx; dsimp only; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
              rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; refine ⟨⟨trivial, by omega⟩, by omega⟩)]; omega
            · next h1 h2 h3 h4 h5 =>
              have hsh : hexShell ((k : Int), -(k : Int) + ((m - (1 + 3 * (k - 1) * k) - 5 * k : Nat) : Int)) = k := by
                unfold hexShell; dsimp only; omega
              unfold hexIdx; dsimp only; rw [hsh]; simp only [show k ≠ 0 by omega, ↓reduceIte]
              rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega),
                  if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨ha, hb⟩, hc⟩; omega)]; omega

private def hexOff (p : Int × Int) : Nat :=
  let k := hexShell p
  let q := p.1; let r := p.2
  if q + r == (k : Int) && decide (q > 0) && decide (r ≥ 0) then r.toNat
  else if r == (k : Int) && decide (q ≤ 0) && decide (q > -(k : Int)) then k + (-q).toNat
  else if q == -(k : Int) && decide (r > 0) && decide (r ≤ (k : Int)) then 2 * k + ((k : Int) - r).toNat
  else if q + r == -(k : Int) && decide (q < 0) && decide (r ≤ 0) then 3 * k + (-r).toNat
  else if r == -(k : Int) && decide (q ≥ 0) && decide (q < (k : Int)) then 4 * k + q.toNat
  else 5 * k + ((k : Int) + r).toNat

private theorem hexOff_spec (p : Int × Int) (hk : hexShell p ≥ 1) :
    let k := hexShell p
    let off := hexOff p
    (off < k → p = ((k : Int) - (off : Int), (off : Int))) ∧
    (k ≤ off ∧ off < 2 * k → p = (-((off - k : Nat) : Int), (k : Int))) ∧
    (2 * k ≤ off ∧ off < 3 * k → p = (-(k : Int), (k : Int) - ((off - 2 * k : Nat) : Int))) ∧
    (3 * k ≤ off ∧ off < 4 * k → p = (-(k : Int) + ((off - 3 * k : Nat) : Int), -((off - 3 * k : Nat) : Int))) ∧
    (4 * k ≤ off ∧ off < 5 * k → p = (((off - 4 * k : Nat) : Int), -(k : Int))) ∧
    (5 * k ≤ off → p = ((k : Int), -(k : Int) + ((off - 5 * k : Nat) : Int))) := by
  rcases p with ⟨q, r⟩; dsimp only [hexOff]
  generalize hkeq : hexShell (q, r) = k at hk ⊢
  have hb : -(k : Int) ≤ q ∧ q ≤ (k : Int) ∧ -(k : Int) ≤ r ∧ r ≤ (k : Int) ∧ -(k : Int) ≤ q + r ∧ q + r ≤ (k : Int) := by
    unfold hexShell at hkeq; dsimp only at hkeq; omega
  by_cases h1 : (q + r == (k : Int) && decide (q > 0) && decide (r ≥ 0)) = true
  · rw [if_pos h1]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    exact ⟨fun _ => Prod.ext (by omega) (by omega), fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  · rw [if_neg h1]
    by_cases h2 : (r == (k : Int) && decide (q ≤ 0) && decide (q > -(k : Int))) = true
    · rw [if_pos h2]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      exact ⟨fun _ => by omega, fun _ => Prod.ext (by omega) (by omega), fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · rw [if_neg h2]
      by_cases h3 : (q == -(k : Int) && decide (r > 0) && decide (r ≤ (k : Int))) = true
      · rw [if_pos h3]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => Prod.ext (by omega) (by omega), fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
      · rw [if_neg h3]
        by_cases h4 : (q + r == -(k : Int) && decide (q < 0) && decide (r ≤ 0)) = true
        · rw [if_pos h4]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
          exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => Prod.ext (by omega) (by omega), fun _ => by omega, fun _ => by omega⟩
        · rw [if_neg h4]
          by_cases h5 : (r == -(k : Int) && decide (q ≥ 0) && decide (q < (k : Int))) = true
          · rw [if_pos h5]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h5
            exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => Prod.ext (by omega) (by omega), fun _ => by omega⟩
          · rw [if_neg h5]
            have hq : q = (k : Int) ∧ r < 0 := by
              unfold hexShell at hkeq; dsimp only at hkeq
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at h1 h2 h3 h4 h5
              omega
            exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => Prod.ext (by omega) (by omega)⟩

private theorem hexIdx_eq_base_add_off (p : Int × Int) (hk : hexShell p ≠ 0) :
    hexIdx p = 1 + 3 * (hexShell p - 1) * hexShell p + hexOff p := by
  unfold hexIdx hexOff; simp only [hk, ↓reduceIte]
  by_cases h1 : (p.1 + p.2 == (hexShell p : Int) && decide (p.1 > 0) && decide (p.2 ≥ 0)) = true
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (p.2 == (hexShell p : Int) && decide (p.1 ≤ 0) && decide (p.1 > -(hexShell p : Int))) = true
    · rw [if_pos h2, if_pos h2]; omega
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : (p.1 == -(hexShell p : Int) && decide (p.2 > 0) && decide (p.2 ≤ (hexShell p : Int))) = true
      · rw [if_pos h3, if_pos h3]; omega
      · rw [if_neg h3, if_neg h3]
        by_cases h4 : (p.1 + p.2 == -(hexShell p : Int) && decide (p.1 < 0) && decide (p.2 ≤ 0)) = true
        · rw [if_pos h4, if_pos h4]; omega
        · rw [if_neg h4, if_neg h4]
          by_cases h5 : (p.2 == -(hexShell p : Int) && decide (p.1 ≥ 0) && decide (p.1 < (hexShell p : Int))) = true
          · rw [if_pos h5, if_pos h5]; omega
          · rw [if_neg h5, if_neg h5]; omega

theorem hexIdx_injective (p q : Int × Int) (h : hexIdx p = hexIdx q) : p = q := by
  have hsh : hexShell p = hexShell q := by
    by_cases hlt : hexShell p < hexShell q
    · exfalso; have := hexIdx_lt_of_shell_lt p q hlt; omega
    · by_cases hgt : hexShell q < hexShell p
      · exfalso; have := hexIdx_lt_of_shell_lt q p hgt; omega
      · omega
  by_cases hk0 : hexShell p = 0
  · have hk0' : hexShell q = 0 := by omega
    rcases p with ⟨q1, r1⟩; rcases q with ⟨q2, r2⟩
    unfold hexShell at hk0 hk0'; dsimp only at hk0 hk0'
    exact Prod.ext (by omega) (by omega)
  · have hk1 : hexShell p ≥ 1 := by omega
    have hk2 : hexShell q ≥ 1 := by omega
    have hoff : hexOff p = hexOff q := by
      rw [hexIdx_eq_base_add_off p hk0, hexIdx_eq_base_add_off q (by omega), hsh] at h; omega
    have sp := hexOff_spec p hk1
    have sq := hexOff_spec q hk2
    rw [hsh, hoff] at sp
    by_cases h1 : hexOff q < hexShell q
    · exact (sp.1 h1).trans (sq.1 h1).symm
    · by_cases h2 : hexOff q < 2 * hexShell q
      · exact (sp.2.1 ⟨by omega, h2⟩).trans (sq.2.1 ⟨by omega, h2⟩).symm
      · by_cases h3 : hexOff q < 3 * hexShell q
        · exact (sp.2.2.1 ⟨by omega, h3⟩).trans (sq.2.2.1 ⟨by omega, h3⟩).symm
        · by_cases h4 : hexOff q < 4 * hexShell q
          · exact (sp.2.2.2.1 ⟨by omega, h4⟩).trans (sq.2.2.2.1 ⟨by omega, h4⟩).symm
          · by_cases h5 : hexOff q < 5 * hexShell q
            · exact (sp.2.2.2.2.1 ⟨by omega, h5⟩).trans (sq.2.2.2.2.1 ⟨by omega, h5⟩).symm
            · exact (sp.2.2.2.2.2 (by omega)).trans (sq.2.2.2.2.2 (by omega)).symm

theorem hexCoord_hexIdx (p : Int × Int) : hexCoord (hexIdx p) = p :=
  hexIdx_injective _ _ (hexIdx_hexCoord (hexIdx p))

noncomputable def hexLfmis (Adj : Int × Int → Int × Int → Bool) (p : Int × Int) : Bool :=
  lfmisBy hexIdx hexCoord Adj p

private def checkHexBase3 : Bool :=
  let coords : List Int := [-3, -2, -1, 0, 1, 2, 3]
  coords.all fun q => coords.all fun r =>
    if hexShell (q, r) > 3 then true
    else if hexRosette (q, r) then true
    else glinskiMoves.any (fun d =>
      let v := (q + d.1, r + d.2)
      decide (hexIdx v < hexIdx (q, r)) && hexRosette v)

private theorem checkHexBase3_ok : checkHexBase3 = true := by decide

private def checkHexConeRow (qs : List Int) : Bool :=
  let rs : List Int := [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8]
  qs.all fun a => rs.all fun b =>
    if hexShell (a, b) < 4 || hexShell (a, b) > 8 || hexRosette (a, b) then true
    else glinskiMoves.any (fun d =>
      decide (hexShell (a + d.1, b + d.2) < hexShell (a, b)) && hexRosette (a + d.1, b + d.2))

private theorem checkHexCone_q1 : checkHexConeRow [-8, -7, -6, -5] = true := by decide
private theorem checkHexCone_q2 : checkHexConeRow [-4, -3, -2, -1, 0] = true := by decide
private theorem checkHexCone_q3 : checkHexConeRow [1, 2, 3, 4] = true := by decide
private theorem checkHexCone_q4 : checkHexConeRow [5, 6, 7, 8] = true := by decide

private theorem checkHexCone48_pt (q r : Int) (hk4 : hexShell (q, r) ≥ 4) (hk8 : hexShell (q, r) ≤ 8)
    (hf : hexRosette (q, r) = false) :
    ∃ d ∈ glinskiMoves, hexShell (q + d.1, r + d.2) < hexShell (q, r) ∧ hexRosette (q + d.1, r + d.2) = true := by
  have hqb : -8 ≤ q ∧ q ≤ 8 := by unfold hexShell at hk8; dsimp only at hk8; omega
  have hr0 : r ∈ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] : List Int) := by
    unfold hexShell at hk8; dsimp only at hk8; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hrow : ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] : List Int).all (fun b =>
      if hexShell (q, b) < 4 || hexShell (q, b) > 8 || hexRosette (q, b) then true
      else glinskiMoves.any (fun d =>
        decide (hexShell (q + d.1, b + d.2) < hexShell (q, b)) && hexRosette (q + d.1, b + d.2))) = true := by
    by_cases h1 : q ≤ -5
    · exact List.all_eq_true.mp checkHexCone_q1 q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · by_cases h2 : q ≤ 0
      · exact List.all_eq_true.mp checkHexCone_q2 q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      · by_cases h3 : q ≤ 4
        · exact List.all_eq_true.mp checkHexCone_q3 q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        · exact List.all_eq_true.mp checkHexCone_q4 q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have h2 := List.all_eq_true.mp hrow r hr0
  have hcond : (decide (hexShell (q, r) < 4) || decide (hexShell (q, r) > 8) || hexRosette (q, r)) = false := by
    simp [show ¬(hexShell (q, r) < 4) by omega, show ¬(hexShell (q, r) > 8) by omega, hf]
  rw [if_neg (by rw [hcond]; decide)] at h2
  obtain ⟨d, hd, hok⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨d, hd, hok.1, hok.2⟩

private theorem hexRosette_shift (a b sq sr : Int) :
    hexRosette (a + 5 * sq, b + 5 * sr) = hexRosette (a, b) := by
  unfold hexRosette; simp [Int.add_mul_emod_self_left]

private theorem hexShell_triangle_step (a b sq sr : Int)
    (hsq : sq.natAbs ≤ 1) (hsr : sr.natAbs ≤ 1) (hsum : (sq + sr).natAbs ≤ 1) :
    hexShell (a + 5 * sq, b + 5 * sr) ≤ hexShell (a, b) + 5 := by
  unfold hexShell; dsimp only; omega

private theorem hexInward_same_sign (q r : Int) (hk : hexShell (q, r) ≥ 9)
    (hs : (q ≥ 0 ∧ r ≥ 0) ∨ (q ≤ 0 ∧ r ≤ 0)) :
    ∃ sq sr : Int, sq.natAbs ≤ 1 ∧ sr.natAbs ≤ 1 ∧ (sq + sr).natAbs ≤ 1 ∧
      hexShell (q - 5 * sq, r - 5 * sr) = hexShell (q, r) - 5 := by
  rcases hs with ⟨hq0, hr0⟩ | ⟨hq0, hr0⟩
  · by_cases hq : q ≥ 5
    · exact ⟨1, 0, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
  · by_cases hq : q ≤ -5
    · exact ⟨-1, 0, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
    · exact ⟨0, -1, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩

private theorem hexInward_opp_sign (q r : Int) (hk : hexShell (q, r) ≥ 9)
    (hs : (q < 0 ∧ r > 0) ∨ (q > 0 ∧ r < 0)) :
    ∃ sq sr : Int, sq.natAbs ≤ 1 ∧ sr.natAbs ≤ 1 ∧ (sq + sr).natAbs ≤ 1 ∧
      hexShell (q - 5 * sq, r - 5 * sr) = hexShell (q, r) - 5 := by
  rcases hs with ⟨hq0, hr0⟩ | ⟨hq0, hr0⟩
  · by_cases hq : q ≤ -5
    · by_cases hr : r ≥ 5
      · exact ⟨-1, 1, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
      · exact ⟨-1, 0, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
  · by_cases hq : q ≥ 5
    · by_cases hr : r ≤ -5
      · exact ⟨1, -1, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
      · exact ⟨1, 0, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩
    · exact ⟨0, -1, by decide, by decide, by decide, by unfold hexShell at hk ⊢; dsimp only at hk ⊢; omega⟩

private theorem hexInward_exists_unit_shift (q r : Int) (hk : hexShell (q, r) ≥ 9) :
    ∃ sq sr : Int, sq.natAbs ≤ 1 ∧ sr.natAbs ≤ 1 ∧ (sq + sr).natAbs ≤ 1 ∧
      hexShell (q - 5 * sq, r - 5 * sr) = hexShell (q, r) - 5 := by
  by_cases h1 : (q ≥ 0 ∧ r ≥ 0) ∨ (q ≤ 0 ∧ r ≤ 0)
  · exact hexInward_same_sign q r hk h1
  · exact hexInward_opp_sign q r hk (by omega)

/-- For any `(q, r)` with `hexShell (q, r) ≥ 4` and `hexRosette (q, r) = false`, there exists a
Glinski knight neighbor in `hexRosette` with strictly smaller `hexShell`! -/
private theorem hexRosette_strict_inward (q r : Int) (hk : hexShell (q, r) ≥ 4)
    (hf : hexRosette (q, r) = false) :
    ∃ d ∈ glinskiMoves, hexShell (q + d.1, r + d.2) < hexShell (q, r) ∧ hexRosette (q + d.1, r + d.2) = true := by
  have hgen : ∀ (k : Nat) (q r : Int), hexShell (q, r) = k → k ≥ 4 → hexRosette (q, r) = false →
      ∃ d ∈ glinskiMoves, hexShell (q + d.1, r + d.2) < hexShell (q, r) ∧ hexRosette (q + d.1, r + d.2) = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro q r hkeq hk4 hf
      by_cases hle8 : k ≤ 8
      · exact checkHexCone48_pt q r (by omega) (by omega) hf
      · obtain ⟨sq, sr, hsq, hsr, hsum, hsh'⟩ := hexInward_exists_unit_shift q r (by omega)
        have hrf' : hexRosette (q - 5 * sq, r - 5 * sr) = false := by
          have := hexRosette_shift (q - 5 * sq) (r - 5 * sr) sq sr
          rw [show q - 5 * sq + 5 * sq = q by omega, show r - 5 * sr + 5 * sr = r by omega] at this
          rw [← this]; exact hf
        obtain ⟨d, hd, hlt', hrt'⟩ := ih (k - 5) (by omega) (q - 5 * sq) (r - 5 * sr) (by omega) (by omega) hrf'
        refine ⟨d, hd, ?_, ?_⟩
        · have htri := hexShell_triangle_step (q - 5 * sq + d.1) (r - 5 * sr + d.2) sq sr hsq hsr hsum
          rw [show q - 5 * sq + d.1 + 5 * sq = q + d.1 by omega,
              show r - 5 * sr + d.2 + 5 * sr = r + d.2 by omega] at htri
          omega
        · have := hexRosette_shift (q - 5 * sq + d.1) (r - 5 * sr + d.2) sq sr
          rw [show q - 5 * sq + d.1 + 5 * sq = q + d.1 by omega,
              show r - 5 * sr + d.2 + 5 * sr = r + d.2 by omega] at this
          rw [this]; exact hrt'
  exact hgen (hexShell (q, r)) q r rfl hk hf

/-- **Theorem 4 (Hexagonal Glinski 1P Knight Exact Period-5 Rosette Crystal):**
On the infinite hexagonal lattice under the counterclockwise hex spiral, the greedy Glinski
knight LFMIS is identically the period-5 radius-1 hexagonal rosette `hexRosette` on all of `ℤ²`
(zero defects, zero seams, exact density `7/25 < 1/3`). -/
theorem hex_glinski_eq_rosette :
    ∀ p : Int × Int, hexLfmis glinskiAdj p = hexRosette p := by
  apply lfmisBy_unique hexIdx hexCoord hexIdx_hexCoord hexCoord_hexIdx glinskiAdj hexRosette
  · exact hexRosette_indep
  · intro ⟨q, r⟩ hrf
    by_cases hle3 : hexShell (q, r) ≤ 3
    · have hq : q ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int) := by
        unfold hexShell at hle3; dsimp only at hle3; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hr : r ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int) := by
        unfold hexShell at hle3; dsimp only at hle3; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have h1 := List.all_eq_true.mp checkHexBase3_ok q hq
      have h2 := List.all_eq_true.mp h1 r hr
      simp only [show ¬(hexShell (q, r) > 3) by omega, hrf, ↓reduceIte, Bool.false_eq_true] at h2
      obtain ⟨d, hd, hok⟩ := List.any_eq_true.mp h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨(q + d.1, r + d.2), hok.1, ?_, hok.2⟩
      unfold glinskiAdj
      have hneg : (-d.1, -d.2) ∈ glinskiMoves := by
        simp only [glinskiMoves, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact List.any_eq_true.mpr ⟨(-d.1, -d.2), hneg, by simp; omega⟩
    · obtain ⟨d, hd, hsh, hrt⟩ := hexRosette_strict_inward q r (by omega) hrf
      refine ⟨(q + d.1, r + d.2), hexIdx_lt_of_shell_lt _ _ hsh, ?_, hrt⟩
      unfold glinskiAdj
      have hneg : (-d.1, -d.2) ∈ glinskiMoves := by
        simp only [glinskiMoves, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact List.any_eq_true.mpr ⟨(-d.1, -d.2), hneg, by simp; omega⟩

-- ============================================================================
-- 4. Unique `n = 2` Rectangular-Spiral Anomaly: Exact Half-Plane Coexistence
--    (`r2Pred`, density `5/12`)
-- ============================================================================

/-- Exact global predicate for the unique `n = 2` rectangular spiral `R_2`:
even checkerboard `(x + y) % 2 == 0` in the half-plane `x + y ≤ -3` (density `1/2`),
and shifted `A308885` crystal `knightT0 (x - 1) y` in `x + y > -3` (density `1/3`),
with zero defects and zero seams on all of `ℤ²`! -/
def r2Pred (p : Int × Int) : Bool :=
  if p.1 + p.2 ≤ -3 then (p.1 + p.2) % 2 == 0 else knightT0 (p.1 - 1) p.2

private theorem knightT0_sum_mod6 (x y : Int) (h : knightT0 x y = true) :
    (x + y) % 6 ≠ 2 ∧ (x + y) % 6 ≠ 4 := by
  unfold knightT0 at h
  have h0 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  have h1 : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 := by omega
  rcases h1 with hy | hy | hy | hy | hy | hy <;> simp only [hy] at h <;>
  rcases h0 with hx | hx | hx | hx | hx | hx <;> simp only [hx] at h <;>
  first | exact absurd h (by decide) | omega

private def knightMovesList : List (Int × Int) :=
  [(2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)]

private def checkKnightT0Indep : Bool :=
  let rs : List Int := [0, 1, 2, 3, 4, 5]
  rs.all fun rx => rs.all fun ry =>
    if knightT0 rx ry then
      knightMovesList.all fun d => !(knightT0 ((rx + d.1) % 6) ((ry + d.2) % 6))
    else true

private theorem checkKnightT0Indep_ok : checkKnightT0Indep = true := by decide

private theorem knightT0_indep (u v : Int × Int)
    (hu : knightT0 u.1 u.2 = true) (hv : knightT0 v.1 v.2 = true) :
    knightAdjB u v = false := by
  unfold knightAdjB leaperAdj
  simp only [decide_eq_false_iff_not]
  intro hadj
  have hmod : ∀ a b : Int, knightT0 a b = knightT0 (a % 6) (b % 6) := by
    intro a b; unfold knightT0; simp
  have hrx : u.1 % 6 ∈ ([0, 1, 2, 3, 4, 5] : List Int) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hry : u.2 % 6 ∈ ([0, 1, 2, 3, 4, 5] : List Int) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 := List.all_eq_true.mp checkKnightT0Indep_ok (u.1 % 6) hrx
  have h2 := List.all_eq_true.mp h1 (u.2 % 6) hry
  rw [hmod u.1 u.2] at hu
  rw [if_pos hu] at h2
  have hdmem : (v.1 - u.1, v.2 - u.2) ∈ knightMovesList := by
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : v.1 - u.1 = 2 ∨ v.1 - u.1 = -2 := by omega
      have hb : v.2 - u.2 = 1 ∨ v.2 - u.2 = -1 := by omega
      rcases ha with a | a <;> rcases hb with b | b <;> (rw [a, b]; decide)
    · have ha : v.1 - u.1 = 1 ∨ v.1 - u.1 = -1 := by omega
      have hb : v.2 - u.2 = 2 ∨ v.2 - u.2 = -2 := by omega
      rcases ha with a | a <;> rcases hb with b | b <;> (rw [a, b]; decide)
  have h3 := List.all_eq_true.mp h2 (v.1 - u.1, v.2 - u.2) hdmem
  have hvx : (u.1 % 6 + (v.1 - u.1)) % 6 = v.1 % 6 := by omega
  have hvy : (u.2 % 6 + (v.2 - u.2)) % 6 = v.2 % 6 := by omega
  rw [hvx, hvy, ← hmod v.1 v.2, hv] at h3
  exact Bool.noConfusion h3

theorem r2Pred_indep (u v : Int × Int)
    (hu : r2Pred u = true) (hv : r2Pred v = true) : knightAdjB u v = false := by
  unfold r2Pred at hu hv
  by_cases h1 : u.1 + u.2 ≤ -3 <;> by_cases h2 : v.1 + v.2 ≤ -3
  · rw [if_pos h1] at hu; rw [if_pos h2] at hv
    simp only [beq_iff_eq] at hu hv
    unfold knightAdjB leaperAdj; simp only [decide_eq_false_iff_not]; omega
  · rw [if_pos h1] at hu; rw [if_neg h2] at hv
    simp only [beq_iff_eq] at hu
    have hsum := knightT0_sum_mod6 (v.1 - 1) v.2 hv
    unfold knightAdjB leaperAdj; simp only [decide_eq_false_iff_not]; omega
  · rw [if_neg h1] at hu; rw [if_pos h2] at hv
    simp only [beq_iff_eq] at hv
    have hsum := knightT0_sum_mod6 (u.1 - 1) u.2 hu
    unfold knightAdjB leaperAdj; simp only [decide_eq_false_iff_not]; omega
  · rw [if_neg h1] at hu; rw [if_neg h2] at hv
    have hi := knightT0_indep (u.1 - 1, u.2) (v.1 - 1, v.2) hu hv
    unfold knightAdjB leaperAdj at hi ⊢
    simp only [decide_eq_false_iff_not] at hi ⊢
    intro h; apply hi; omega

private def checkR2Base3 : Bool :=
  let xs : List Int := [-3, -2, -1, 0, 1, 2, 3, 4]
  let ys : List Int := [-3, -2, -1, 0, 1, 2, 3]
  xs.all fun x => ys.all fun y =>
    if rectShell 2 (x, y) > 3 || r2Pred (x, y) then true
    else knightMovesList.any (fun d =>
      decide (rectIdx 2 (x + d.1, y + d.2) < rectIdx 2 (x, y)) && r2Pred (x + d.1, y + d.2))

private theorem checkR2Base3_ok : checkR2Base3 = true := by decide

private def checkR2ConeRow (xs : List Int) : Bool :=
  let ys : List Int := [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  xs.all fun x => ys.all fun y =>
    let k := rectShell 2 (x, y)
    if k < 4 || k > 9 || r2Pred (x, y) || (decide (x = -(k : Int)) && decide (y = (k : Int) - 2) && (k % 3 == 0)) then true
    else knightMovesList.any (fun d =>
      decide (rectShell 2 (x + d.1, y + d.2) < k) && r2Pred (x + d.1, y + d.2))

private theorem checkR2Cone_x1 : checkR2ConeRow [-9, -8, -7, -6, -5] = true := by decide
private theorem checkR2Cone_x2 : checkR2ConeRow [-4, -3, -2, -1, 0] = true := by decide
private theorem checkR2Cone_x3 : checkR2ConeRow [1, 2, 3, 4, 5] = true := by decide
private theorem checkR2Cone_x4 : checkR2ConeRow [6, 7, 8, 9, 10] = true := by decide

private theorem checkR2Cone49_pt (x y : Int) (hk4 : rectShell 2 (x, y) ≥ 4) (hk9 : rectShell 2 (x, y) ≤ 9)
    (hf : r2Pred (x, y) = false)
    (hnseam : ¬(x = -(rectShell 2 (x, y) : Int) ∧ y = (rectShell 2 (x, y) : Int) - 2 ∧ rectShell 2 (x, y) % 3 = 0)) :
    ∃ d ∈ knightMovesList, rectShell 2 (x + d.1, y + d.2) < rectShell 2 (x, y) ∧ r2Pred (x + d.1, y + d.2) = true := by
  have hxb : -9 ≤ x ∧ x ≤ 10 := by
    rcases rectShell_eq_cases 2 x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  have hy0 : y ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int) := by
    have : -9 ≤ y ∧ y ≤ 9 := by
      rcases rectShell_eq_cases 2 x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hrow : ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int).all (fun y =>
      let k := rectShell 2 (x, y)
      if k < 4 || k > 9 || r2Pred (x, y) || (decide (x = -(k : Int)) && decide (y = (k : Int) - 2) && (k % 3 == 0)) then true
      else knightMovesList.any (fun d =>
        decide (rectShell 2 (x + d.1, y + d.2) < k) && r2Pred (x + d.1, y + d.2))) = true := by
    by_cases h1 : x ≤ -5
    · exact List.all_eq_true.mp checkR2Cone_x1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · by_cases h2 : x ≤ 0
      · exact List.all_eq_true.mp checkR2Cone_x2 x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      · by_cases h3 : x ≤ 5
        · exact List.all_eq_true.mp checkR2Cone_x3 x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        · exact List.all_eq_true.mp checkR2Cone_x4 x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have h2 := List.all_eq_true.mp hrow y hy0
  dsimp only at h2
  have hcond : (decide (rectShell 2 (x, y) < 4) || decide (rectShell 2 (x, y) > 9) || r2Pred (x, y) ||
      (decide (x = -(rectShell 2 (x, y) : Int)) && decide (y = (rectShell 2 (x, y) : Int) - 2) && (rectShell 2 (x, y) % 3 == 0))) = false := by
    have hs : (decide (x = -(rectShell 2 (x, y) : Int)) && decide (y = (rectShell 2 (x, y) : Int) - 2) && (rectShell 2 (x, y) % 3 == 0)) = false := by
      cases h : (decide (x = -(rectShell 2 (x, y) : Int)) && decide (y = (rectShell 2 (x, y) : Int) - 2) && (rectShell 2 (x, y) % 3 == 0))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact hnseam ⟨h.1.1, h.1.2, h.2⟩
    simp [show ¬(rectShell 2 (x, y) < 4) by omega, show ¬(rectShell 2 (x, y) > 9) by omega, hf, hs]
  rw [if_neg (by rw [hcond]; decide)] at h2
  obtain ⟨d, hd, hok⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨d, hd, hok.1, hok.2⟩

private theorem r2Pred_shift_diag (a b : Int) (sx sy : Int) (hsum : sx + sy = 0) :
    r2Pred (a + 6 * sx, b + 6 * sy) = r2Pred (a, b) := by
  unfold r2Pred
  have heq : (a + 6 * sx) + (b + 6 * sy) = a + b := by omega
  rw [heq]
  split
  · rfl
  · unfold knightT0
    have e1 : (a + 6 * sx - 1) % 6 = (a - 1) % 6 := by omega
    have e2 : (b + 6 * sy) % 6 = b % 6 := by omega
    rw [e1, e2]

private theorem r2Pred_shift_pos (a b sx sy : Int) (h1 : a + b > -3) (h2 : (a + 6 * sx) + (b + 6 * sy) > -3) :
    r2Pred (a + 6 * sx, b + 6 * sy) = r2Pred (a, b) := by
  unfold r2Pred
  rw [if_neg (by omega), if_neg (by omega)]
  unfold knightT0
  have e1 : (a + 6 * sx - 1) % 6 = (a - 1) % 6 := by omega
  have e2 : (b + 6 * sy) % 6 = b % 6 := by omega
  rw [e1, e2]

private theorem rectShell2_triangle_step (a b sx sy : Int)
    (hsx : sx.natAbs ≤ 1) (hsy : sy.natAbs ≤ 1) :
    rectShell 2 (a + 6 * sx, b + 6 * sy) ≤ rectShell 2 (a, b) + 6 := by
  rcases rectShell_eq_cases 2 (a + 6 * sx) (b + 6 * sy) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
  rcases rectShell_eq_cases 2 a b with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega

private theorem r2_cb_strict_inward (x y : Int) (hk : rectShell 2 (x, y) ≥ 4)
    (hsum : x + y ≤ -6) (hf : r2Pred (x, y) = false) :
    ∃ d ∈ knightMovesList, rectShell 2 (x + d.1, y + d.2) < rectShell 2 (x, y) ∧ r2Pred (x + d.1, y + d.2) = true := by
  have hodd : (x + y) % 2 = 1 := by
    unfold r2Pred at hf; rw [if_pos (by omega)] at hf; simp only [beq_eq_false_iff_ne] at hf; omega
  have hmk : ∀ dx dy : Int, (dx, dy) ∈ knightMovesList →
      rectShell 2 (x + dx, y + dy) < rectShell 2 (x, y) →
      ∃ d ∈ knightMovesList, rectShell 2 (x + d.1, y + d.2) < rectShell 2 (x, y) ∧ r2Pred (x + d.1, y + d.2) = true := by
    intro dx dy hmem hlt
    have hd : (dx + dy) % 2 = 1 ∧ dx + dy ≤ 3 := by
      simp only [knightMovesList, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h <;> (injection h with h1 h2; subst h1; subst h2; decide)
    refine ⟨(dx, dy), hmem, hlt, ?_⟩
    unfold r2Pred; rw [if_pos (by omega)]; simp only [beq_iff_eq]; omega
  by_cases hx : x ≤ -2
  · by_cases hy : y ≤ -2
    · exact hmk 2 1 (by decide) (by
        rcases rectShell_eq_cases 2 (x + 2) (y + 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
        rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega)
    · by_cases hy1 : y ≥ 1
      · exact hmk 2 (-1) (by decide) (by
          rcases rectShell_eq_cases 2 (x + 2) (y + -1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
          rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega)
      · exact hmk 2 1 (by decide) (by
          rcases rectShell_eq_cases 2 (x + 2) (y + 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
          rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega)
  · by_cases hx2 : x ≥ 2
    · exact hmk (-1) 2 (by decide) (by
        rcases rectShell_eq_cases 2 (x + -1) (y + 2) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
        rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega)
    · exact hmk 1 2 (by decide) (by
        rcases rectShell_eq_cases 2 (x + 1) (y + 2) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
        rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega)

private theorem r2_exists_unit_shift (x y : Int) (hk : rectShell 2 (x, y) ≥ 10) (hsum : x + y ≥ -5) :
    ∃ sx sy : Int, sx.natAbs ≤ 1 ∧ sy.natAbs ≤ 1 ∧
      (sx + sy = 0 ∨ (sx + sy = 1 ∧ x + y ≥ 7) ∨ (sx + sy = 2 ∧ x + y ≥ 13)) ∧
      rectShell 2 (x - 6 * sx, y - 6 * sy) = rectShell 2 (x, y) - 6 ∧
      (x - 6 * sx = -(rectShell 2 (x - 6 * sx, y - 6 * sy) : Int) ∧
       y - 6 * sy = (rectShell 2 (x - 6 * sx, y - 6 * sy) : Int) - 2 ∧
       rectShell 2 (x - 6 * sx, y - 6 * sy) % 3 = 0 →
       x = -(rectShell 2 (x, y) : Int) ∧ y = (rectShell 2 (x, y) : Int) - 2 ∧ rectShell 2 (x, y) % 3 = 0) := by
  by_cases hq2 : (x ≤ -6 ∧ y ≥ 5) ∨ (x ≤ -5 ∧ y ≥ 6) ∨ (x ≤ -4 ∧ y ≥ 10)
  · refine ⟨-1, 1, by decide, by decide, Or.inl (by decide), ?_, ?_⟩
    · rcases rectShell_eq_cases 2 (x - 6 * -1) (y - 6 * 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
      rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
    · intro ⟨ha, hb, hc⟩
      rcases rectShell_eq_cases 2 (x - 6 * -1) (y - 6 * 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
      rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
  · by_cases hq4 : (x ≥ 7 ∧ y ≤ -5) ∨ (x ≥ 6 ∧ y ≤ -6) ∨ (x ≥ 5 ∧ y ≤ -10)
    · refine ⟨1, -1, by decide, by decide, Or.inl (by decide), ?_, ?_⟩
      · rcases rectShell_eq_cases 2 (x - 6 * 1) (y - 6 * -1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
        rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
      · intro ⟨ha, hb, hc⟩
        rcases rectShell_eq_cases 2 (x - 6 * 1) (y - 6 * -1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
        rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
    · by_cases hq1 : (x ≥ 7 ∧ y ≥ 5) ∨ (x ≥ 6 ∧ y ≥ 6)
      · have hge13 : x + y ≥ 13 := by
          rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
        refine ⟨1, 1, by decide, by decide, Or.inr (Or.inr ⟨by decide, hge13⟩), ?_, ?_⟩
        · rcases rectShell_eq_cases 2 (x - 6 * 1) (y - 6 * 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
          rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
        · intro ⟨ha, hb, hc⟩
          rcases rectShell_eq_cases 2 (x - 6 * 1) (y - 6 * 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
          rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
      · by_cases hx7 : x ≥ 7
        · have hx11 : x ≥ 11 := by
            rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
          refine ⟨1, 0, by decide, by decide, Or.inr (Or.inl ⟨by decide, by omega⟩), ?_, ?_⟩
          · rcases rectShell_eq_cases 2 (x - 6 * 1) (y - 6 * 0) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
          · intro ⟨ha, hb, hc⟩
            rcases rectShell_eq_cases 2 (x - 6 * 1) (y - 6 * 0) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
        · have hy10 : y ≥ 10 := by
            rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
          refine ⟨0, 1, by decide, by decide, Or.inr (Or.inl ⟨by decide, by omega⟩), ?_, ?_⟩
          · rcases rectShell_eq_cases 2 (x - 6 * 0) (y - 6 * 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega
          · intro ⟨ha, hb, hc⟩
            rcases rectShell_eq_cases 2 (x - 6 * 0) (y - 6 * 1) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
            rcases rectShell_eq_cases 2 x y with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> omega

private theorem r2Pred_strict_inward (x y : Int) (hk : rectShell 2 (x, y) ≥ 4)
    (hf : r2Pred (x, y) = false)
    (hnseam : ¬(x = -(rectShell 2 (x, y) : Int) ∧ y = (rectShell 2 (x, y) : Int) - 2 ∧ rectShell 2 (x, y) % 3 = 0)) :
    ∃ d ∈ knightMovesList, rectShell 2 (x + d.1, y + d.2) < rectShell 2 (x, y) ∧ r2Pred (x + d.1, y + d.2) = true := by
  have hgen : ∀ (k : Nat) (x y : Int), rectShell 2 (x, y) = k → k ≥ 4 → r2Pred (x, y) = false →
      ¬(x = -(k : Int) ∧ y = (k : Int) - 2 ∧ k % 3 = 0) →
      ∃ d ∈ knightMovesList, rectShell 2 (x + d.1, y + d.2) < rectShell 2 (x, y) ∧ r2Pred (x + d.1, y + d.2) = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x y hkeq hk4 hf hns
      by_cases hcb : x + y ≤ -6
      · exact r2_cb_strict_inward x y (by omega) hcb hf
      · by_cases hle9 : k ≤ 9
        · exact checkR2Cone49_pt x y (by omega) (by omega) hf (by rw [hkeq]; exact hns)
        · obtain ⟨sx, sy, hsx, hsy, hcond, hsh', hse⟩ := r2_exists_unit_shift x y (by omega) (by omega)
          have hpres : ∀ a b : Int, (a - x).natAbs + (b - y).natAbs ≤ 3 →
              r2Pred (a - 6 * sx, b - 6 * sy) = r2Pred (a, b) := by
            intro a b hdist
            have hinv := match hcond with
            | Or.inl h0 => r2Pred_shift_diag (a - 6 * sx) (b - 6 * sy) sx sy h0
            | Or.inr (Or.inl ⟨h1, hge⟩) => r2Pred_shift_pos (a - 6 * sx) (b - 6 * sy) sx sy (by omega) (by omega)
            | Or.inr (Or.inr ⟨h2, hge⟩) => r2Pred_shift_pos (a - 6 * sx) (b - 6 * sy) sx sy (by omega) (by omega)
            rw [show a - 6 * sx + 6 * sx = a by omega, show b - 6 * sy + 6 * sy = b by omega] at hinv
            exact hinv.symm
          have hrf' : r2Pred (x - 6 * sx, y - 6 * sy) = false := by
            rw [hpres x y (by omega)]; exact hf
          have hns' : ¬(x - 6 * sx = -((k - 6 : Nat) : Int) ∧ y - 6 * sy = ((k - 6 : Nat) : Int) - 2 ∧ (k - 6) % 3 = 0) := by
            intro h
            have h' : x = -(rectShell 2 (x, y) : Int) ∧ y = (rectShell 2 (x, y) : Int) - 2 ∧ rectShell 2 (x, y) % 3 = 0 :=
              hse (by rw [hsh', hkeq]; exact h)
            rw [hkeq] at h'; exact hns h'
          obtain ⟨d, hd, hlt', hrt'⟩ := ih (k - 6) (by omega) (x - 6 * sx) (y - 6 * sy) (by omega) (by omega) hrf' hns'
          have hdist : (x + d.1 - x).natAbs + (y + d.2 - y).natAbs ≤ 3 := by
            simp only [knightMovesList, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          refine ⟨d, hd, ?_, ?_⟩
          · have htri := rectShell2_triangle_step (x - 6 * sx + d.1) (y - 6 * sy + d.2) sx sy hsx hsy
            rw [show x - 6 * sx + d.1 + 6 * sx = x + d.1 by omega,
                show y - 6 * sy + d.2 + 6 * sy = y + d.2 by omega] at htri
            omega
          · have := hpres (x + d.1) (y + d.2) hdist
            rw [show x + d.1 - 6 * sx = x - 6 * sx + d.1 by omega,
                show y + d.2 - 6 * sy = y - 6 * sy + d.2 by omega] at this
            rw [← this]; exact hrt'
  exact hgen (rectShell 2 (x, y)) x y rfl hk hf hnseam

/-- **Theorem 2B (Unique `n = 2` Rectangular-Spiral Anomaly — Exact Half-Plane Coexistence):**
On the rectangular spiral `R_2`, the 1-player greedy knight LFMIS is identically `r2Pred` on ALL
of `ℤ²` (zero defects, zero seams!): even checkerboard `(x + y) % 2 == 0` in `x + y ≤ -3`
(density `1/2`) coexisting with `knightT0 (x - 1) y` in `x + y > -3` (density `1/3`), yielding
exact macroscopic density `5/12`. -/
theorem rect_knight_2_eq :
    ∀ p : Int × Int, rectLfmis 2 knightAdjB p = r2Pred p := by
  apply lfmisBy_unique (rectIdx 2) (rectCoord 2)
    (rectIdx_rectCoord 2 (by omega)) (rectCoord_rectIdx 2 (by omega))
    knightAdjB r2Pred
  · exact r2Pred_indep
  · intro ⟨x, y⟩ hrf
    by_cases hle3 : rectShell 2 (x, y) ≤ 3
    · have hx : x ∈ ([-3, -2, -1, 0, 1, 2, 3, 4] : List Int) := by
        have : -3 ≤ x ∧ x ≤ 4 := by
          rcases rectShell_eq_cases 2 x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hy : y ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int) := by
        have : -3 ≤ y ∧ y ≤ 3 := by
          rcases rectShell_eq_cases 2 x y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have h1 := List.all_eq_true.mp checkR2Base3_ok x hx
      have h2 := List.all_eq_true.mp h1 y hy
      have hcond : (decide (rectShell 2 (x, y) > 3) || r2Pred (x, y)) = false := by
        simp [show ¬(rectShell 2 (x, y) > 3) by omega, hrf]
      rw [if_neg (by rw [hcond]; decide)] at h2
      obtain ⟨d, hd, hok⟩ := List.any_eq_true.mp h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨(x + d.1, y + d.2), hok.1, ?_, hok.2⟩
      unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]
      simp only [knightMovesList, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · by_cases hseam : x = -(rectShell 2 (x, y) : Int) ∧ y = (rectShell 2 (x, y) : Int) - 2 ∧ rectShell 2 (x, y) % 3 = 0
      · rcases hseam with ⟨hxk, hyk, hmod⟩
        generalize hkeq : rectShell 2 (x, y) = k at hle3 hxk hyk hmod ⊢
        have hsh_w : rectShell 2 (x + 1, y + 2) = k := by
          rcases rectShell_eq_cases 2 (x + 1) (y + 2) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        refine ⟨(x + 1, y + 2), ?_, by unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]; right; omega, ?_⟩
        · unfold rectIdx; rw [hsh_w, hkeq]
          simp only [show k ≠ 0 by omega, ↓reduceIte]
          rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨_, _⟩; omega),
              if_pos (by omega),
              if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨_, _⟩; omega),
              if_neg (by omega),
              if_pos (by omega)]
          omega
        · unfold r2Pred; rw [if_neg (by omega)]; unfold knightT0
          have hm6 : k % 6 = 0 ∨ k % 6 = 3 := by omega
          rcases hm6 with h6 | h6
          · have e1 : (x + 1 - 1) % 6 = 0 := by omega
            have e2 : (y + 2) % 6 = 0 := by omega
            rw [e1, e2]; decide
          · have e1 : (x + 1 - 1) % 6 = 3 := by omega
            have e2 : (y + 2) % 6 = 3 := by omega
            rw [e1, e2]; decide
      · obtain ⟨d, hd, hsh, hrt⟩ := r2Pred_strict_inward x y (by omega) hrf hseam
        refine ⟨(x + d.1, y + d.2), rectIdx_lt_of_shell_lt 2 (by omega) _ _ hsh, ?_, hrt⟩
        unfold knightAdjB leaperAdj; simp only [decide_eq_true_eq]
        simp only [knightMovesList, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

-- ============================================================================
-- 5. Exact Counting & Density Identities for `R_n (n ≥ 3)`, `R_2`, and Hex
-- ============================================================================

/-- Exact closed-form shell count of `r2Pred` on shell `k` of `R_2` (`k ≥ 3` is period 3). -/
def r2ShellFormula (k : Nat) : Nat :=
  if k = 0 then 2
  else if k = 1 then 3
  else if k = 2 then 3
  else if k % 3 = 0 then 14 * (k / 3) + 1
  else if k % 3 = 1 then 8 * (k / 3) + 2
  else 8 * (k / 3) + 3

/-- Exact cumulative sum of `r2ShellFormula` over shells `0..K`. -/
def r2CumFormula : Nat → Nat
  | 0 => r2ShellFormula 0
  | k + 1 => r2CumFormula k + r2ShellFormula (k + 1)

theorem r2CumFormula_3m (m : Nat) (hm : m ≥ 1) :
    r2CumFormula (3 * m) = 15 * m * m + 5 * m + 3 := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0; decide
    · have ih' := ih (by omega)
      have e : 3 * (m' + 1) = (3 * m' + 2) + 1 := by omega
      rw [e]; unfold r2CumFormula; unfold r2CumFormula; unfold r2CumFormula
      have s1 : r2ShellFormula (3 * m' + 1) = 8 * m' + 2 := by
        unfold r2ShellFormula
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have : (3 * m' + 1) / 3 = m' := by omega
        omega
      have s2 : r2ShellFormula (3 * m' + 2) = 8 * m' + 3 := by
        unfold r2ShellFormula
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have : (3 * m' + 2) / 3 = m' := by omega
        omega
      have s3 : r2ShellFormula (3 * m' + 2 + 1) = 14 * (m' + 1) + 1 := by
        unfold r2ShellFormula
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have : (3 * m' + 2 + 1) / 3 = m' + 1 := by omega
        omega
      rw [ih', s1, s2, s3]
      have hsq : 15 * (m' + 1) * (m' + 1) = 15 * m' * m' + 30 * m' + 15 := by
        rw [Nat.mul_add 15 m' 1, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        omega
      omega

/-- Exact density identity for `R_2`: `12 * C_{R_2}(3m) + 30m = 5 * (6m + 1)(6m + 2) + 26`,
proving asymptotic density `5/12` (the exact arithmetic mean of `1/2` and `1/3`). -/
theorem r2_density_five_twelfths_exact (m : Nat) (hm : m ≥ 1) :
    12 * r2CumFormula (3 * m) + 30 * m = 5 * ((6 * m + 1) * (6 * m + 2)) + 26 := by
  rw [r2CumFormula_3m m hm]
  have h1 : (6 * m + 1) * (6 * m + 2) = 36 * (m * m) + 18 * m + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have h6 : 6 * m * (6 * m) = 36 * (m * m) := by
      calc 6 * m * (6 * m) = 6 * (m * (6 * m)) := Nat.mul_assoc 6 m (6 * m)
        _ = 6 * (6 * (m * m)) := by rw [Nat.mul_left_comm m 6 m]
        _ = 36 * (m * m) := by rw [← Nat.mul_assoc]
    omega
  rw [h1]
  have h2 : 12 * (15 * m * m + 5 * m + 3) = 180 * (m * m) + 60 * m + 36 := by
    have ha : 15 * m * m = 15 * (m * m) := Nat.mul_assoc 15 m m
    rw [ha]; omega
  omega

/-- Exact closed-form shell count of `hexRosette` on hex shell `k` (`k ≥ 1` is period 5). -/
def hexShellFormula (k : Nat) : Nat :=
  if k = 0 then 1
  else if k % 5 = 0 then 18 * (k / 5)
  else if k % 5 = 1 ∨ k % 5 = 4 then 12 * (k / 5) + 6
  else 0

def hexCumFormula : Nat → Nat
  | 0 => hexShellFormula 0
  | k + 1 => hexCumFormula k + hexShellFormula (k + 1)

theorem hexCumFormula_5m (m : Nat) :
    hexCumFormula (5 * m) = 21 * m * m + 9 * m + 1 := by
  induction m with
  | zero => decide
  | succ m' ih =>
    have e : 5 * (m' + 1) = (5 * m' + 4) + 1 := by omega
    rw [e]; unfold hexCumFormula; unfold hexCumFormula; unfold hexCumFormula; unfold hexCumFormula; unfold hexCumFormula
    have s1 : hexShellFormula (5 * m' + 1) = 12 * m' + 6 := by
      unfold hexShellFormula
      rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inl (by omega))]
      have : (5 * m' + 1) / 5 = m' := by omega
      omega
    have s2 : hexShellFormula (5 * m' + 2) = 0 := by
      unfold hexShellFormula
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have s3 : hexShellFormula (5 * m' + 3) = 0 := by
      unfold hexShellFormula
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have s4 : hexShellFormula (5 * m' + 4) = 12 * m' + 6 := by
      unfold hexShellFormula
      rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inr (by omega))]
      have : (5 * m' + 4) / 5 = m' := by omega
      omega
    have s5 : hexShellFormula (5 * m' + 4 + 1) = 18 * (m' + 1) := by
      unfold hexShellFormula
      rw [if_neg (by omega), if_pos (by omega)]
      have : (5 * m' + 4 + 1) / 5 = m' + 1 := by omega
      omega
    rw [ih, s1, s2, s3, s4, s5]
    have hsq : 21 * (m' + 1) * (m' + 1) = 21 * m' * m' + 42 * m' + 21 := by
      rw [Nat.mul_add 21 m' 1, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
      omega
    omega

/-- Exact density identity for Hexagonal Glinski 1P Knight:
`25 * C_Hex(5m) = 7 * (1 + 3 * (5m) * (5m + 1)) + 120m + 18`, proving asymptotic density
`7/25 = 0.28 < 1/3` (strict jamming loss relative to the 3-coloring density `1/3`). -/
theorem hex_density_seven_twentyfifths_exact (m : Nat) :
    25 * hexCumFormula (5 * m) = 7 * (1 + 3 * (5 * m) * (5 * m + 1)) + 120 * m + 18 := by
  rw [hexCumFormula_5m m]
  have h1 : 3 * (5 * m) * (5 * m + 1) = 75 * (m * m) + 15 * m := by
    rw [Nat.mul_add, Nat.mul_one]
    have h5 : 3 * (5 * m) * (5 * m) = 75 * (m * m) := by
      calc 3 * (5 * m) * (5 * m) = (3 * 5) * m * (5 * m) := by rw [Nat.mul_assoc 3 5 m]
        _ = 15 * (m * (5 * m)) := Nat.mul_assoc 15 m (5 * m)
        _ = 15 * (5 * (m * m)) := by rw [Nat.mul_left_comm m 5 m]
        _ = 75 * (m * m) := by rw [← Nat.mul_assoc]
    omega
  rw [h1]
  have h2 : 25 * (21 * m * m + 9 * m + 1) = 525 * (m * m) + 225 * m + 25 := by
    have ha : 21 * m * m = 21 * (m * m) := Nat.mul_assoc 21 m m
    rw [ha]; omega
  omega

end Stendhal
