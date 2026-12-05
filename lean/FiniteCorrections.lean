import Lean

/-! Exact two-colour sum–product thresholds for lower factors 53 and 54.
The statement quantifies over arbitrary Boolean colourings. Only their values on
the interval from 1 to the endpoint matter. All computations below use `decide`.
-/

namespace FiniteCorrections

/-- Every two-colouring has a permitted sum and product of the same colour. -/
def Forces (a N : Nat) : Prop :=
  ∀ c : Nat → Bool, ∃ x y : Nat,
    a ≤ x ∧ x < y ∧ x + y ≤ N ∧ x * y ≤ N ∧ c (x + y) = c (x * y)

/-- The same forcing property with colours defined only on the finite interval. -/
def ForcesOn (a lo N : Nat) : Prop :=
  ∀ c : {n : Nat // lo ≤ n ∧ n ≤ N} → Bool, ∃ x y : Nat, a ≤ x ∧ x < y ∧
    ∃ (hs : lo ≤ x + y ∧ x + y ≤ N) (hp : lo ≤ x * y ∧ x * y ≤ N),
      c ⟨x + y, hs⟩ = c ⟨x * y, hp⟩

theorem finite_interval_iff {a lo N : Nat} (hlo : lo ≤ a) :
    ForcesOn a lo N ↔ Forces a N := by
  constructor
  · intro f c
    obtain ⟨x, y, hx, hxy, hs, hp, hc⟩ := f (fun n => c n.val)
    exact ⟨x, y, hx, hxy, hs.2, hp.2, hc⟩
  · intro f c
    let extend := fun n : Nat => if h : lo ≤ n ∧ n ≤ N then c ⟨n, h⟩ else false
    obtain ⟨x, y, hx, hxy, hs, hp, hc⟩ := f extend
    have hprod : x ≤ x * y := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left x (show 1 ≤ y by omega)
    have hsumI : lo ≤ x + y ∧ x + y ≤ N := ⟨by omega, hs⟩
    have hprodI : lo ≤ x * y ∧ x * y ≤ N := ⟨by omega, hp⟩
    exact ⟨x, y, hx, hxy, hsumI, hprodI, by simpa [extend, hsumI, hprodI] using hc⟩

private def Avoids (a N : Nat) (c : Nat → Bool) : Prop :=
  ∀ x y, a ≤ x → x < y → x + y ≤ N → x * y ≤ N → c (x + y) ≠ c (x * y)

private theorem avoiding_refutes {a N : Nat} {c : Nat → Bool}
    (h : Avoids a N c) : ¬Forces a N := by
  intro f
  obtain ⟨x, y, hx, hxy, hs, hp, hc⟩ := f c
  exact h x y hx hxy hs hp hc

/-! ## Odd cycles for the upper bounds -/

/-- A move lists its two factors. The reversed direction goes from product to sum. -/
private structure Move where
  x : Nat
  y : Nat
  reverse : Bool

private def Move.start (e : Move) := if e.reverse then e.x * e.y else e.x + e.y
private def Move.finish (e : Move) := if e.reverse then e.x + e.y else e.x * e.y

/-- This verifies every pair of factors, both interval bounds, and every junction. -/
private def checkWalk (a N dest : Nat) : List Move → Nat → Bool
  | [], u => decide (u = dest)
  | e :: es, u =>
    if a ≤ e.x ∧ e.x < e.y ∧ e.x + e.y ≤ N ∧ e.x * e.y ≤ N ∧ e.start = u
    then checkWalk a N dest es e.finish
    else false

private def oddLength : List Move → Bool
  | [] => false
  | _ :: es => !(oddLength es)

private theorem bool_flip {u v : Bool} (h : u ≠ v) : u = !v := by
  cases u <;> cases v <;> simp_all

private theorem walk_colours {a N dest : Nat} (c : Nat → Bool)
    (es : List Move) (u : Nat) (hw : checkWalk a N dest es u = true) :
    (∃ x y, a ≤ x ∧ x < y ∧ x + y ≤ N ∧ x * y ≤ N ∧ c (x + y) = c (x * y)) ∨
      c u = (if oddLength es then !(c dest) else c dest) := by
  induction es generalizing u with
  | nil =>
    have he : u = dest := of_decide_eq_true hw
    exact Or.inr (by simp [he, oddLength])
  | cons e es ih =>
    simp only [checkWalk] at hw
    split at hw
    next hv =>
      obtain ⟨hx, hxy, hs, hp, hstart⟩ := hv
      by_cases he : c (e.x + e.y) = c (e.x * e.y)
      · exact Or.inl ⟨e.x, e.y, hx, hxy, hs, hp, he⟩
      · rcases ih e.finish hw with found | ends
        · exact Or.inl found
        · right
          have edge : c e.start = !(c e.finish) := by
            cases hr : e.reverse
            · simpa [Move.start, Move.finish, hr] using bool_flip he
            · simpa [Move.start, Move.finish, hr] using bool_flip (Ne.symm he)
          rw [← hstart, edge, ends]
          cases hodd : oddLength es <;> cases hc : c dest <;> simp [oddLength, hodd, hc]
    next => contradiction

private theorem odd_cycle_forces {a N root : Nat} {es : List Move}
    (hw : checkWalk a N root es root = true) (ho : oddLength es = true) : Forces a N := by
  intro c
  rcases walk_colours c es root hw with found | bad
  · exact found
  · rw [ho] at bad
    cases hc : c root <;> simp [hc] at bad

/-- For a current vertex and an encoded step, the upper bits give the smaller
factor's offset from `a`. The low bit gives the direction. Each reconstructed
move is subsequently checked against the original sum and product conditions. -/
private def decodeMoves (a u : Nat) : List Nat → List Move
  | [] => []
  | k :: ks =>
    let x := a + k / 2
    let rev := k % 2 == 1
    let y := if rev then u / x else u - x
    let e : Move := ⟨x, y, rev⟩
    e :: decodeMoves a e.finish ks

def packedOddCycle (a N root : Nat) (codes : List Nat) : Bool :=
  let es := decodeMoves a root codes
  checkWalk a N root es root && oddLength es

theorem packedCycle_forces {a N root : Nat} {codes : List Nat}
    (h : packedOddCycle a N root codes = true) : Forces a N := by
  simp only [packedOddCycle, Bool.and_eq_true] at h
  exact odd_cycle_forces h.1 h.2

private def cycle53 : List Move :=
  [⟨54, 92, false⟩, ⟨69, 72, true⟩, ⟨54, 87, false⟩, ⟨58, 81, true⟩,
   ⟨55, 84, false⟩, ⟨66, 70, true⟩, ⟨56, 80, false⟩, ⟨64, 70, true⟩,
   ⟨54, 80, false⟩, ⟨60, 72, true⟩, ⟨53, 79, false⟩, ⟨53, 4134, false⟩,
   ⟨159, 1378, true⟩, ⟨153, 1384, false⟩, ⟨102, 2076, true⟩, ⟨72, 2106, false⟩,
   ⟨312, 486, true⟩, ⟨53, 745, false⟩, ⟨149, 265, true⟩, ⟨54, 360, false⟩,
   ⟨135, 144, true⟩, ⟨53, 226, false⟩, ⟨106, 113, true⟩, ⟨53, 166, false⟩,
   ⟨83, 106, true⟩, ⟨54, 135, false⟩, ⟨81, 90, true⟩, ⟨54, 117, false⟩,
   ⟨78, 81, true⟩, ⟨54, 105, false⟩, ⟨70, 81, true⟩, ⟨55, 96, false⟩,
   ⟨66, 80, true⟩]

private def cycle54 : List Move :=
  [⟨54, 105, true⟩, ⟨78, 81, false⟩, ⟨54, 117, true⟩, ⟨81, 90, false⟩,
   ⟨54, 135, true⟩, ⟨90, 99, false⟩, ⟨54, 165, true⟩, ⟨109, 110, false⟩,
   ⟨55, 218, true⟩, ⟨135, 138, false⟩, ⟨54, 345, true⟩, ⟨190, 209, false⟩,
   ⟨55, 722, true⟩, ⟨210, 567, false⟩, ⟨54, 2205, true⟩, ⟨72, 2187, false⟩,
   ⟨54, 2916, true⟩, ⟨70, 2900, false⟩, ⟨203, 1000, true⟩, ⟨231, 972, false⟩,
   ⟨54, 4158, true⟩, ⟨54, 78, true⟩, ⟨60, 72, false⟩, ⟨54, 80, true⟩,
   ⟨64, 70, false⟩, ⟨56, 80, true⟩, ⟨66, 70, false⟩, ⟨55, 84, true⟩,
   ⟨58, 81, false⟩, ⟨54, 87, true⟩, ⟨69, 72, false⟩, ⟨54, 92, true⟩,
   ⟨66, 80, false⟩, ⟨55, 96, true⟩, ⟨70, 81, false⟩]

theorem upper53 : Forces 53 219102 :=
  odd_cycle_forces (es := cycle53) (root := 146) (by decide) (by decide)

theorem upper54 : Forces 54 224532 :=
  odd_cycle_forces (es := cycle54) (root := 5670) (by decide) (by decide)

/-! ## Explicit colourings for the lower bounds -/

/-- Membership in the small class of sums. -/
def coreSum (a s : Nat) : Bool :=
  decide (2 * a + 1 ≤ s ∧ (s ≤ 131 ∨ s = 133))

/-- Products of the small class can only occur up to 4422. Fourteen consecutive
candidate divisors starting at `a` cover every possible smaller factor. -/
private def coreProduct (a p : Nat) : Bool :=
  if p ≤ 4422 then
    (List.range 14).any fun k =>
      let d := a + k
      let q := p / d
      decide (p % d = 0 ∧ d < q) && coreSum a (d + q)
  else false

/-- The finite rectangle used to check that every factorization of a product
gives the same small-class membership. -/
private def rectangle (a : Nat) : Prop :=
  ∀ i j : Fin 31,
    let x := a + i.val
    let y := a + j.val
    x < y → coreProduct a (x * y) = coreSum a (x + y)

set_option maxRecDepth 8192 in
private theorem rectangle53 : rectangle 53 := by
  unfold rectangle
  decide

set_option maxRecDepth 8192 in
private theorem rectangle54 : rectangle 54 := by
  unfold rectangle
  decide

private theorem product_reflects {a x y : Nat} (ha : 53 ≤ a) (h : rectangle a)
    (hx : a ≤ x) (hxy : x < y) : coreProduct a (x * y) = coreSum a (x + y) := by
  by_cases hb : y < a + 31
  · have hi : x - a < 31 := by omega
    have hj : y - a < 31 := by omega
    have h1 : a + (x - a) = x := by omega
    have h2 : a + (y - a) = y := by omega
    simpa only [h1, h2] using h ⟨x - a, hi⟩ ⟨y - a, hj⟩ (by simpa only [h1, h2] using hxy)
  · have hprod := Nat.mul_le_mul (show 53 ≤ x by omega) (show 84 ≤ y by omega)
    have hp : ¬x * y ≤ 4422 := by omega
    have hs : ¬(2 * a + 1 ≤ x + y ∧ (x + y ≤ 131 ∨ x + y = 133)) := by omega
    simp [coreProduct, hp, coreSum, hs]

/-- For both lower factors, the class of sums is closed under all alternative
legal factorizations of a product, including products outside the finite intervals. -/
theorem core_closed {a x y u v : Nat} (ha : a = 53 ∨ a = 54)
    (hx : a ≤ x) (hxy : x < y) (hu : a ≤ u) (huv : u < v) (hp : x * y = u * v) :
    coreSum a (x + y) = coreSum a (u + v) := by
  have check : rectangle a := by
    rcases ha with rfl | rfl
    · exact rectangle53
    · exact rectangle54
  have hmin : 53 ≤ a := by omega
  rw [← product_reflects hmin check hx hxy, hp, product_reflects hmin check hu huv]

/-- Expands the inequality `(x-a)(y-a) ≥ 0` without subtraction. -/
theorem factor_bound {a x y : Nat} (hx : a ≤ x) (hy : a ≤ y) :
    a * (x + y) ≤ x * y + a * a := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hy
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm i a]
  omega

theorem cap_from_bound {a s p m : Nat} (h : a * s ≤ p + a * a)
    (cut : p + a * a < a * (m + 1)) : s ≤ m := by
  by_cases hs : s ≤ m
  · exact hs
  · have hf := Nat.mul_le_mul_left a (show m + 1 ≤ s by omega)
    omega

/-- At or below the largest active sum, colour by the class of sums.
Above it, give each product the opposite colour to its factorizations' sums. -/
def colouring (a cap n : Nat) : Bool :=
  if n ≤ cap then coreSum a n else !(coreProduct a n)

private theorem colouring_avoids {a cap N : Nat} (ha : 53 ≤ a) (check : rectangle a)
    (cutSum : N + a * a < a * (cap + 1)) (cutProd : cap + a * a < a * 132) :
    Avoids a N (colouring a cap) := by
  intro x y hx hxy _ hp
  have bound := factor_bound hx (show a ≤ y by omega)
  have hs : x + y ≤ cap := cap_from_bound bound (by omega)
  have hsmin : 2 * a + 1 ≤ x + y := by omega
  by_cases hv : x * y ≤ cap
  · have hs131 : x + y ≤ 131 := cap_from_bound bound (by omega)
    have hpmin := Nat.mul_le_mul (show 53 ≤ x by omega) (show 54 ≤ y by omega)
    have hpclass : ¬(2 * a + 1 ≤ x * y ∧ (x * y ≤ 131 ∨ x * y = 133)) := by omega
    simp [colouring, hs, hv, coreSum, hsmin, hs131, hpclass]
  · have reflects := product_reflects ha check hx hxy
    simp only [colouring, if_pos hs, if_neg hv, reflects]
    cases coreSum a (x + y) <;> decide

theorem lower53 : ¬Forces 53 219101 :=
  avoiding_refutes (colouring_avoids (cap := 4186) (by decide) rectangle53 (by decide) (by decide))

theorem lower54 : ¬Forces 54 224531 :=
  avoiding_refutes (colouring_avoids (cap := 4211) (by decide) rectangle54 (by decide) (by decide))

/-! ## The least forcing endpoints -/

private theorem forces_mono {a n m : Nat} (hnm : n ≤ m) (h : Forces a n) : Forces a m := by
  intro c
  obtain ⟨x, y, hx, hxy, hs, hp, hc⟩ := h c
  exact ⟨x, y, hx, hxy, Nat.le_trans hs hnm, Nat.le_trans hp hnm, hc⟩

theorem threshold {a k N : Nat} (hn : 0 < k) (lo : ¬Forces a (k - 1))
    (hi : Forces a k) : Forces a N ↔ k ≤ N := by
  constructor
  · intro h
    by_cases b : k ≤ N
    · exact b
    · exact False.elim (lo (forces_mono (by omega) h))
  · intro h
    exact forces_mono h hi

theorem exact53 (N : Nat) : Forces 53 N ↔ 219102 ≤ N :=
  threshold (by decide) lower53 upper53

theorem exact54 (N : Nat) : Forces 54 N ↔ 224532 ≤ N :=
  threshold (by decide) lower54 upper54

theorem interval53 (N : Nat) : ForcesOn 53 1 N ↔ 219102 ≤ N :=
  (finite_interval_iff (by decide)).trans (exact53 N)

theorem interval54 (N : Nat) : ForcesOn 54 1 N ↔ 224532 ≤ N :=
  (finite_interval_iff (by decide)).trans (exact54 N)

#print axioms rectangle53
#print axioms rectangle54
#print axioms core_closed
#print axioms upper53
#print axioms upper54
#print axioms lower53
#print axioms lower54
#print axioms exact53
#print axioms exact54
#print axioms interval53
#print axioms interval54

end FiniteCorrections
