import FiniteCorrections

/-! Sharp two-colour sum–product thresholds for lower factors from 1 through 31.
Each upper certificate is one odd walk. For a ≥ 3 a small closed class of sums
gives a lower colouring; its only exceptional sum is 36 at a = 12.
-/

namespace FiniteCorrections

private structure SmallRow where
  k : Nat
  root : Nat
  codes : List Nat

/-- The multiplier, walk start, and packed factor/direction codes. -/
private def row : Nat → SmallRow
  | 1 => ⟨8, 7, [0, 2, 0]⟩
  | 2 => ⟨6, 14, [1, 4, 1, 3, 0, 4, 1]⟩
  | 3 => ⟨6, 11, [4, 1, 2, 1, 6, 1, 1, 2, 1]⟩
  | 4 => ⟨8, 13, [2, 1, 4, 1, 4, 1, 10, 5, 2, 1, 8, 1, 1]⟩
  | 5 => ⟨10, 70, [1, 8, 1, 6, 3, 6, 3, 14, 7, 10, 1, 1, 2, 1, 4]⟩
  | 6 => ⟨12, 24, [8, 3, 6, 1, 6, 1, 24, 1, 1, 6, 1, 6, 1]⟩
  | 7 => ⟨14, 126, [1, 8, 1, 12, 3, 18, 3, 10, 3, 8, 17, 30, 9, 14, 1, 1, 2, 1, 4]⟩
  | 8 => ⟨16, 168, [1, 10, 1, 16, 9, 16, 1, 16, 1, 8, 3, 8, 13, 16, 1, 1, 2, 1, 8]⟩
  | 9 => ⟨17, 31, [8, 1, 16, 1, 14, 1, 32, 3, 18, 31, 36, 1, 1, 6, 1, 4, 1]⟩
  | 10 => ⟨18, 38, [16, 1, 20, 1, 4, 1, 20, 1, 20, 1, 1, 8, 1, 10, 1, 8, 1]⟩
  | 11 => ⟨22, 36, [2, 11, 0, 0, 23, 8, 43, 18, 39, 2, 27, 0, 23, 0, 13, 0, 7]⟩
  | 12 => ⟨22, 45, [18, 1, 28, 3, 18, 1, 24, 1, 24, 1, 1, 6, 1, 8, 1, 12, 1]⟩
  | 13 => ⟨23, 41, [14, 3, 10, 1, 20, 1, 26, 1, 52, 1, 16, 31, 82, 11, 20, 1, 1, 6, 3, 10, 5, 10, 3]⟩
  | 14 => ⟨22, 43, [14, 1, 14, 1, 14, 1, 28, 1, 46, 3, 28, 1, 2, 23, 60, 1, 1, 4, 1, 8, 3, 8, 1, 12, 3]⟩
  | 15 => ⟨25, 504, [13, 0, 7, 0, 11, 0, 0, 61, 54, 67, 20, 1, 10, 81, 0, 51, 0, 31, 0, 21, 0, 11, 0, 13, 6]⟩
  | 16 => ⟨27, 624, [1, 14, 1, 28, 1, 32, 1, 32, 1, 32, 1, 16, 65, 96, 1, 1, 8, 1, 12, 1, 2, 1, 16]⟩
  | 17 => ⟨31, 53, [2, 9, 2, 11, 0, 0, 29, 12, 33, 14, 95, 4, 51, 0, 35, 0, 25, 0, 13, 2, 19]⟩
  | 18 => ⟨30, 810, [1, 24, 1, 36, 1, 40, 1, 76, 3, 18, 37, 144, 1, 1, 8, 1, 6, 1, 16, 1, 18]⟩
  | 19 => ⟨32, 792, [11, 4, 17, 2, 13, 2, 7, 0, 0, 115, 78, 31, 10, 23, 4, 89, 2, 53, 0, 39, 0, 23, 2, 23, 2, 19, 6]⟩
  | 20 => ⟨31, 792, [9, 2, 15, 0, 11, 0, 5, 0, 0, 61, 16, 21, 24, 61, 0, 61, 2, 51, 0, 35, 0, 21, 0, 21, 0, 17, 4]⟩
  | 21 => ⟨33, 65, [18, 1, 28, 1, 36, 1, 42, 1, 52, 3, 84, 1, 18, 67, 84, 1, 1, 12, 1, 6, 3, 14, 1, 14, 1]⟩
  | 22 => ⟨34, 66, [16, 5, 22, 1, 20, 1, 40, 1, 48, 5, 48, 3, 132, 1, 8, 87, 198, 1, 1, 4, 1, 12, 5, 8, 1, 12, 1, 12, 5]⟩
  | 23 => ⟨38, 71, [18, 3, 26, 3, 30, 1, 46, 1, 74, 1, 98, 3, 20, 87, 62, 3, 46, 1, 1, 14, 3, 10, 3, 14, 3, 14, 7]⟩
  | 24 => ⟨37, 1248, [1, 24, 1, 24, 1, 24, 1, 48, 1, 72, 1, 96, 1, 12, 103, 174, 1, 1, 12, 1, 8, 1, 12, 1, 12, 5, 16]⟩
  | 25 => ⟨43, 83, [28, 3, 34, 1, 50, 1, 50, 1, 122, 1, 28, 3, 34, 175, 200, 1, 1, 10, 3, 20, 7, 18, 3, 26, 3]⟩
  | 26 => ⟨42, 83, [26, 1, 28, 1, 52, 3, 48, 3, 56, 3, 156, 1, 20, 111, 156, 1, 1, 8, 1, 18, 5, 16, 1, 24, 1]⟩
  | 27 => ⟨41, 1530, [7, 18, 1, 30, 1, 36, 7, 36, 1, 48, 1, 108, 1, 108, 1, 18, 139, 192, 1, 1, 12, 1, 16, 3, 12, 7, 10, 3, 14, 3, 14]⟩
  | 28 => ⟨42, 83, [14, 1, 28, 1, 40, 1, 52, 3, 42, 1, 112, 1, 140, 1, 8, 65, 112, 1, 1, 14, 1, 10, 5, 8, 1, 12, 1, 14, 1]⟩
  | 29 => ⟨46, 84, [2, 15, 2, 11, 2, 13, 6, 15, 0, 0, 35, 22, 83, 42, 103, 0, 117, 0, 63, 0, 59, 0, 31, 2, 33, 2, 27, 6, 23]⟩
  | 30 => ⟨45, 1800, [13, 0, 21, 0, 19, 0, 11, 4, 13, 0, 0, 211, 90, 121, 0, 121, 0, 85, 2, 57, 0, 31, 0, 31, 4, 25, 0]⟩
  | 31 => ⟨50, 1938, [15, 2, 15, 10, 19, 4, 17, 2, 7, 0, 0, 249, 172, 47, 18, 179, 2, 111, 0, 61, 2, 61, 0, 33, 0, 17, 2, 31, 6, 19, 6]⟩
  | _ => ⟨0, 0, []⟩

/-- Multiplier of the least forcing endpoint, for 1 ≤ a ≤ 31. -/
def smallMultiplier (a : Nat) := (row a).k

private structure SumClass where
  a : Nat
  last : Nat
  extra : Nat

private def SumClass.limit (r : SumClass) := max r.last r.extra
private def SumClass.prodMax (r : SumClass) := r.limit * r.limit / 4
private def SumClass.width (r : SumClass) :=
  max (r.prodMax / r.a + 1 - r.a) (r.limit + 1 - 2 * r.a)

private def SumClass.inSum (r : SumClass) (s : Nat) : Bool :=
  decide (2 * r.a + 1 ≤ s ∧ (s ≤ r.last ∨ s = r.extra))

private def SumClass.inProduct (r : SumClass) (p : Nat) : Bool :=
  if p ≤ r.prodMax then
    (List.range (r.limit / 2 + 1 - r.a)).any fun i =>
      let d := r.a + i
      let q := p / d
      decide (p % d = 0 ∧ d < q) && r.inSum (d + q)
  else false

/-- The first five bounds extend the finite check to every legal pair. -/
private def lowerCheck (r : SumClass) (cap M : Nat) : Prop :=
  r.prodMax < r.a * (r.a + r.width) ∧ r.limit < 2 * r.a + r.width ∧
  r.limit < r.a * (r.a + 1) ∧ M + r.a * r.a < r.a * (cap + 1) ∧
  cap + r.a * r.a < r.a * (r.last + 1) ∧
  ∀ i j : Fin r.width,
    let x := r.a + i.val
    let y := r.a + j.val
    x < y → r.inProduct (x * y) = r.inSum (x + y)

private instance (r : SumClass) (cap M : Nat) : Decidable (lowerCheck r cap M) := by
  unfold lowerCheck
  infer_instance

private theorem outside_class (r : SumClass) {n : Nat} (hn : r.limit < n) :
    r.inSum n = false := by
  have hl : r.last ≤ r.limit := Nat.le_max_left _ _
  have he : r.extra ≤ r.limit := Nat.le_max_right _ _
  have h : ¬(2 * r.a + 1 ≤ n ∧ (n ≤ r.last ∨ n = r.extra)) := by omega
  simp [SumClass.inSum, h]

private theorem lower_of_check {r : SumClass} {cap M : Nat} (h : lowerCheck r cap M) :
    ¬Forces r.a M := by
  obtain ⟨hprodOut, hsumOut, hminProd, hcap, hsmall, rect⟩ := h
  let c := fun n : Nat => if n ≤ cap then r.inSum n else !(r.inProduct n)
  intro f
  obtain ⟨x, y, hx, hxy, _, hp, heq⟩ := f c
  have bound := factor_bound hx (show r.a ≤ y by omega)
  have hs : x + y ≤ cap := cap_from_bound bound (by omega)
  by_cases hv : x * y ≤ cap
  · have hsLast : x + y ≤ r.last := cap_from_bound bound (by omega)
    have hsFirst : 2 * r.a + 1 ≤ x + y := by omega
    have hpMin := Nat.mul_le_mul hx (show r.a + 1 ≤ y by omega)
    have hpFalse := outside_class r (show r.limit < x * y by omega)
    have hsTrue : r.inSum (x + y) = true := by simp [SumClass.inSum, hsLast, hsFirst]
    simp only [c, if_pos hs, if_pos hv, hsTrue, hpFalse] at heq
    contradiction
  · have reflects : r.inProduct (x * y) = r.inSum (x + y) := by
      by_cases hb : y < r.a + r.width
      · have hi : x - r.a < r.width := by omega
        have hj : y - r.a < r.width := by omega
        have rx : r.a + (x - r.a) = x := by omega
        have ry : r.a + (y - r.a) = y := by omega
        simpa only [rx, ry] using rect ⟨x - r.a, hi⟩ ⟨y - r.a, hj⟩
          (by simpa only [rx, ry] using hxy)
      · have hpMin := Nat.mul_le_mul hx (show r.a + r.width ≤ y by omega)
        have hpOut : ¬x * y ≤ r.prodMax := by omega
        have hsOut := outside_class r (show r.limit < x + y by omega)
        simp [SumClass.inProduct, hpOut, hsOut]
    simp only [c, if_pos hs, if_neg hv, reflects] at heq
    cases hc : r.inSum (x + y) <;> simp [hc] at heq

private def smallClass (a : Nat) : SumClass :=
  ⟨a, a + smallMultiplier a, if a = 12 then 36 else 0⟩

private def smallCap (a : Nat) := a * smallMultiplier a + a - 1
private def smallEnd (a : Nat) := a * a * smallMultiplier a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem allUpper :
    ∀ i : Fin 31, let a := i.val + 1
      packedOddCycle a (smallEnd a) (row a).root (row a).codes = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem allLower :
    ∀ i : Fin 29, let a := i.val + 3
      lowerCheck (smallClass a) (smallCap a) (smallEnd a - 1) := by
  decide

private theorem tinyLower {a M : Nat} (c : Nat → Bool)
    (h : ∀ i j : Fin (M+1), a ≤ i.val → i.val < j.val → i.val + j.val ≤ M →
      i.val * j.val ≤ M → c (i.val + j.val) ≠ c (i.val * j.val)) :
    ¬Forces a M := by
  intro f
  obtain ⟨x, y, hx, hxy, hs, hp, hc⟩ := f c
  exact h ⟨x, by omega⟩ ⟨y, by omega⟩ hx hxy hs hp hc

private theorem firstLower : ¬Forces 1 7 :=
  tinyLower (fun n => [3, 5, 7].contains n) (by decide)

set_option maxRecDepth 8192 in
private theorem secondLower : ¬Forces 2 23 :=
  tinyLower (fun n => [6, 9, 10, 11, 12, 15, 22].contains n) (by decide)

private theorem tableBounds :
    ∀ i : Fin 31, let a := i.val + 1
      0 < smallEnd a ∧ (3 ≤ a → smallMultiplier a ≤ 2 * a) := by decide

theorem small_exact (a : Nat) (ha : 1 ≤ a) (hu : a ≤ 31) (N : Nat) :
    Forces a N ↔ a * a * smallMultiplier a ≤ N := by
  let i : Fin 31 := ⟨a - 1, by omega⟩
  have hi : i.val + 1 = a := by dsimp [i]; omega
  have checked := allUpper i
  change packedOddCycle (i.val + 1) (smallEnd _) (row _).root (row _).codes = true at checked
  rw [hi] at checked
  have up := packedCycle_forces checked
  have positive := (tableBounds i).1
  rw [hi] at positive
  have low : ¬Forces a (smallEnd a - 1) := by
    by_cases h3 : 3 ≤ a
    · let j : Fin 29 := ⟨a - 3, by omega⟩
      have hj : j.val + 3 = a := by dsimp [j]; omega
      have check := allLower j
      change lowerCheck (smallClass (j.val + 3)) (smallCap _) (smallEnd _ - 1) at check
      rw [hj] at check
      exact lower_of_check check
    · have ha12 : a = 1 ∨ a = 2 := by omega
      rcases ha12 with rfl | rfl
      · exact firstLower
      · exact secondLower
  exact threshold positive low up

/-- All small lower factors have an exact square-multiple threshold. -/
theorem small_threshold (a : Nat) (ha : 1 ≤ a) (hu : a ≤ 31) :
    ∃ k : Nat, (∀ N : Nat, Forces a N ↔ a * a * k ≤ N) ∧ (3 ≤ a → k ≤ 2 * a) := by
  refine ⟨smallMultiplier a, small_exact a ha hu, ?_⟩
  let i : Fin 31 := ⟨a - 1, by omega⟩
  have hi : i.val + 1 = a := by dsimp [i]; omega
  simpa only [hi] using (tableBounds i).2

#print axioms allUpper
#print axioms allLower
#print axioms small_exact
#print axioms small_threshold

end FiniteCorrections
