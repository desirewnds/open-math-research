import Std

/-!
The hypotheses below describe a pair of strict factorizations with the same
product. All subtraction is on naturals. The ordering hypotheses justify
the differences used in the conclusion.
-/
namespace SharpTailDistance

/-- The difference between the squared offset and four times the scaled
jump is exactly the sum of the two nonnegative factor defects. -/
theorem edge_defect {a D j x y r b : Nat}
    (hx : a ≤ x) (hxy : x < y)
    (hs : x + y = 2 * a + D) (ht : r + b = D + j)
    (hp : x * y = (a + r) * (a + b)) :
    D * D = 4 * (a * j) + (y - x) * (y - x) + 4 * (r * b) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hxy)
  have hD : D = u + u + w := by omega
  have hrb : r + b = (u + u + w) + j := by omega
  have hleft : (a + u) * (a + u + w) =
      a * a + a * (u + u + w) + u * (u + w) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have hright : (a + r) * (a + b) = a * a + a * (r + b) + r * b := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  rw [hleft, hright, hrb, Nat.mul_add a (u + u + w) j] at hp
  have hprod : u * (u + w) = a * j + r * b := by omega
  have hsq : (u + u + w) * (u + u + w) = w * w + 4 * (u * (u + w)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm w u]
    omega
  have hw : a + u + w - (a + u) = w := by omega
  rw [hD, hsq, hprod, hw, Nat.mul_add]
  omega

/-- Strict inner factors leave at least one square unit of loss. -/
theorem strict_jump_bound {a D j x y r b : Nat}
    (hx : a ≤ x) (hxy : x < y)
    (hs : x + y = 2 * a + D) (ht : r + b = D + j)
    (hp : x * y = (a + r) * (a + b)) :
    4 * (a * j) < D * D := by
  have h := edge_defect hx hxy hs ht hp
  have hw : 0 < y - x := by omega
  have hw2 := Nat.mul_pos hw hw
  omega

/-- With p*j < t the inner factors are in the order required here.
The tuple uses the same factor inequalities, sum, and product as the
published Represents definition. -/
theorem rectangle_reverse {a p t j : Nat}
    (hj : 0 < j) (hcut : a ≤ p * t) (horder : p * j < t) :
    let s := (2 * p + 1) * t + p * j
    let z := (p * t) * ((p + 1) * (t + j))
    (∃ x y, a ≤ x ∧ x < y ∧ x + y = s ∧ x * y = z) ∧
    (∃ x y, a ≤ x ∧ x < y ∧ x + y = s + j ∧ x * y = z) := by
  dsimp only
  have hdouble : 2 * p = p + p := by omega
  constructor
  · refine ⟨p * (t + j), (p + 1) * t, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_add]
      omega
    · simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [hdouble, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    · ac_rfl
  · refine ⟨p * t, (p + 1) * (t + j), hcut, ?_, ?_, rfl⟩
    · simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [hdouble, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

#print axioms edge_defect
#print axioms strict_jump_bound
#print axioms rectangle_reverse
end SharpTailDistance
