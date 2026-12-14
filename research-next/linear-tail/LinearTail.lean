import Std

namespace LinearTail

private theorem sq_factors (x y : Int) :
    (x+y)*(x+y) = (y-x)*(y-x) + 4*(x*y) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm y x]
  omega

/-- The signed norm equation used for counting. No positivity or squarefree
hypothesis is needed for this polynomial identity. -/
theorem factor_norm (b x y u v : Int) (product : x*y = u*v) :
    (b*u+v)*(b*u+v) - b*((x+y)*(x+y)) =
      (v-b*u)*(v-b*u) - b*((y-x)*(y-x)) := by
  rw [sq_factors (b*u) v, sq_factors x y, Int.mul_add]
  have terms : 4*((b*u)*v) = b*(4*(x*y)) := by
    rw [product]
    ac_rfl
  omega

/-- Strict inner factors and an outer sum H+t. The naturals r and l are
the excesses of the two outer factors above the minimum a. -/
theorem crossing_identity {a H t x y r l : Nat}
    (hH : a ≤ H) (hxy : x < y)
    (product : x*y = (a+r)*(a+l)) (outer : (a+r)+(a+l) = H+t) :
    (x+y)*(x+y) = (y-x)*(y-x) + 4*(a*(H-a) + a*t + r*l) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hxy)
  have hw : x+w-x = w := by omega
  have hs : (x+(x+w))*(x+(x+w)) = w*w+4*(x*(x+w)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm w x]
    omega
  have hout : (a+r)*(a+l) = a*(a+r+l)+r*l := by
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  have he : a+r+l = (H-a)+t := by omega
  rw [hw, hs, product, hout, he, Nat.mul_add a (H-a) t]

theorem strict_real_boundary {a H t x y r l : Nat}
    (hH : a ≤ H) (hxy : x < y)
    (product : x*y = (a+r)*(a+l)) (outer : (a+r)+(a+l) = H+t) :
    4*(a*(H-a)) < (x+y)*(x+y) := by
  have hd := crossing_identity hH hxy product outer
  have hw : 0 < y-x := by omega
  have hsq := Nat.mul_pos hw hw
  omega

#print axioms factor_norm
#print axioms crossing_identity
#print axioms strict_real_boundary
end LinearTail
