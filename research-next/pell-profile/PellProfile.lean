import Std

namespace PellProfile

/-- The half-index cutoff for an ordered integer lattice, in arbitrary integer units.
A point strictly within half a spacing of the centre at a is counted exactly at a. -/
theorem midpoint_cutoff {a N k p : Int} (hk : 0 < k)
    (lower : k*(2*a-1) < p) (upper : p < k*(2*a+1)) :
    p ≤ k*(2*N+1) ↔ a ≤ N := by
  constructor
  · intro hp
    by_cases h : a ≤ N
    · exact h
    have hpos : 2*N+1 ≤ 2*a-1 := by omega
    have := Int.mul_le_mul_of_nonneg_left hpos (Int.le_of_lt hk)
    omega
  · intro ha
    have hpos : 2*a+1 ≤ 2*N+1 := by omega
    have := Int.mul_le_mul_of_nonneg_left hpos (Int.le_of_lt hk)
    omega

/-- The forward Pell transformation is invertible on the full integer lattice. -/
theorem orbit_inverse (s t : Int) :
    9*(9*s+40*t)-40*(2*s+9*t) = s ∧
    9*(2*s+9*t)-2*(9*s+40*t) = t ∧
    9*(9*s-40*t)+40*(9*t-2*s) = s ∧
    2*(9*s-40*t)+9*(9*t-2*s) = t := by
  constructor <;> omega

/-- Multiplication by 9+2√20 preserves the signed norm for every integral pair. -/
theorem orbit_norm (s t : Int) :
    (9*s+40*t)*(9*s+40*t)-20*((2*s+9*t)*(2*s+9*t)) =
    s*s-20*(t*t) := by
  have square (u v : Int) : (u+v)*(u+v) = u*u+2*(u*v)+v*v := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm v u]
    omega
  rw [square, square]
  have group (i x j y : Int) : (i*x)*(j*y) = (i*j)*(x*y) := by ac_rfl
  simp only [group 9 s 9 s, group 9 s 40 t, group 40 t 40 t,
    group 2 s 2 s, group 2 s 9 t, group 9 t 9 t]
  omega

/-- The specialized discriminant criterion includes its original shift by three. -/
theorem endpoint_norm (s a d : Int) :
    s*s-20*((a+3)*(a+3)) = d*d-180 ↔ s*s = 4*(a*(5*a+30))+d*d := by
  have h : a*(5*a) = 5*(a*a) := by ac_rfl
  simp only [Int.add_mul, Int.mul_add, h, Int.mul_comm a 3, Int.mul_comm a 30]
  omega

#print axioms midpoint_cutoff
#print axioms orbit_inverse
#print axioms orbit_norm
#print axioms endpoint_norm
end PellProfile
