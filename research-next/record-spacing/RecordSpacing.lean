import Std

namespace RecordSpacing

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem fourTimes (x : Int) : 4*x = x+x+x+x := by omega

local macro "polynomial" : tactic => `(tactic|
  ((try simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, twice,
      fourTimes, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.zero_mul, Int.mul_zero,
      Int.zero_add, Int.add_zero, Int.sub_zero])
    <;> (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])
    <;> omega))

/-- (u,v) represents u + v √b. All arithmetic below is on signed integers. -/
def qmul (b : Int) (x y : Int × Int) : Int × Int :=
  (x.1*y.1+b*x.2*y.2, x.1*y.2+x.2*y.1)

def qnorm (b : Int) (x : Int × Int) : Int := x.1^2-b*x.2^2

/-- The phase identity before division by 4a. The second coordinate cancels
exactly. Requiring the graph product ties the result to an actual factor pair. -/
theorem phase_identity {a b r k x y : Int}
    (h : x*y=(a+r)*(b*a+k)) :
    let s := x+y
    let error := qmul b (s,-2*a) (s,-2*a)
    let phase : Int × Int := (-(2*b*a+b*r+k),s)
    (4*a*phase.1 + error.1 - 4*r*k, 4*a*phase.2 + error.2) =
      ((y-x)^2,0) := by
  dsimp [qmul]
  have equal := h
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at equal
  apply Prod.ext <;> dsimp <;> polynomial

/-- A sufficiently large change of the inner imbalance forces strict nesting
of the two ordered intervals, with the specified open margin on both ends. -/
theorem nesting_iff {x y u v H : Int} (sumOrder : x+y ≤ u+v) :
    (u+v-(x+y)+2*H < (v-u)-(y-x) ∨
     u+v-(x+y)+2*H < (y-x)-(v-u)) ↔
    (H < x-u ∧ H < v-y) ∨ (H < u-x ∧ H < y-v) := by omega

private theorem cancel_coprime_multiple {p q u v x : Int}
    (bezout : u*p+v*q=1) (h : p ∣ q*x) : p ∣ x := by
  obtain ⟨j,hj⟩ := h
  refine ⟨u*x+v*j, ?_⟩
  calc x = (u*p+v*q)*x := by rw [bezout, Int.one_mul]
       _ = p*(u*x)+v*(q*x) := by polynomial
       _ = p*(u*x+v*j) := by rw [hj]; polynomial

/-- At a zero of a collision quadratic, the two signed shifts are
multiples of the coprime slope coordinates. A Bezout witness is explicit. -/
theorem singular_shifts {p q u v A B C : Int}
    (bezout : u*p+v*q=1) (root : A*q^2+B*p^2=C*p*q) :
    p ∣ A ∧ q ∣ B := by
  have swapped : v*q+u*p=1 := by omega
  have first : p ∣ q*(q*A) := by
    refine ⟨C*q-B*p, ?_⟩
    calc q*(q*A) = A*q^2 := by polynomial
         _ = C*p*q-B*p^2 := by omega
         _ = p*(C*q-B*p) := by polynomial
  have second : q ∣ p*(p*B) := by
    refine ⟨C*p-A*q, ?_⟩
    calc p*(p*B) = B*p^2 := by polynomial
         _ = C*p*q-A*q^2 := by omega
         _ = q*(C*p-A*q) := by polynomial
  exact ⟨cancel_coprime_multiple bezout (cancel_coprime_multiple bezout first),
    cancel_coprime_multiple swapped (cancel_coprime_multiple swapped second)⟩

/-- A reflected outside pair at the same reference parameter represents
the identical numerical product. -/
theorem reflected_product (a b r t : Int) :
    (a+r)*(b*a+b*t) = (a+t)*(b*a+b*r) := by polynomial

/-- On a line over the quadratic field, the difference of norms scales
by the norm of the common multiplier. -/
theorem norm_difference_scale (b : Int) (g h w : Int × Int) :
    qnorm b (qmul b w g)-qnorm b (qmul b w h) =
      qnorm b w*(qnorm b g-qnorm b h) := by
  dsimp [qnorm, qmul]
  polynomial

/-- The two coordinate congruences and the involution B² = 1 modulo Q
force the norm difference to be a multiple of the same modulus. -/
theorem norm_difference_divisible {b Q B u v w z : Int}
    (square : Q ∣ B^2-1) (first : Q ∣ w-B*u) (second : Q ∣ z-B*v) :
    Q ∣ (z^2-b*w^2)-(v^2-b*u^2) := by
  obtain ⟨s,hs⟩ := square
  obtain ⟨i,hi⟩ := first
  obtain ⟨j,hj⟩ := second
  refine ⟨j*(z+B*v)-b*i*(w+B*u)+s*(v^2-b*u^2), ?_⟩
  calc (z^2-b*w^2)-(v^2-b*u^2) =
       (z-B*v)*(z+B*v)-b*(w-B*u)*(w+B*u)+(B^2-1)*(v^2-b*u^2) := by polynomial
       _ = _ := by rw [hs, hi, hj]; polynomial

#print axioms phase_identity
#print axioms nesting_iff
#print axioms singular_shifts
#print axioms reflected_product
#print axioms norm_difference_scale
#print axioms norm_difference_divisible

end RecordSpacing
