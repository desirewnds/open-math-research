import Std

namespace SquareClusters

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem fourTimes (x : Int) : 4*x = x+x+x+x := by omega

local macro "polynomial" : tactic => `(tactic|
  ((try simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
      twice, fourTimes, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.zero_mul, Int.mul_zero])
    <;> (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])
    <;> omega))

/-- A numerical product and inner sum satisfying every strict crossing inequality. -/
def Witness (a b c P s : Int) : Prop :=
  ∃ x y U V : Int, a ≤ x ∧ x < y ∧ a ≤ U ∧ U < V ∧
    x*y = P ∧ U*V = P ∧ x+y = s ∧ s < (b+1)*a+c ∧ (b+1)*a+c ≤ U+V

/-- The three nonnegative error terms used for the rounded grid pair. -/
theorem square_excess (T S u v i j : Int) :
    (T*S-i*j)^2-(T^2-u)*(S^2-v) =
    (S*i-T*j)^2+(T^2-i^2)*(v-j^2)+(u-i^2)*(S^2-v) := by
  polynomial

/-- No order between the proposed inner factors is assumed. The square
bounds give the outer floor and target, while the integral upper
ceiling lets the same statement cover all parameters of an interval. -/
theorem grid_witness {a b c T S u v i j cap : Int}
    (_ha : 0 < a) (hi : 0 ≤ i) (hTi : i < T)
    (rightSide : T+i ≤ S+j) (leftSide : T-i < S-j)
    (firstFloor : a = T^2-u) (secondFloor : b*a+c = S^2-v)
    (squareI : i^2 ≤ u) (squareJ : j^2 ≤ v)
    (distinct : S*i ≠ T*j) (fits : 2*(T*S-i*j) ≤ cap)
    (below : cap < (b+1)*a+c) :
    Witness a b c ((T^2-i^2)*(S^2-j^2)) (2*(T*S-i*j)) ∧
      2*(T*S-i*j) ≤ cap := by
  let U := (T-i)*(T+i)
  let V := (S-j)*(S+j)
  let x := (T-i)*(S+j)
  let y := (T+i)*(S-j)
  have uForm : U = T^2-i^2 := by dsimp [U]; polynomial
  have vForm : V = S^2-j^2 := by dsimp [V]; polynomial
  have outprod : U*V = (T^2-i^2)*(S^2-j^2) := by rw [uForm, vForm]
  have inprod : x*y = (T^2-i^2)*(S^2-j^2) := by
    rw [← outprod]; dsimp [U,V,x,y]; ac_rfl
  have sum : x+y = 2*(T*S-i*j) := by dsimp [x,y]; polynomial
  have diff : y-x = 2*(S*i-T*j) := by dsimp [x,y]; polynomial
  have ux : U ≤ x := Int.mul_le_mul_of_nonneg_left rightSide (by omega)
  have uy : U ≤ y := by
    dsimp [U,y]; rw [Int.mul_comm (T-i) (T+i)]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have xv : x < V := Int.mul_lt_mul_of_pos_right leftSide (by omega)
  have hU : a ≤ U := by omega
  have capOuter : (b+1)*a+c ≤ U+V := by rw [Int.add_mul, Int.one_mul]; omega
  refine ⟨?_, fits⟩
  by_cases lt : x < y
  · exact ⟨x,y,U,V,by omega,lt,hU,by omega,inprod,outprod,sum,by omega,capOuter⟩
  · exact ⟨y,x,U,V,by omega,by omega,hU,by omega,
      (Int.mul_comm y x).trans inprod,outprod,(Int.add_comm y x).trans sum,by omega,capOuter⟩

/-- A chord of primitive direction (m,-n), with either sign of its
integer multiplier t. -/
theorem chord_product (p M m n t : Int) :
    (p+t*m)*(M-t*n)-p*M = -t*(n*p-m*M)-t^2*(m*n) := by
  polynomial

/-- The coupled differences of squares for the two outer coordinates. -/
theorem direction_norm (p M q N m n b : Int) :
    (n*q+m*N)^2-b*(n*p+m*M)^2 =
    (n*q-m*N)^2-b*(n*p-m*M)^2+4*(m*n)*(q*N-b*(p*M)) := by
  polynomial

/-- The determinant of two signed divisor chords is controlled by
their two product errors and the difference of the initial slopes. -/
theorem chord_determinant {p M q N d₁ d₂ e₁ e₂ A B : Int}
    (first : A = (p+d₁)*(M-e₁)-p*M)
    (second : B = (q+d₂)*(N-e₂)-q*N) :
    p*q*(d₁*e₂-d₂*e₁) =
      d₁*d₂*(p*N-q*M) - p*d₁*(B+d₂*e₂) + q*d₂*(A+d₁*e₁) := by
  rw [first, second]
  polynomial

#print axioms square_excess
#print axioms grid_witness
#print axioms chord_product
#print axioms direction_norm
#print axioms chord_determinant

end SquareClusters
