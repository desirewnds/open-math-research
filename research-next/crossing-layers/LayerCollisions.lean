import Std

namespace LayerCollisions

/-- Multiplication by `p*q` clears the denominator of the slope sum
    `q/p + b*p/q` and of the signed difference `q/p - b*p/q`. -/
def slopeSum (b p q : Int) := q^2 + b*p^2
def slopeDiff (b p q : Int) := q^2 - b*p^2

/-- Half the linear coefficient of the cleared quadratic for the product
    `(a+r)*(b*a+k)` and the sum `(slopeSum b p q * a + C)/(p*q)`. -/
def middle (b p q r k C : Int) := slopeSum b p q * C - 2*(p*q)^2*(k+b*r)

def invariant (b p q r k C : Int) :=
  (middle b p q r k C)^2 - (slopeDiff b p q)^2 * (C^2-4*(p*q)^2*r*k)

def center (b p q r k C a : Int) := (slopeDiff b p q)^2*a + middle b p q r k C
def gap (b p q x y : Int) := slopeDiff b p q * ((p*q)*(x-y))

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem fourTimes (x : Int) : 4*x = x+x+x+x := by omega

-- Expand the small integer coefficients and distribute before sorting monomials.
local macro "expandPolynomial" : tactic => `(tactic|
  ((try simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, twice,
      fourTimes, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub])
   <;> (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])
   <;> omega))

private theorem square_mul (x y : Int) : (x*y)^2 = x^2*y^2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  ac_rfl

/-- Translate the first outer pair to `(a, b*a+d)`. A first inner factor of
    slope `q/p` and a difference `h` between the two sums determine the
    cleared intercept of the second sum. -/
theorem collision_intercept {a b d p q u v x y h : Int}
    (ha : a ≠ 0) (ratio : p*u = q*a) (product : u*v = a*(b*a+d))
    (shift : x+y = u+v+h) :
    (p*q)*(x+y) = slopeSum b p q * a + (d*p^2+h*(p*q)) := by
  have complement : q*v = p*(b*a+d) := by
    apply Int.eq_of_mul_eq_mul_left ha
    calc a*(q*v) = (q*a)*v := by ac_rfl
         _ = (p*u)*v := by rw [ratio]
         _ = a*(p*(b*a+d)) := by rw [Int.mul_assoc, product]; ac_rfl
  calc (p*q)*(x+y) = q*(p*u)+p*(q*v)+h*(p*q) := by rw [shift]; expandPolynomial
       _ = _ := by rw [ratio, complement]; unfold slopeSum; expandPolynomial

private theorem complete_square (a b T M D r k C : Int)
    (lead : M^2-D^2 = 4*T^2*b) :
    (D^2*a + (M*C-2*T^2*(k+b*r)))^2 -
        D^2*((M*a+C)^2-4*T^2*(a+r)*(b*a+k)) =
      (M*C-2*T^2*(k+b*r))^2 - D^2*(C^2-4*T^2*r*k) := by
  have leading := congrArg (fun h => D^2*a^2*h) lead
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, twice,
    fourTimes, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at leading ⊢
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at leading ⊢
  omega

/-- Every integral factor witness for this fixed slope, intercept and layer
    represents the same integer as a difference of squares. -/
theorem witness_norm {a b p q r k C x y : Int}
    (sum : (p*q)*(x+y) = slopeSum b p q * a + C)
    (product : x*y = (a+r)*(b*a+k)) :
    (center b p q r k C a)^2 - (gap b p q x y)^2 = invariant b p q r k C := by
  have discr : ((p*q)*(x-y))^2 =
      (slopeSum b p q*a+C)^2 - 4*(p*q)^2*(a+r)*(b*a+k) := by
    rw [← sum, Int.mul_assoc (4*(p*q)^2), ← product]
    expandPolynomial
  have lead : (slopeSum b p q)^2 - (slopeDiff b p q)^2 = 4*(p*q)^2*b := by
    unfold slopeSum slopeDiff
    expandPolynomial
  unfold center gap invariant middle
  rw [square_mul (slopeDiff b p q), discr]
  exact complete_square a b (p*q) (slopeSum b p q) (slopeDiff b p q) r k C lead

/-- The two factors give exactly the two possible constant terms when
    the discriminant of the squared-gap quadratic vanishes. -/
theorem invariant_factorization (b p q r k C : Int) :
    invariant b p q r k C =
      4*(p*q)^2*(C-(r*q^2+k*p^2))*(b*C-(k*q^2+b^2*r*p^2)) := by
  unfold invariant middle slopeSum slopeDiff
  expandPolynomial

theorem invariant_zero_iff {b p q r k C : Int} (hp : p ≠ 0) (hq : q ≠ 0) :
    invariant b p q r k C = 0 ↔ C = r*q^2+k*p^2 ∨ b*C = k*q^2+b^2*r*p^2 := by
  have hT := Int.mul_ne_zero hp hq
  have hT2 : (p*q)^2 ≠ 0 := by
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.mul_ne_zero hT hT
  simp only [invariant_factorization, Int.mul_eq_zero, Int.sub_eq_zero, hT2,
    show (4 : Int) ≠ 0 by decide, false_or]

-- Five values suffice since one of two quadratic polynomials vanishes at
-- three of them. At the five fixed integers these are linear equations
-- in the coefficients.
private theorem two_quadratics (u v w x y z : Int)
    (roots : ∀ t : Int, 0 < t → u*t^2+v*t+w = 0 ∨ x*t^2+y*t+z = 0) :
    (u=0 ∧ v=0 ∧ w=0) ∨ (x=0 ∧ y=0 ∧ z=0) := by
  have t1 := roots 1 (by decide)
  have t2 := roots 2 (by decide)
  have t3 := roots 3 (by decide)
  have t4 := roots 4 (by decide)
  have t5 := roots 5 (by decide)
  change u*1+v*1+w=0 ∨ x*1+y*1+z=0 at t1
  change u*4+v*2+w=0 ∨ x*4+y*2+z=0 at t2
  change u*9+v*3+w=0 ∨ x*9+y*3+z=0 at t3
  change u*16+v*4+w=0 ∨ x*16+y*4+z=0 at t4
  change u*25+v*5+w=0 ∨ x*25+y*5+z=0 at t5
  rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2 <;>
    rcases t3 with t3 | t3 <;> rcases t4 with t4 | t4 <;> rcases t5 with t5 | t5
  all_goals first | exact Or.inl ⟨by omega, by omega, by omega⟩
                  | exact Or.inr ⟨by omega, by omega, by omega⟩

/-- After translating the first outer pair to `(a,b*a+d)`, the collision
    invariant vanishes at every positive rational slope exactly for equal
    sums and identical or reflected outer offsets. -/
theorem persistent_zero_iff {b d h r k : Int} (hb : b ≠ 0) :
    (∀ p q : Int, 0 < p → 0 < q → invariant b p q r k (d*p^2+h*(p*q)) = 0) ↔
    h = 0 ∧ ((r = 0 ∧ k = d) ∨ (k = 0 ∧ b*r = d)) := by
  constructor
  · intro every
    have roots (q : Int) (pos : 0 < q) :
        (-r)*q^2+h*q+(d-k) = 0 ∨ (-k)*q^2+(b*h)*q+b*(d-b*r) = 0 := by
      have hq : q ≠ 0 := by omega
      have cases := (invariant_zero_iff (by decide : (1:Int) ≠ 0) hq).mp
        (every 1 q (by decide) pos)
      rcases cases with direct | switched
      · left
        calc (-r)*q^2+h*q+(d-k) = (d*(1:Int)^2+h*(1*q)) - (r*q^2+k*1^2) := by
               simp only [Int.neg_mul]; expandPolynomial
             _ = 0 := Int.sub_eq_zero.mpr direct
      · right
        calc (-k)*q^2+(b*h)*q+b*(d-b*r) =
               b*(d*(1:Int)^2+h*(1*q)) - (k*q^2+b^2*r*1^2) := by
               simp only [Int.neg_mul]; expandPolynomial
             _ = 0 := Int.sub_eq_zero.mpr switched
    rcases two_quadratics (-r) h (d-k) (-k) (b*h) (b*(d-b*r)) roots with
      ⟨hr, hh, hkd⟩ | ⟨hk, hbh, hdb⟩
    · exact ⟨hh, Or.inl ⟨by omega, by omega⟩⟩
    · have hh := (Int.mul_eq_zero.mp hbh).resolve_left hb
      have hdr := (Int.mul_eq_zero.mp hdb).resolve_left hb
      exact ⟨hh, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨rfl, layers⟩ p q hp hq
    apply (invariant_zero_iff (by omega : p ≠ 0) (by omega : q ≠ 0)).mpr
    rcases layers with ⟨rfl, rfl⟩ | ⟨rfl, hd⟩
    · left; simp
    · right; rw [← hd]; simp only [Int.zero_mul, Int.add_zero, Int.zero_add]; expandPolynomial

private theorem factor_difference (u v : Int) : (u-v)*(u+v) = u^2-v^2 := by
  expandPolynomial

/-- Two witnesses have the same product of the two integral norm factors,
    even when their parameters and their factor differences are different. -/
theorem shared_divisor_product {a₁ a₂ b p q r k C x₁ y₁ x₂ y₂ : Int}
    (s₁ : (p*q)*(x₁+y₁) = slopeSum b p q * a₁ + C)
    (s₂ : (p*q)*(x₂+y₂) = slopeSum b p q * a₂ + C)
    (w₁ : x₁*y₁ = (a₁+r)*(b*a₁+k)) (w₂ : x₂*y₂ = (a₂+r)*(b*a₂+k)) :
    (center b p q r k C a₁ - gap b p q x₁ y₁)*(center b p q r k C a₁ + gap b p q x₁ y₁) =
    (center b p q r k C a₂ - gap b p q x₂ y₂)*(center b p q r k C a₂ + gap b p q x₂ y₂) := by
  rw [factor_difference, factor_difference, witness_norm s₁ w₁, witness_norm s₂ w₂]

/-- At nonzero invariant and nonzero slope difference, prescribing one
    signed divisor already determines the parameter `a`. -/
theorem divisor_determines_parameter {a₁ a₂ b p q r k C x₁ y₁ x₂ y₂ : Int}
    (hD : slopeDiff b p q ≠ 0) (hN : invariant b p q r k C ≠ 0)
    (s₁ : (p*q)*(x₁+y₁) = slopeSum b p q * a₁ + C)
    (s₂ : (p*q)*(x₂+y₂) = slopeSum b p q * a₂ + C)
    (w₁ : x₁*y₁ = (a₁+r)*(b*a₁+k)) (w₂ : x₂*y₂ = (a₂+r)*(b*a₂+k))
    (same : center b p q r k C a₁ - gap b p q x₁ y₁ =
            center b p q r k C a₂ - gap b p q x₂ y₂) : a₁ = a₂ := by
  have nonzero : center b p q r k C a₁ - gap b p q x₁ y₁ ≠ 0 := by
    intro h
    apply hN
    rw [← witness_norm s₁ w₁, ← factor_difference, h, Int.zero_mul]
  have prod := shared_divisor_product s₁ s₂ w₁ w₂
  rw [← same] at prod
  have other := Int.eq_of_mul_eq_mul_left nonzero prod
  have equalCenters : center b p q r k C a₁ = center b p q r k C a₂ := by omega
  have hD2 : (slopeDiff b p q)^2 ≠ 0 := by
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.mul_ne_zero hD hD
  unfold center at equalCenters
  exact Int.eq_of_mul_eq_mul_left hD2 (by omega)

private theorem unordered_factors {x y u v : Int} (s : x+y = u+v) (h : x*y = u*v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have ident : (x-u)*(x-v) = x*(x+y-(u+v))+(u*v-x*y) := by expandPolynomial
  rw [s, h, Int.sub_self, Int.mul_zero, Int.sub_self, Int.add_zero] at ident
  rcases Int.mul_eq_zero.mp ident with h' | h'
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- In the ordinary type the scaled factors are `q²(a+r), p²(ba+k)`,
    and in the switched type they are `q²(ba+k), b²p²(a+r)`. The input
    factors may be given in either order. Each pair uses its indicated scale. -/
theorem zero_invariant_affine_factors {a b p q r k C x y : Int}
    (hp : p ≠ 0) (hq : q ≠ 0) (zero : invariant b p q r k C = 0)
    (sum : (p*q)*(x+y) = slopeSum b p q * a + C)
    (product : x*y = (a+r)*(b*a+k)) :
    ((p*q)*x = q^2*(a+r) ∧ (p*q)*y = p^2*(b*a+k)) ∨
    ((p*q)*x = p^2*(b*a+k) ∧ (p*q)*y = q^2*(a+r)) ∨
    ((b*p*q)*x = q^2*(b*a+k) ∧ (b*p*q)*y = b^2*p^2*(a+r)) ∨
    ((b*p*q)*x = b^2*p^2*(a+r) ∧ (b*p*q)*y = q^2*(b*a+k)) := by
  rcases (invariant_zero_iff hp hq).mp zero with direct | switched
  · have s : (p*q)*x+(p*q)*y = q^2*(a+r)+p^2*(b*a+k) := by
      rw [← Int.mul_add, sum, direct]
      unfold slopeSum
      expandPolynomial
    have h : ((p*q)*x)*((p*q)*y) = (q^2*(a+r))*(p^2*(b*a+k)) := by
      calc ((p*q)*x)*((p*q)*y) = ((p*q)*(p*q))*(x*y) := by ac_rfl
           _ = _ := by rw [product]; expandPolynomial
    rcases unordered_factors s h with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  · right; right
    have s : (b*p*q)*x+(b*p*q)*y = q^2*(b*a+k)+b^2*p^2*(a+r) := by
      calc (b*p*q)*x+(b*p*q)*y = b*((p*q)*(x+y)) := by expandPolynomial
           _ = _ := by rw [sum, Int.mul_add, switched]; unfold slopeSum; expandPolynomial
    have h : ((b*p*q)*x)*((b*p*q)*y) = (q^2*(b*a+k))*(b^2*p^2*(a+r)) := by
      calc ((b*p*q)*x)*((b*p*q)*y) = ((b*p*q)*(b*p*q))*(x*y) := by ac_rfl
           _ = _ := by rw [product]; expandPolynomial
    exact unordered_factors s h

#print axioms collision_intercept
#print axioms witness_norm
#print axioms invariant_factorization
#print axioms invariant_zero_iff
#print axioms persistent_zero_iff
#print axioms shared_divisor_product
#print axioms divisor_determines_parameter
#print axioms zero_invariant_affine_factors

end LayerCollisions
