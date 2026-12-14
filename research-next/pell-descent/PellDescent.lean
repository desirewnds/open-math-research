import Std

namespace PellDescent

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem fourTimes (x : Int) : 4*x = x+x+x+x := by omega

local macro "polynomial" : tactic => `(tactic|
  ((try simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
      twice, fourTimes, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.zero_mul, Int.mul_zero])
    <;> (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])
    <;> omega))

/-- The factor responsible for the second repeated root of the companion
    cubic, specialized to a central norm `r²`. -/
theorem square_norm_singular_factors (e r T : Int) :
    (e^2-r^2-T)^2-4*(r^2*T) = (T-(e-r)^2)*(T-(e+r)^2) := by
  polynomial

theorem square_norm_singular_iff (e r T : Int) :
    (e^2-r^2-T)^2 = 4*(r^2*T) ↔ T = (e-r)^2 ∨ T = (e+r)^2 := by
  rw [← Int.sub_eq_zero, square_norm_singular_factors, Int.mul_eq_zero,
    Int.sub_eq_zero, Int.sub_eq_zero]

/-- The signed root also determines the constant term of the linear
    discriminant identity. No division by `r` or sign choice is required. -/
theorem signed_singular_branches (e r T : Int) :
    (e^2-r^2-T)^2 = 4*(r^2*T) ↔
    ∃ t : Int, T = t^2 ∧ (e = r-t ∨ e = t-r) ∧ e^2-r^2-T = -2*r*t := by
  constructor
  · intro singular
    rcases (square_norm_singular_iff e r T).mp singular with h | h
    · exact ⟨r-e, h.trans (by polynomial), Or.inl (by omega), by rw [h]; polynomial⟩
    · exact ⟨e+r, h, Or.inr (by omega), by rw [h]; polynomial⟩
  · rintro ⟨t, ht, _, hk⟩
    rw [hk, ht]
    polynomial

/-- The outer product is a product of two differences of squares. Its two
    inner sums and differences come from the four signed linear factors. -/
theorem double_difference_of_squares (P Q v w : Int) :
    (P*Q-v*w)^2-(P*w-Q*v)^2 = (P^2-v^2)*(Q^2-w^2) := by
  polynomial

/-- The two allowed signed branches exchange the scaled outer coordinates.
    Here `p,q` denote the downward offsets from `a,ba+c`. -/
theorem split_outer_coordinates {a b c r g gp P Q v w p q : Int}
    (plus : 2*b*a+c+r = g*P^2) (minus : 2*b*a+c-r = gp*Q^2)
    (branches : (2*b*p = g*v^2-r-c ∧ 2*q = gp*w^2+r+c) ∨
                (2*b*p = gp*w^2+r-c ∧ 2*q = g*v^2+c-r)) :
    (2*b*(a-p) = g*(P^2-v^2) ∧ 2*(b*a+c-q) = gp*(Q^2-w^2)) ∨
    (2*b*(a-p) = gp*(Q^2-w^2) ∧ 2*(b*a+c-q) = g*(P^2-v^2)) := by
  rcases branches with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · left
    simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc] at *
    constructor <;> omega
  · right
    simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc] at *
    constructor <;> omega

/-- Multiplying either orientation gives the same scaled outer product. -/
theorem split_outer_product {b A B F G : Int}
    (branches : (2*b*A = F ∧ 2*B = G) ∨ (2*b*A = G ∧ 2*B = F)) :
    4*b*(A*B) = F*G := by
  have split : 4*b*(A*B) = (2*b*A)*(2*B) := by polynomial
  rw [split]
  rcases branches with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, Int.mul_comm]

/-- The squared difference of the two proposed inner factors, with the
    rational coefficient `num/den = sqrt(g*gp/b)` cleared. The outer
    product and inner sum are the original integer quantities. -/
theorem split_inner_discriminant {b g gp num den A B s h P Q v w : Int}
    (hb : b ≠ 0) (scale : b*num^2 = (g*gp)*den^2)
    (center : den*s = num*(P*Q)) (drop : den*h = num*(v*w))
    (outer : 4*b*(A*B) = (g*gp)*((P^2-v^2)*(Q^2-w^2))) :
    den^2*((s-h)^2-4*(A*B)) = num^2*(P*w-Q*v)^2 := by
  have product : den^2*(4*(A*B)) = num^2*((P^2-v^2)*(Q^2-w^2)) := by
    apply Int.eq_of_mul_eq_mul_left hb
    calc b*(den^2*(4*(A*B))) = den^2*(4*b*(A*B)) := by polynomial
         _ = den^2*((g*gp)*((P^2-v^2)*(Q^2-w^2))) := by rw [outer]
         _ = ((g*gp)*den^2)*((P^2-v^2)*(Q^2-w^2)) := by ac_rfl
         _ = b*(num^2*((P^2-v^2)*(Q^2-w^2))) := by rw [← scale, Int.mul_assoc]
  have innerSum : den*(s-h) = num*(P*Q-v*w) := by
    simp only [Int.mul_sub, center, drop]
  have difference := double_difference_of_squares P Q v w
  have residual : (P*Q-v*w)^2-(P^2-v^2)*(Q^2-w^2) = (P*w-Q*v)^2 := by omega
  calc den^2*((s-h)^2-4*(A*B)) = (den*(s-h))^2-den^2*(4*(A*B)) := by polynomial
       _ = (num*(P*Q-v*w))^2-num^2*((P^2-v^2)*(Q^2-w^2)) := by rw [innerSum, product]
       _ = num^2*((P*Q-v*w)^2-(P^2-v^2)*(Q^2-w^2)) := by polynomial
       _ = num^2*(P*w-Q*v)^2 := by rw [residual]

/-- The lower outer factor and the lower bound on the outer sum at `a-k`. -/
theorem backward_outer_eligibility (a b c k p q : Int) :
    (a-k ≤ a-p ∧ (b+1)*(a-k)+c ≤ (a-p)+(b*a+c-q)) ↔
    (p ≤ k ∧ p+q ≤ (b+1)*k) := by
  simp only [Int.mul_sub, Int.add_mul, Int.one_mul]
  omega

/-- For the first branch take `X=g*v²`, `Y=gp*w²`, `C=c+r`.
    The second branch exchanges the square coordinates and takes `C=c-r`. -/
theorem split_branch_eligibility {b C X Y p q k : Int} (hb : 0 < b)
    (first : 2*b*p = X-C) (second : 2*q = Y+C) :
    (p ≤ k ∧ p+q ≤ (b+1)*k) ↔
    (X ≤ 2*b*k+C ∧ X+b*Y+(b-1)*C ≤ 2*b*((b+1)*k)) := by
  have scaled (u v : Int) : u ≤ v ↔ 2*b*u ≤ 2*b*v :=
    ⟨fun h => Int.mul_le_mul_of_nonneg_left h (by omega),
     fun h => Int.le_of_mul_le_mul_left h (by omega)⟩
  have total : 2*b*(p+q) = X+b*Y+(b-1)*C := by
    calc 2*b*(p+q) = 2*b*p+b*(2*q) := by polynomial
         _ = X+b*Y+(b-1)*C := by rw [first, second]; polynomial
  rw [scaled p k, scaled (p+q) ((b+1)*k), total, first]
  omega

/-- The exact error terms before taking either of the two limiting cones.
    The companion branch uses the same statement with `E` and `F` exchanged. -/
theorem cone_residuals (b C z E F : Int) :
    ((z-E)^2 ≤ z^2+C ∧ (z-E)^2+b*(z-F)^2+(b-1)*C ≤ (b+1)*z^2) ↔
    (E^2 ≤ 2*z*E+C ∧ E^2+b*F^2+(b-1)*C ≤ 2*z*(E+b*F)) := by
  have first : (z-E)^2-(z^2+C) = E^2-(2*z*E+C) := by polynomial
  have second : (z-E)^2+b*(z-F)^2+(b-1)*C-(b+1)*z^2 =
      E^2+b*F^2+(b-1)*C-2*z*(E+b*F) := by polynomial
  omega

theorem gap_residual (z E F : Int) :
    z^2-(z-E)*(z-F) = z*(E+F)-E*F := by polynomial

#print axioms square_norm_singular_factors
#print axioms square_norm_singular_iff
#print axioms signed_singular_branches
#print axioms double_difference_of_squares
#print axioms split_outer_coordinates
#print axioms split_outer_product
#print axioms split_inner_discriminant
#print axioms backward_outer_eligibility
#print axioms split_branch_eligibility
#print axioms cone_residuals
#print axioms gap_residual

end PellDescent
