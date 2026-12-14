import Std

namespace PellNeighbours

/-- The signed norm of `x + s√b`. All coordinates in this file are integers. -/
def norm (b x s : Int) : Int := x^2 - b*s^2

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem fourTimes (x : Int) : 4*x = x+x+x+x := by omega

-- Expand the small coefficients and then put each monomial in a fixed order.
local macro "polynomial" : tactic => `(tactic|
  ((try simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
      twice, fourTimes, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.zero_mul, Int.mul_zero])
   <;> (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])
   <;> omega))

/-- Recover the square discriminant from an actual signed factor pair. -/
theorem factor_discriminant {y w P s d : Int} (product : y*w = P)
    (sum : y+w = s) (difference : w-y = d) : s^2 = 4*P+d^2 := by
  rw [← product, ← sum, ← difference]
  polynomial

private theorem central_residual (a b c s d : Int) :
    norm b (2*b*a+c) s - norm b c d = b*(4*(a*(b*a+c))+d^2-s^2) := by
  unfold norm
  polynomial

/-- The discriminant of the central product gives the central Pell norm. -/
theorem central_norm {a b c s d : Int} (central : s^2 = 4*(a*(b*a+c))+d^2) :
    norm b (2*b*a+c) s = norm b c d := by
  have h := central_residual a b c s d
  rw [central, Int.sub_self, Int.mul_zero] at h
  omega

/-- When the radicand is nonzero, the central Pell norm also gives the
    original discriminant with its shift `c`. -/
theorem central_norm_iff {a b c s d : Int} (hb : b ≠ 0) :
    norm b (2*b*a+c) s = norm b c d ↔ s^2 = 4*(a*(b*a+c))+d^2 := by
  refine ⟨?_, central_norm⟩
  intro equality
  have h := central_residual a b c s d
  rw [equality, Int.sub_self] at h
  have remainder := (Int.mul_eq_zero.mp h.symm).resolve_left hb
  omega

/-- For the companion product, the coordinates are translated by
    `m = b*i+j` and `l`; its outer-factor imbalance is `e = c+j-b*i`. -/
theorem translated_norm {a b c i j s l q : Int}
    (companion : (s+l)^2 = 4*((a+i)*(b*a+c+j))+q^2) :
    norm b ((2*b*a+c)+(b*i+j)) (s+l) = (c+j-b*i)^2-b*q^2 := by
  unfold norm
  rw [companion]
  polynomial

theorem norm_add (b x s m l : Int) :
    norm b (x+m) (s+l) = norm b x s + norm b m l + 2*(m*x-b*l*s) := by
  unfold norm
  polynomial

/-- Multiplicativity for the product of `x+s√b` and the conjugate
    `m-l√b`, with the signed coefficient of √b retained. -/
theorem norm_product (b x s m l : Int) :
    norm b (m*x-b*l*s) (m*s-l*x) = norm b x s * norm b m l := by
  unfold norm
  polynomial

/-- The linear relation from the two norms. The constant on the right is
    `K = e²-N-T` for `N = norm b x s` and `T = norm b m l`. -/
theorem companion_linear {b x s m l e N T q : Int} (central : norm b x s = N)
    (layer : norm b m l = T) (companion : norm b (x+m) (s+l) = e^2-b*q^2) :
    b*q^2 = (e^2-N-T)-2*(m*x-b*l*s) := by
  rw [norm_add, central, layer] at companion
  omega

private theorem eliminate_linear {b q A B K R : Int}
    (conic : A^2-b*B^2 = R) (line : b*q^2 = K-2*A) :
    (2*b*q*B)^2 = (b*q^2)*((b*q^2-K)^2-4*R) := by
  have difference : b*q^2-K = 0-2*A := by omega
  have square : (b*q^2-K)^2-4*R = 4*b*B^2 := by
    rw [difference, ← conic]
    polynomial
  rw [square]
  polynomial

/-- Every signed solution of the two norm equations and the companion line
    maps to an integral point on the cubic, including a solution with `q=0`. -/
theorem companion_cubic {b x s m l N T K q : Int} (central : norm b x s = N)
    (layer : norm b m l = T) (line : b*q^2 = K-2*(m*x-b*l*s)) :
    (2*b*q*(m*s-l*x))^2 = (b*q^2)*((b*q^2-K)^2-4*(N*T)) := by
  have h := norm_product b x s m l
  rw [central, layer] at h
  exact eliminate_linear h line

/-- Direct specialization to the two crossing discriminants. -/
theorem crossing_cubic {a b c d i j s l q : Int}
    (central : s^2 = 4*(a*(b*a+c))+d^2)
    (companion : (s+l)^2 = 4*((a+i)*(b*a+c+j))+q^2) :
    let x := 2*b*a+c
    let m := b*i+j
    let e := c+j-b*i
    let N := norm b c d
    let T := norm b m l
    let K := e^2-N-T
    (2*b*q*(m*s-l*x))^2 = (b*q^2)*((b*q^2-K)^2-4*(N*T)) := by
  exact companion_cubic (central_norm central) rfl
    (companion_linear (central_norm central) rfl (translated_norm companion))

/-- The repeated-root condition splits into two terms, each nonnegative
    when both norms are negative. -/
theorem singular_decomposition (e N T : Int) :
    (e^2-N-T)^2-4*(N*T) = (N-T)^2+e^2*(e^2-2*N-2*T) := by
  polynomial

private theorem square_nonneg (z : Int) : 0 ≤ z^2 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, ← Int.natAbs_mul_self]
  omega

private theorem zero_of_square_zero {z : Int} (h : z^2 = 0) : z = 0 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_eq_zero] at h
  exact h.elim id id

theorem singular_iff {e N T : Int} (negativeN : N < 0) (negativeT : T < 0) :
    (e^2-N-T)^2 = 4*(N*T) ↔ e = 0 ∧ T = N := by
  constructor
  · intro equality
    have h := singular_decomposition e N T
    rw [equality, Int.sub_self] at h
    have se := square_nonneg e
    have sd := square_nonneg (N-T)
    have pos : 0 < e^2-2*N-2*T := by omega
    have prod := Int.mul_nonneg se (Int.le_of_lt pos)
    have both : e^2*(e^2-2*N-2*T) = 0 := by omega
    have d0 : (N-T)^2 = 0 := by omega
    have e0 := (Int.mul_eq_zero.mp both).resolve_right (by omega)
    exact ⟨zero_of_square_zero e0, by have := zero_of_square_zero d0; omega⟩
  · rintro ⟨rfl, rfl⟩
    polynomial

private theorem square_coordinates (b m l u v : Int) :
    (-m)*(u^2+b*v^2)+b*l*(2*u*v) = b*v*(2*(l*u-m*v))-m*norm b u v ∧
    l*(u^2+b*v^2)-m*(2*u*v) = u*(2*(l*u-m*v))-l*norm b u v := by
  unfold norm
  constructor <;> polynomial

/-- The coordinates used below are exactly those of
    `(-m+l√b)(u+v√b)²`, when the multiplier has norm one. -/
theorem half_orbit_coordinates {b m l u v : Int} (unit : norm b u v = 1) :
    let z := l*u-m*v
    (-m)*(u^2+b*v^2)+b*l*(2*u*v) = 2*b*v*z-m ∧
    l*(u^2+b*v^2)-m*(2*u*v) = 2*u*z-l := by
  have coordinates := square_coordinates b m l u v
  rw [unit, Int.mul_one, Int.mul_one] at coordinates
  exact ⟨coordinates.1.trans (by polynomial), coordinates.2.trans (by polynomial)⟩

/-- Recover a norm-one rational square root from any balanced companion
    with equal norms. For `b*q ≠ 0`, the recovered multiplier is
    `(U+V√b)/H`. All four identities are stated without division. -/
theorem half_orbit_converse {b x s m l q : Int}
    (sameNorm : norm b x s = norm b m l)
    (companion : norm b (x+m) (s+l) = 0-b*q^2) :
    let U := b*(s+l)
    let V := x+m
    let H := b*q
    norm b U V = H^2 ∧ H*q = 2*(l*U-m*V) ∧
    H^2*x = (-m)*(U^2+b*V^2)+b*l*(2*U*V) ∧
    H^2*s = l*(U^2+b*V^2)-m*(2*U*V) := by
  let U := b*(s+l)
  let V := x+m
  let H := b*q
  change norm b U V = H^2 ∧ H*q = 2*(l*U-m*V) ∧
    H^2*x = (-m)*(U^2+b*V^2)+b*l*(2*U*V) ∧
    H^2*s = l*(U^2+b*V^2)-m*(2*U*V)
  have unit : norm b U V = H^2 := by
    calc norm b U V = (0-b)*norm b (x+m) (s+l) := by
           dsimp [U, V, norm]
           polynomial
         _ = H^2 := by rw [companion]; dsimp [H]; polynomial
  have gap : H*q = 2*(l*U-m*V) := by
    have connection : 2*(l*U-m*V) =
        norm b x s - norm b m l - norm b (x+m) (s+l) := by
      dsimp [U, V, norm]
      polynomial
    rw [connection, sameNorm, Int.sub_self, companion]
    dsimp [H]
    polynomial
  have coordinates := square_coordinates b m l U V
  rw [← gap, unit] at coordinates
  refine ⟨unit, gap, ?_, ?_⟩
  · rw [coordinates.1]
    dsimp [H, V]
    polynomial
  · rw [coordinates.2]
    dsimp [H, U]
    polynomial

/-- For a norm-one pair `(u,v)`, this is the half-orbit based at
    `-m+l√b`. Its two companion factors, their sum and their difference
    are given as integers even when one factor vanishes. -/
theorem resonant_half_orbit {b c d i j l u v : Int} (hb : b ≠ 0)
    (balanced : c+j = b*i) (sameNorm : norm b (b*i+j) l = norm b c d)
    (unit : norm b u v = 1) :
    let m := b*i+j
    let z := l*u-m*v
    let a := v*z-i
    let s := 2*u*z-l
    let y := (u-1)*z
    let w := (u+1)*z
    s^2 = 4*(a*(b*a+c))+d^2 ∧ y*w = (a+i)*(b*a+c+j) ∧
      y+w = s+l ∧ w-y = 2*z := by
  let m := b*i+j
  let z := l*u-m*v
  let a := v*z-i
  let s := 2*u*z-l
  change s^2 = 4*(a*(b*a+c))+d^2 ∧
    ((u-1)*z)*((u+1)*z) = (a+i)*(b*a+c+j) ∧
    (u-1)*z+(u+1)*z = s+l ∧ (u+1)*z-(u-1)*z = 2*z
  have unit' : u^2-b*v^2 = 1 := unit
  have center : 2*b*a+c = 2*b*v*z-m := by
    dsimp [a, m]
    rw [Int.mul_sub]
    have rearrange : 2*b*v*z = 2*b*(v*z) := by ac_rfl
    rw [rearrange]
    have twiceBi : 2*b*i = 2*(b*i) := by ac_rfl
    rw [twiceBi]
    omega
  have identity (k : Int) :
      norm b (2*b*v*k-m) (2*u*k-l) - norm b m l =
      4*b*k*((l*u-m*v)-(u^2-b*v^2)*k) := by
    unfold norm
    polynomial
  have residual := identity z
  rw [unit', Int.one_mul, show l*u-m*v = z from rfl,
    Int.sub_self, Int.mul_zero] at residual
  have normalized : norm b (2*b*a+c) s = norm b m l := by
    rw [center]
    exact Int.sub_eq_zero.mp residual
  have outer : b*a+c+j = b*(v*z) := by
    dsimp [a]
    rw [Int.mul_sub]
    omega
  have product : ((u-1)*z)*((u+1)*z) = (u^2-1)*z^2 := by polynomial
  refine ⟨(central_norm_iff hb).mp (normalized.trans sameNorm), ?_, ?_, ?_⟩
  · rw [outer, product, show u^2-1 = b*v^2 by omega, show a+i = v*z by dsimp [a]; omega]
    polynomial
  · dsimp [s]
    polynomial
  · polynomial

#print axioms factor_discriminant
#print axioms central_norm
#print axioms central_norm_iff
#print axioms translated_norm
#print axioms norm_add
#print axioms norm_product
#print axioms companion_linear
#print axioms companion_cubic
#print axioms crossing_cubic
#print axioms singular_decomposition
#print axioms singular_iff
#print axioms half_orbit_coordinates
#print axioms half_orbit_converse
#print axioms resonant_half_orbit

end PellNeighbours
