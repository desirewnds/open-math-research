import RouteGraph

namespace Routes
open SumProduct Component

/-- Here Z is proportional to the square root of the covering budget. -/
theorem slope_range {a E t T d e b Z : Nat} (ht : 0<t)
    (hd : d≤e) (he : e≤d*t)
    (hz : (144*b)*(144*b)*t ≤ Z*Z)
    (scale₁ : 4*a*T*(Z*Z) ≤ E*E) (scale₂ : E*E ≤ 8*a*T*(Z*Z))
    (n₁ : 4*a ≤ T*(d*e)) (n₂ : T*(d*e) ≤ 32*a) :
    144*b*a ≤ d*E ∧ d*E ≤ 16*a*Z := by
  have small : T*(d*d) ≤ 32*a := Nat.le_trans
    (Nat.mul_le_mul_left T (Nat.mul_le_mul_left d hd)) n₂
  have large : 4*a ≤ T*(d*(d*t)) :=
    Nat.le_trans n₁ (Nat.mul_le_mul_left T (Nat.mul_le_mul_left d he))
  constructor
  · apply sq_le
    apply Nat.le_of_mul_le_mul_left _ ht
    have h := Nat.mul_le_mul_left (4*a*(Z*Z)) large
    have j := Nat.mul_le_mul_left (t*d*d) scale₁
    have g := Nat.mul_le_mul_left (a*a) hz
    products
  · apply sq_le
    have h := Nat.mul_le_mul_left (8*a*(Z*Z)) small
    have j := Nat.mul_le_mul_left (d*d) scale₂
    products

theorem choose_side {a E t T d e b n Z : Nat}
    (ha : 0<a) (hb : 8≤b) (ht : 0<t) (hn : Z ≤ 2^n)
    (hz : (144*b)*(144*b)*t ≤ Z*Z)
    (hE : E≤5*a) (hd : d≤e) (he : e≤d*t)
    (scale₁ : 4*a*T*(Z*Z) ≤ E*E) (scale₂ : E*E ≤ 8*a*T*(Z*Z))
    (n₁ : 4*a ≤ T*(d*e)) (n₂ : T*(d*e) ≤ 32*a) :
    ∃ m p, 0<m ∧ m ∣ 2^n * fac (2*(16*b)) ∧ d=p+m ∧ 0<p ∧
      b*(2*a*(2*m)) ≤ b*(p*E) + 2*a*(2*m) ∧ p*E ≤ 2*a*(2*m) := by
  obtain ⟨lo,hi⟩ := slope_range ht hd he hz scale₁ scale₂ n₁ n₂
  have hmin : 16*b*(4*a+E) ≤ d*E := by
    have l := Nat.mul_le_mul_left (16*b) hE
    products
  have hmax : d*E ≤ 2^n*(2*(16*b)*(4*a+E)) := by
    apply Nat.le_trans hi
    apply Nat.le_trans _ (Nat.mul_le_mul hn (Nat.le_refl _))
    have h2 := Nat.mul_le_mul_left (Z*a) hb
    products
  obtain ⟨m,hm,hdv,l,h⟩ := divisor_net n (by omega : 0<16*b)
    (by omega : 0<4*a+E) hmin hmax
  have gt : m < d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=E)
    have g := Nat.mul_le_mul_left m hE
    have h1 := Nat.mul_le_mul_left (a*m) hb
    have h2 := Nat.mul_le_mul_left (m*E) hb
    have h3 : d*E ≤ m*E ∨ m*E < d*E := by omega
    rcases h3 with hc | hc
    · have h4 := Nat.mul_le_mul_left (16*b+1) hc
      have h5 := Nat.mul_pos ha hm
      products
    · exact hc
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt gt)
  have pd : d=p+m := by omega
  refine ⟨m,p,hm,hdv,pd,by omega,?_,?_⟩
  · have g := Nat.mul_le_mul_left m hE
    rw [pd] at l h
    products
  · rw [pd] at l
    products

end Routes

#print axioms Routes.slope_range
#print axioms Routes.choose_side
