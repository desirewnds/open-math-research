import Std

namespace SlopeArithmetic

/-- The reduced slope `q/p` supplies an integral factor pair for the two
    outer factors `a+h` and `b*a+k` precisely at these congruences. -/
def Occurs (b p q a h k : Int) : Prop :=
  p ∣ a+h ∧ q ∣ b*a+k

private theorem cancel_coprime {m n x : Int} (primitive : m.gcd n = 1)
    (divides : m ∣ n*x) : m ∣ x := by
  apply Int.natAbs_dvd_natAbs.mp
  have h := Int.natAbs_dvd_natAbs.mpr divides
  rw [Int.natAbs_mul] at h
  have both := Nat.dvd_gcd (Nat.dvd_mul_right m.natAbs x.natAbs) h
  rw [Nat.gcd_mul_right] at both
  change Nat.gcd m.natAbs n.natAbs = 1 at primitive
  simpa only [primitive, Nat.one_mul] using both

private theorem primitive_symm {p q : Int} (primitive : p.gcd q = 1) :
    q.gcd p = 1 := by
  simpa only [Int.gcd, Nat.gcd_comm q.natAbs p.natAbs] using primitive

private theorem exchange {b p q r s : Int} (reciprocal : q*s = b*p*r) :
    s*q = b*r*p := by
  calc s*q = q*s := Int.mul_comm _ _
       _ = b*p*r := reciprocal
       _ = b*r*p := by ac_rfl

/-- Reducing the reciprocal `b*p/q` to `s/r` removes exactly `gcd(q,b)`. -/
theorem reduced_reciprocal {b p q r s : Nat} (hq : 0 < q) (hr : 0 < r)
    (first : p.gcd q = 1) (second : r.gcd s = 1) (reciprocal : q*s = b*p*r) :
    q / q.gcd b = r ∧ b*p / q.gcd b = s := by
  have one : q.gcd p = 1 := (Nat.gcd_comm q p).trans first
  have clean : q.gcd (b*p) = q.gcd b := by
    apply Nat.dvd_antisymm
    · simpa only [one, Nat.mul_one] using Nat.gcd_mul_dvd_mul_gcd q b p
    · simpa only [Nat.mul_comm p b] using Nat.gcd_dvd_gcd_mul_left_right q b p
  have denominator : q = q.gcd b * r := by
    calc q = (q*r).gcd (q*s) := by rw [Nat.gcd_mul_left, second, Nat.mul_one]
         _ = (q*r).gcd ((b*p)*r) := by rw [reciprocal]
         _ = q.gcd b * r := by rw [Nat.gcd_mul_right, clean]
  have numerator : b*p = q.gcd b * s := by
    apply Nat.eq_of_mul_eq_mul_right hr
    calc b*p*r = q*s := reciprocal.symm
         _ = (q.gcd b * r)*s := congrArg (fun t => t*s) denominator
         _ = (q.gcd b * s)*r := by ac_rfl
  have pos := Nat.gcd_pos_of_pos_left b hq
  exact ⟨(congrArg (fun t => t / q.gcd b) denominator).trans (Nat.mul_div_right r pos),
         (congrArg (fun t => t / q.gcd b) numerator).trans (Nat.mul_div_right s pos)⟩

/-- For two primitive slopes with product `b`, multiplying an arbitrary
    integer by `b` exchanges one numerator modulus for the other denominator. -/
theorem reciprocal_divisor_iff {b p q r s : Int} (hb : b ≠ 0)
    (first : p.gcd q = 1) (second : r.gcd s = 1)
    (reciprocal : q*s = b*p*r) (x : Int) : q ∣ b*x ↔ r ∣ x := by
  constructor
  · rintro ⟨t, hx⟩
    have scaled : s*x = r*(p*t) := by
      apply Int.eq_of_mul_eq_mul_left hb
      calc b*(s*x) = s*(b*x) := by ac_rfl
           _ = (q*s)*t := by rw [hx]; ac_rfl
           _ = b*(r*(p*t)) := by rw [reciprocal]; ac_rfl
    exact cancel_coprime second ⟨p*t, scaled⟩
  · rintro ⟨t, hx⟩
    have divides : q ∣ p*(b*r) := ⟨s, by
      calc p*(b*r) = b*p*r := by ac_rfl
           _ = q*s := reciprocal.symm⟩
    have reduced := cancel_coprime (primitive_symm first) divides
    rw [hx, ← Int.mul_assoc]
    exact Int.dvd_trans reduced (Int.dvd_mul_right (b*r) t)

private theorem dvd_diff_right {m x y : Int} (hx : m ∣ x) :
    m ∣ y ↔ m ∣ x-y := by
  constructor
  · exact Int.dvd_sub hx
  · intro hd
    simpa only [Int.sub_sub_self] using Int.dvd_sub hx hd

private theorem dvd_diff_left {m x y : Int} (hy : m ∣ y) :
    m ∣ x ↔ m ∣ x-y := by
  constructor
  · intro hx
    exact Int.dvd_sub hx hy
  · intro hd
    simpa only [Int.sub_add_cancel] using Int.dvd_add hd hy

/-- Given one occurrence, the second reciprocal slope occurs at the same
    parameter exactly when both signed offset differences vanish modulo
    the indicated numerators. The test is independent of the parameter. -/
theorem reciprocal_occurs_iff_offsets {a b p q r s h k h' k' : Int}
    (hb : b ≠ 0) (first : p.gcd q = 1) (second : r.gcd s = 1)
    (reciprocal : q*s = b*p*r) (hit : Occurs b p q a h k) :
    Occurs b r s a h' k' ↔ q ∣ k-b*h' ∧ s ∣ k'-b*h := by
  have firstTest := (reciprocal_divisor_iff hb first second reciprocal (a+h')).symm.trans
    (dvd_diff_right (y := b*(a+h')) hit.2)
  have div := (reciprocal_divisor_iff hb second first (exchange reciprocal) (a+h)).mpr hit.1
  have secondTest := dvd_diff_left (x := b*a+k') div
  rw [show b*a+k-b*(a+h') = k-b*h' by rw [Int.mul_add]; omega] at firstTest
  rw [show b*a+k'-b*(a+h) = k'-b*h by rw [Int.mul_add]; omega] at secondTest
  exact and_congr firstTest secondTest

private theorem zero_of_short_multiple {m x : Int} (divides : m ∣ x)
    (short : x.natAbs < m.natAbs) : x = 0 := by
  by_cases hz : x = 0
  · exact hz
  · have pos := Nat.pos_of_ne_zero (fun h => hz (Int.natAbs_eq_zero.mp h))
    have bound := Nat.le_of_dvd pos (Int.natAbs_dvd_natAbs.mpr divides)
    omega

/-- For signed offsets shorter than their respective numerator moduli,
    simultaneous reciprocal slopes force the two outer layers to be reflections. -/
theorem reciprocal_offset_rigidity {a b p q r s h k h' k' : Int}
    (hb : b ≠ 0) (first : p.gcd q = 1) (second : r.gcd s = 1)
    (reciprocal : q*s = b*p*r)
    (hit : Occurs b p q a h k) (hit' : Occurs b r s a h' k')
    (short : (k-b*h').natAbs < q.natAbs) (short' : (k'-b*h).natAbs < s.natAbs) :
    k = b*h' ∧ k' = b*h := by
  have offsets := (reciprocal_occurs_iff_offsets hb first second reciprocal hit).mp hit'
  exact ⟨Int.sub_eq_zero.mp (zero_of_short_multiple offsets.1 short),
         Int.sub_eq_zero.mp (zero_of_short_multiple offsets.2 short')⟩

/-- Reflection of the outer offsets gives precisely the same set of parameters. -/
theorem reflected_occurrence_iff {b p q r s : Int} (hb : b ≠ 0)
    (first : p.gcd q = 1) (second : r.gcd s = 1)
    (reciprocal : q*s = b*p*r) (a h h' : Int) :
    Occurs b p q a h (b*h') ↔ Occurs b r s a h' (b*h) := by
  unfold Occurs
  rw [← Int.mul_add, ← Int.mul_add,
      reciprocal_divisor_iff hb first second reciprocal (a+h'),
      reciprocal_divisor_iff hb second first (exchange reciprocal) (a+h)]
  exact and_comm

/-- At reflected offsets the two integral inner factors occur in reverse order.
    The displayed identities specify the factors without rational division. -/
theorem reflected_factors_swap {a b p q r s h h' x y : Int}
    (hp : p ≠ 0) (hq : q ≠ 0) (reciprocal : q*s = b*p*r)
    (leftFactor : p*x = q*(a+h)) (rightFactor : q*y = p*(b*a+b*h')) :
    r*y = s*(a+h') ∧ s*x = r*(b*a+b*h) := by
  constructor
  · apply Int.eq_of_mul_eq_mul_left hq
    calc q*(r*y) = r*(q*y) := by ac_rfl
         _ = (b*p*r)*(a+h') := by rw [rightFactor, ← Int.mul_add]; ac_rfl
         _ = q*(s*(a+h')) := by rw [← reciprocal]; ac_rfl
  · apply Int.eq_of_mul_eq_mul_left hp
    calc p*(s*x) = s*(p*x) := by ac_rfl
         _ = (q*s)*(a+h) := by rw [leftFactor]; ac_rfl
         _ = p*(r*(b*a+b*h)) := by rw [reciprocal, ← Int.mul_add]; ac_rfl

private theorem product_modulus {p q r t : Int} (first : p.gcd q = 1)
    (denom : r ∣ q) : (p ∣ t ∧ r ∣ t) ↔ p*r ∣ t := by
  constructor
  · rintro ⟨h, z, hz⟩
    obtain ⟨e, he⟩ := denom
    have scaled : p ∣ q*z := by
      rw [he, show r*e*z = e*(r*z) by ac_rfl, ← hz]
      exact Int.dvd_trans h (Int.dvd_mul_left e t)
    obtain ⟨u, hu⟩ := cancel_coprime first scaled
    exact ⟨u, by rw [hz, hu]; ac_rfl⟩
  · intro h
    exact ⟨Int.dvd_trans (Int.dvd_mul_right p r) h,
           Int.dvd_trans (Int.dvd_mul_left p r) h⟩

/-- From any occupied parameter, the admissible translations for the first
    slope are precisely the multiples of the product of the two reduced
    denominators. Exchanging the slopes gives the identical period for the second. -/
theorem reciprocal_period_iff {a b p q r s h k : Int} (hb : b ≠ 0)
    (first : p.gcd q = 1) (second : r.gcd s = 1)
    (reciprocal : q*s = b*p*r) (hit : Occurs b p q a h k) (t : Int) :
    Occurs b p q (a+t) h k ↔ p*r ∣ t := by
  have denom : r ∣ q := by
    apply cancel_coprime second
    exact ⟨b*p, by rw [Int.mul_comm s q, reciprocal]; ac_rfl⟩
  have leftShift := dvd_diff_left (x := a+t+h) hit.1
  have rightShift := dvd_diff_left (x := b*(a+t)+k) hit.2
  rw [show a+t+h-(a+h) = t by omega] at leftShift
  rw [show b*(a+t)+k-(b*a+k) = b*t by rw [Int.mul_add]; omega] at rightShift
  exact (and_congr leftShift
    (rightShift.trans (reciprocal_divisor_iff hb first second reciprocal t))).trans
      (product_modulus first denom)

#print axioms reduced_reciprocal
#print axioms reciprocal_divisor_iff
#print axioms reciprocal_occurs_iff_offsets
#print axioms reciprocal_offset_rigidity
#print axioms reflected_occurrence_iff
#print axioms reflected_factors_swap
#print axioms reciprocal_period_iff

end SlopeArithmetic
