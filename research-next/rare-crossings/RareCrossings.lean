import Std

namespace RareCrossings

/-- The reduced ratios of the two inner factors to the endpoint `a`.
    Their denominators are positive even when the opposite endpoint is zero. -/
structure PrimitiveRectangle (a b c x y g p q r t : Nat) : Prop where
  scale_pos : 0 < g
  left_den_pos : 0 < p
  right_den_pos : 0 < r
  left_primitive : Nat.gcd p q = 1
  right_primitive : Nat.gcd r t = 1
  endpoint : a = g * p * r
  left_factor : x = g * q * r
  right_factor : y = g * p * t
  opposite : b * a + c = g * q * t
  scale_dvd_offset : g ∣ c

private theorem reduce_pair {u v : Nat} (hu : 0 < u) :
    ∃ p q, 0 < p ∧ Nat.gcd p q = 1 ∧
      u = Nat.gcd u v * p ∧ v = Nat.gcd u v * q := by
  let d := Nat.gcd u v
  have hd : 0 < d := Nat.gcd_pos_of_pos_left v hu
  obtain ⟨p, hup⟩ := Nat.gcd_dvd_left u v
  obtain ⟨q, hvq⟩ := Nat.gcd_dvd_right u v
  change u = d * p at hup
  change v = d * q at hvq
  have hp : 0 < p := Nat.pos_of_mul_pos_left (hup ▸ hu)
  have h : Nat.gcd u v = d := rfl
  rw [hup, hvq, Nat.gcd_mul_left] at h
  have primitive : Nat.gcd p q = 1 :=
    Nat.eq_of_mul_eq_mul_left hd (by simpa only [Nat.mul_one] using h)
  exact ⟨p, q, hp, primitive, hup, hvq⟩

/-- Every factorization of the endpoint product has two simultaneous primitive
    ratios. The common scale divides the offset, including when `c = 0`. -/
theorem primitive_endpoint_rectangle {a b c x y : Nat}
    (ha : 0 < a) (product : x * y = a * (b * a + c)) :
    ∃ g p q r t, PrimitiveRectangle a b c x y g p q r t := by
  let d := Nat.gcd a x
  have hd : 0 < d := Nat.gcd_pos_of_pos_left x ha
  obtain ⟨p, q, hp, hpq, hap, hxq⟩ := reduce_pair (v := x) ha
  change a = d * p at hap
  change x = d * q at hxq
  have divides_product : a ∣ x * y := ⟨b * a + c, product⟩
  have divides_gcd := Nat.dvd_gcd (Nat.dvd_mul_right a y) divides_product
  rw [Nat.gcd_mul_right] at divides_gcd
  change a ∣ d * y at divides_gcd
  obtain ⟨z, hz⟩ := divides_gcd
  have hyz : y = p * z := Nat.eq_of_mul_eq_mul_left hd (by
    calc d * y = a * z := hz
         _ = d * (p * z) := by rw [hap, Nat.mul_assoc])
  have hop : b * a + c = q * z := by
    apply Eq.symm
    apply Nat.eq_of_mul_eq_mul_left ha
    calc a * (q * z) = x * y := by rw [hap, hxq, hyz]; ac_rfl
         _ = a * (b * a + c) := product
  let g := Nat.gcd d z
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hd
  obtain ⟨r, t, hr, hrt, hdr, hzt⟩ := reduce_pair (v := z) hd
  change d = g * r at hdr
  change z = g * t at hzt
  have end_a : a = g * p * r := by calc
    a = d * p := hap
    _ = g * p * r := by rw [hdr]; ac_rfl
  have end_b : b * a + c = g * q * t := by calc
    b * a + c = q * z := hop
    _ = g * q * t := by rw [hzt]; ac_rfl
  have divides_a : g ∣ a := ⟨p * r, end_a.trans (Nat.mul_assoc g p r)⟩
  have divides_ba := Nat.dvd_trans divides_a (Nat.dvd_mul_left a b)
  have divides_end : g ∣ b * a + c := ⟨q * t, end_b.trans (Nat.mul_assoc g q t)⟩
  refine ⟨g, p, q, r, t, hg, hp, hr, hpq, hrt, end_a, ?_, ?_, end_b,
    (Nat.dvd_add_iff_right divides_ba).mpr divides_end⟩
  · calc x = d * q := hxq
         _ = g * q * r := by rw [hdr]; ac_rfl
  · calc y = p * z := hyz
         _ = g * p * t := by rw [hzt]; ac_rfl

/-- Cross multiplication identifies the reduced fractions with `x/a` and `y/a`. -/
theorem PrimitiveRectangle.ratio_identities {a b c x y g p q r t : Nat}
    (rect : PrimitiveRectangle a b c x y g p q r t) :
    q * a = p * x ∧ t * a = r * y := by
  rw [rect.endpoint, rect.left_factor, rect.right_factor]
  constructor <;> ac_rfl

/-- For positive offset the scale bound gives a lower bound for the product of
    the two reduced denominators. -/
theorem PrimitiveRectangle.positive_offset_bound {a b c x y g p q r t : Nat}
    (rect : PrimitiveRectangle a b c x y g p q r t) (hc : 0 < c) :
    a ≤ c * p * r := by
  rw [rect.endpoint]
  exact Nat.mul_le_mul_right r (Nat.mul_le_mul_right p
    (Nat.le_of_dvd hc rect.scale_dvd_offset))

/-- At most one side of a given rectangle can have denominator at most `P`
    when `c * P^2 < a` and the offset is positive. -/
theorem PrimitiveRectangle.excludes_two_short_denominators {a b c x y g p q r t P : Nat}
    (rect : PrimitiveRectangle a b c x y g p q r t) (hc : 0 < c)
    (short : c * P * P < a) : P < p ∨ P < r := by
  by_cases hp : P < p
  · exact Or.inl hp
  · apply Or.inr
    by_cases hr : P < r
    · exact hr
    · have bound := Nat.le_trans (rect.positive_offset_bound hc)
          (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega : p ≤ P)) (by omega : r ≤ P))
      omega

#print axioms primitive_endpoint_rectangle
#print axioms PrimitiveRectangle.ratio_identities
#print axioms PrimitiveRectangle.positive_offset_bound
#print axioms PrimitiveRectangle.excludes_two_short_denominators

end RareCrossings
