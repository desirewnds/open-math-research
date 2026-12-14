import Std

namespace CrossingScale

private theorem reduce_side {p q t n : Nat}
    (hp : 0 < p) (hq : 0 < q) (short : p ≤ t) :
    ∃ P Q : Nat, 0 < P ∧ 0 < Q ∧ Nat.gcd P Q = 1 ∧
      P*P ≤ p*t ∧ P ∣ p*t ∧ Q ∣ q*n ∧ Q*(p*t) = P*(q*t) := by
  let g := Nat.gcd p q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  obtain ⟨P, hP⟩ := Nat.gcd_dvd_left p q
  obtain ⟨Q, hQ⟩ := Nat.gcd_dvd_right p q
  change p = g*P at hP
  change q = g*Q at hQ
  have pair : Nat.gcd P Q = 1 := by
    have h : Nat.gcd p q = g := rfl
    rw [hP, hQ, Nat.gcd_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa only [Nat.mul_one] using h)
  have pp : 0 < P := by
    cases P with
    | zero => simp at hP; omega
    | succ _ => omega
  have qq : 0 < Q := by
    cases Q with
    | zero => simp at hQ; omega
    | succ _ => omega
  have pd : P ∣ p := ⟨g, hP.trans (Nat.mul_comm g P)⟩
  have qd : Q ∣ q := ⟨g, hQ.trans (Nat.mul_comm g Q)⟩
  have small := Nat.le_of_dvd hp pd
  refine ⟨P,Q,pp,qq,pair,?_,Nat.dvd_trans pd (Nat.dvd_mul_right p t),
    Nat.dvd_trans qd (Nat.dvd_mul_right q n),?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right P small)
      (Nat.mul_le_mul_left p (Nat.le_trans small short))
  · rw [hP,hQ]
    ac_rfl

/-- Outer factors p*t, q*n and inner factors q*t, p*n form a rectangle.
    Either inner factor divided by the smaller outer factor may supply the
    desired reduced ratio. Products encode both ratio equality and the
    square-root cutoff without any division or real-number assumptions. -/
theorem short_denominator {p t q n : Nat}
    (hp : 0 < p) (ht : 0 < t) (hq : 0 < q) (hn : 0 < n) :
    ∃ P Q : Nat, 0 < P ∧ 0 < Q ∧ Nat.gcd P Q = 1 ∧
      P*P ≤ p*t ∧ P ∣ p*t ∧ Q ∣ q*n ∧
      (Q*(p*t) = P*(q*t) ∨ Q*(p*t) = P*(p*n)) := by
  by_cases side : p ≤ t
  · obtain ⟨P,Q,pp,qq,pair,cut,pd,qd,ratio⟩ := reduce_side (n := n) hp hq side
    exact ⟨P,Q,pp,qq,pair,cut,pd,qd,Or.inl ratio⟩
  · have h := reduce_side (n := q) ht hn (by omega : t ≤ p)
    rw [Nat.mul_comm t p, Nat.mul_comm n q, Nat.mul_comm n p] at h
    obtain ⟨P,Q,pp,qq,pair,cut,pd,qd,ratio⟩ := h
    exact ⟨P,Q,pp,qq,pair,cut,pd,qd,Or.inr ratio⟩

/-- The signed product controlling two reduced slopes near the same square root.
    This identity itself works for all integer inputs. -/
theorem determinant_product (b p q u v : Int) :
    (q*u-p*v)*(q*v-b*p*u) =
      (u*v)*(q*q+b*(p*p)) - (p*q)*(v*v+b*(u*u)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Every common divisor of the two periods divides the signed product.
    Positivity and arithmetic estimates on the factors belong to the paper. -/
theorem common_divisor {b p q u v g : Int}
    (first : g ∣ p*q) (second : g ∣ u*v) :
    g ∣ (q*u-p*v)*(q*v-b*p*u) := by
  obtain ⟨i, hi⟩ := first
  obtain ⟨j, hj⟩ := second
  refine ⟨j*(q*q+b*(p*p))-i*(v*v+b*(u*u)), ?_⟩
  rw [determinant_product, hj, hi, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]

#print axioms short_denominator
#print axioms determinant_product
#print axioms common_divisor

end CrossingScale
