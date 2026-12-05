import LayerBarrier

/-!
Step counts in the same admissible equal-product graph as the component formula.
The reciprocal lower bound is written entirely as a natural-number inequality.
-/
namespace SumProduct.PathDistance
open SumProduct.Component SumProduct.LayerBarrier

/-- The original path relation with its number of edges retained. -/
inductive Walk (a : Nat) (allow : Nat → Prop) : Nat → Nat → Nat → Prop where
  | refl (s) : Walk a allow 0 s s
  | step {n s t u} : Adj a allow s t → Walk a allow n t u → Walk a allow (n+1) s u

theorem path_iff_walk {a s t : Nat} {allow : Nat → Prop} :
    Path a allow s t ↔ ∃ n, Walk a allow n s t := by
  constructor
  · intro path
    induction path with
    | refl x => exact ⟨0, .refl x⟩
    | step e _ ih =>
        obtain ⟨n, rest⟩ := ih
        exact ⟨n+1, .step e rest⟩
  · rintro ⟨_, walk⟩
    induction walk with
    | refl x => exact .refl x
    | step e _ ih => exact .step e ih

private theorem offset_bound {a s t : Nat} {allow : Nat → Prop}
    (ha : 1 ≤ a) (edge : Adj a allow s t) :
    4*a*(t-2*a) ≤ 4*a*(s-2*a) + (s-2*a)*(t-2*a) := by
  by_cases h : t ≤ s
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : t-2*a ≤ s-2*a))
      (Nat.le_add_right _ _)
  obtain ⟨v, _, hs, ht⟩ := edge
  obtain ⟨p, z, u, w, rect⟩ := rectangle_of_representations ha (by omega : s<t) hs ht
  have hsum := rect.equations.2.1
  have hstart : 2*a ≤ s := by obtain ⟨x,y,hx,hy,hxy,_⟩ := hs; omega
  have hdiff : t-2*a = (s-2*a) + u*w := by omega
  have hsqr := rect.jump_bound (Nat.le_refl s)
  calc
    4*a*(t-2*a) = 4*a*(s-2*a) + 4*a*(u*w) := by rw [hdiff,Nat.mul_add]
    _ ≤ 4*a*(s-2*a) + (s-2*a)*(s-2*a) := Nat.add_le_add_left hsqr _
    _ ≤ 4*a*(s-2*a) + (s-2*a)*(t-2*a) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

private theorem compose {b d e f n : Nat} (he : 0<e)
    (h1 : b*e ≤ b*d + d*e) (h2 : b*f ≤ b*e + n*e*f) :
    b*f ≤ b*d + (n+1)*d*f := by
  have h3 : e*(b*f) ≤ e*(b*d + (n+1)*d*f) := by
    calc
      e*(b*f) = (b*e)*f := by ac_rfl
      _ ≤ (b*d+d*e)*f := Nat.mul_le_mul_right _ h1
      _ = (b*f)*d+(d*e)*f := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
      _ ≤ (b*e+n*e*f)*d+(d*e)*f :=
        Nat.add_le_add_right (Nat.mul_le_mul_right d h2) _
      _ = e*(b*d+(n+1)*d*f) := by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
        ac_rfl
  exact Nat.le_of_mul_le_mul_left h3 he

/-- Clearing denominators in 1/(s-2a) - 1/(t-2a) ≤ n/(4a).
    Arbitrary decreasing and repeated steps are permitted. -/
theorem reciprocal_walk {a n s t : Nat} {allow : Nat → Prop} (ha : 1 ≤ a)
    (walk : Walk a allow n s t) :
    4*a*(t-2*a) ≤ 4*a*(s-2*a) + n*(s-2*a)*(t-2*a) := by
  induction walk with
  | refl x => simp
  | @step n x y z edge _ ih =>
      have hy : 0 < y-2*a := by
        obtain ⟨_, _, _, i, j, hi, hij, eq, _⟩ := edge
        omega
      exact compose hy (offset_bound ha edge) ih

/-- From offset D ≤ a every walk to a sum ≥6a uses at least 3a/D edges,
    given without division so the rounding is exact. -/
theorem to_tail_lower {a n D t : Nat} {allow : Nat → Prop} (ha : 1 ≤ a)
    (hD : D ≤ a) (ht : 6*a ≤ t) (walk : Walk a allow n (2*a+D) t) :
    3*a ≤ n*D := by
  have h := reciprocal_walk ha walk
  rw [show 2*a+D-2*a=D by omega] at h
  have hle : (4*a)*D ≤ a*(t-2*a) := by
    calc
      (4*a)*D = a*(4*D) := by ac_rfl
      _ ≤ a*(t-2*a) := Nat.mul_le_mul_left _ (by omega)
  have hwide : (3*a)*(t-2*a) ≤ (n*D)*(t-2*a) := by
    have heq : (4*a)*(t-2*a) = (3*a)*(t-2*a)+a*(t-2*a) := by
      rw [show 4*a = 3*a+a by omega, Nat.add_mul]
    omega
  rw [Nat.mul_comm (3*a) (t-2*a), Nat.mul_comm (n*D) (t-2*a)] at hwide
  exact Nat.le_of_mul_le_mul_left hwide (by omega)

end SumProduct.PathDistance

#check @SumProduct.PathDistance.path_iff_walk
#check @SumProduct.PathDistance.reciprocal_walk
#check @SumProduct.PathDistance.to_tail_lower
#print axioms SumProduct.PathDistance.path_iff_walk
#print axioms SumProduct.PathDistance.reciprocal_walk
#print axioms SumProduct.PathDistance.to_tail_lower
