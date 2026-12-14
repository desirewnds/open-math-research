import WindowBarrier
import GraphBridge

/-! The strict quadratic jump bound is attained after integer rounding
    on a square grid.  Both endpoints use the project's graph. -/
namespace SumProduct.SquareSteps
open Component LayerBarrier

theorem step {r u v : Nat} (hr : 0 < r) (hu : 0 < u) (huv : u < v) :
    let s := 2*(r*r)+r*(u+v)
    Adj (r*r) (fun _ => True) s (s+u*v) := by
  let s := 2*(r*r)+r*(u+v)
  have hin : (r+u)*r < r*(r+v) := by
    rw [Nat.mul_comm (r+u)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hr
  have hout : r*r < (r+u)*(r+v) := by
    have h := Nat.mul_lt_mul_of_pos_left (show r < r+v by omega) hr
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega))
  have rect : Rectangle (r*r) s (s+u*v) ((r*r)*((r+u)*(r+v))) r r u v := by
    refine ⟨hr,hr,hu,by omega,Nat.le_refl _,hin,hout,?_,?_,rfl⟩
    · unfold s
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm u r]
      omega
    · unfold s
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm u r]
      omega
  exact ⟨_,trivial,rect.represents⟩

/-- If the two offsets differ by one or two, no larger jump is possible. -/
theorem maximal {r u v : Nat} (hr : 0 < r) (hu : 0 < u)
    (huv : u < v) (hnear : v ≤ u+2) :
    let s := 2*(r*r)+r*(u+v)
    Adj (r*r) (fun _ => True) s (s+u*v) ∧
    ∀ j, Adj (r*r) (fun _ => True) s (s+j) → j ≤ u*v := by
  refine ⟨step hr hu huv,?_⟩
  intro j edge
  have h := SharpTailDistance.adj_jump_bound edge
  have hmul : r*(u+v)*(r*(u+v)) = r*r*((u+v)*(u+v)) := by ac_rfl
  rw [hmul, show 4*(r*r*j) = r*r*(4*j) by ac_rfl] at h
  have hj : 4*j < (u+v)*(u+v) := Nat.lt_of_mul_lt_mul_left h
  have cases : v = u+1 ∨ v = u+2 := by omega
  rcases cases with hv | hv <;> subst v <;>
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
               Nat.mul_two, Nat.two_mul] at hj ⊢ <;> omega

#print axioms step
#print axioms maximal
end SumProduct.SquareSteps
