import RouteGraph
namespace Routes
open SumProduct Component

/-- An integer bracket for a prescribed jump. -/
theorem choose_target {a b E L : Nat} (ha : 0<a) (hb : 8≤b)
    (hL : 0<L) (hE : E ≤ 5*a) :
    ∃ J : Nat, J ≤ a ∧
      b*(4*a*(8*L*J)) + 2*(E*E) ≤ b*(E*E) ∧
      b*(E*E) < b*(4*a*(8*L*(J+1))) + 2*(E*E) := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 2≤b by omega)
  let v := b*(4*a*(8*L))
  have hv : 0<v := Nat.mul_pos (by omega : 0<b)
    (Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.mul_pos (by decide) hL))
  obtain ⟨J,lead⟩ : ∃ J, v*J ≤ z*(E*E) ∧ z*(E*E) < v*(J+1) :=
    ⟨z*(E*E)/v, floor_div hv⟩
  have split := congrArg (fun x => x*(E*E)) hz
  change b*(E*E) = (2+z)*(E*E) at split
  have lo : b*(4*a*(8*L*J))+2*(E*E) ≤ b*(E*E) := by
    unfold v at lead
    products
  have cap : 4*a*(8*L*J) ≤ E*E := Nat.le_of_mul_le_mul_left
    (by omega : b*(4*a*(8*L*J)) ≤ b*(E*E)) (by omega)
  have small : J ≤ a := by
    have le := Nat.mul_le_mul hE hE
    have h := Nat.mul_le_mul_left (a*J) (show 1≤L by omega)
    apply Nat.le_of_mul_le_mul_left _ ha
    products
  refine ⟨J,small,lo,?_⟩
  unfold v at lead
  products

theorem choose_centre {a b E L q t W k : Nat} (ha : 0<a) (hb : 8≤b)
    (he : 0<E) (hE : E ≤ 5*a) (hL : 0<L) (hq : 0<q)
    (hs : 4*L*k=2*a+E) (hw : b*(t+2) ≤ W)
    (fit : 4*a*(8*L*q)*W ≤ E*E)
    (cover : ∀ x : Nat, x ≤ 3*a → Covers x t) :
    ∃ d e r, 0<d ∧ d≤e ∧ e≤d*t ∧ 0<r ∧ q*(d*e)=k+r ∧
      b*(4*a*(8*L*r)) + 2*(E*E) ≤ b*(E*E) ∧
      b*(E*E) ≤ b*(4*a*(8*L*r)) + 4*(E*E) := by
  obtain ⟨J,hJ,lo,hi⟩ := choose_target ha hb hL hE
  have err : b*(4*a*(8*L*(q*(t+1)+1))) ≤ E*E := by
    have h := Nat.mul_le_mul_left (4*a*(8*L*q)) hw
    have h' := Nat.mul_le_mul_left (b*(4*a*(8*L))) (show 1≤q by omega)
    products
  have hj : q*(t+1) < J := by
    by_cases hc : J ≤ q*(t+1)
    · have hh := Nat.mul_le_mul_left (b*(4*a*(8*L))) hc
      have hg := Nat.mul_le_mul_right (E*E) hb
      have hp := Nat.mul_pos he he
      products
    · omega
  obtain ⟨x,dx⟩ : ∃ x, q*x ≤ k+J ∧ k+J < q*(x+1) := ⟨(k+J)/q,floor_div hq⟩
  have hx : 1≤x := by
    have ht := Nat.le_mul_of_pos_right q (show 0<t+1 by omega)
    by_cases hz : x=0
    · rw [hz,Nat.zero_add,Nat.mul_one] at dx; omega
    · exact Nat.pos_of_ne_zero hz
  have hx' : x≤3*a := by
    have h := Nat.le_mul_of_pos_right k hL
    have hl := Nat.le_mul_of_pos_right x hq
    products
  obtain ⟨d,e,hd,hde,hbal,h1,h2⟩ := cover x hx' hx
  have pass : q*(d*e) ≤ k+J ∧ k+J ≤ q*(d*e)+q*(t+1) := by
    have h := Nat.mul_le_mul_left q h2
    have h' := Nat.mul_le_mul_left q h1
    products
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ q*(d*e))
  refine ⟨d,e,r,hd,hde,hbal,by omega,hr,?_,?_⟩
  · have h := Nat.mul_le_mul_left (b*(4*a*(8*L))) (by omega : r≤J)
    products
  · have h := Nat.mul_le_mul_left (b*(4*a*(8*L))) (by omega : J≤r+q*(t+1))
    products

end Routes

#print axioms Routes.choose_target
#print axioms Routes.choose_centre
