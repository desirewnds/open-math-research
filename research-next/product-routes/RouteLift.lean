import RouteMesh
import RouteAim
namespace Routes
open SumProduct Component

theorem wire {a b E L k q d e r p m : Nat} (ha : 0<a) (hb : 8≤b)
    (hE : 0<E) (hL : 0<L) (hs : 4*L*k=2*a+E)
    (hr : 0<r) (eq : q*(d*e)=k+r)
    (near : b*(4*a*(8*L*r)) + 2*(E*E) ≤ b*(E*E))
    (speed : b*(E*E) ≤ b*(4*a*(8*L*r)) + 4*(E*E))
    (hm : 0<m) (dvd : m ∣ L) (pd : d=p+m) (hp : 0<p)
    (le : b*(2*a*(2*m)) ≤ b*(p*E) + 2*a*(2*m)) (ri : p*E ≤ 2*a*(2*m)) :
    Good a b (4*L*k) (8*L*r) := by
  obtain ⟨l,hl⟩ := dvd
  have hj : 8*L*r = 2*m*(4*l*r) := by rw [hl]; products
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0<8) hL) hr
  have hv : 0<4*l*r := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at hj
    omega
  have hh : (2*p+2*m)*(4*L*q*e) = 2*(2*a+E)+2*m*(4*l*r) := by
    rw [pd] at eq
    have c := congrArg (fun x => 8*L*x) eq
    change 8*L*(q*((p+m)*e))=8*L*(k+r) at c
    products
  have hu : 0<2*m := by omega
  obtain ⟨strict,room,sep⟩ := legal hb hp hu hE le ri (v:=4*l*r) (by rw [← hj]; exact near)
  unfold Good
  rw [hs,Nat.add_sub_cancel_left]
  refine ⟨pos,?_,speed⟩
  rw [hj]
  exact edge ha hp hu hv hh ⟨2*L*q*e,2*l*r,by products,by products⟩ strict room sep

theorem next_power {z : Nat} (h : 0<z) : ∃ n : Nat, z ≤ 2^n ∧ 2^n ≤ 2*z := by
  refine ⟨z.log2+1,Nat.le_of_lt Nat.lt_log2_self,?_⟩
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))

theorem bracket {a E L W : Nat} (ha : 0<a) (hL : 0<L) (hw : 0<W)
    (wide : 4*a*(8*L)*W ≤ E*E) :
    ∃ q : Nat, 0<q ∧ 4*a*(8*L*q)*W ≤ E*E ∧ E*E ≤ 8*a*(8*L*q)*W := by
  have hp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) ha)
    (Nat.mul_pos (by decide : 0<8) hL)) hw
  obtain ⟨q,lo,hi⟩ : ∃ q, 4*a*(8*L)*W*q ≤ E*E ∧ E*E < 4*a*(8*L)*W*(q+1) :=
    ⟨_,floor_div hp⟩
  have hq : 0<q := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_one] at hi
    omega
  have h := Nat.mul_le_mul_left (4*a*(8*L)*W) (show q+1≤2*q by omega)
  exact ⟨q,hq,by products,by products⟩


theorem size_bound {a E L k q d e r b : Nat}
    (ha : 0<a) (hb : 8≤b) (hs : 4*L*k=2*a+E)
    (he : E ≤ 5*a) (eq : q*(d*e)=k+r)
    (near : b*(4*a*(8*L*r)) + 2*(E*E) ≤ b*(E*E)) :
    4*a ≤ (8*L*q)*(d*e) ∧ (8*L*q)*(d*e) ≤ 32*a := by
  have cap : 4*a*(8*L*r) ≤ E*E := Nat.le_of_mul_le_mul_left
    (by omega : b*(4*a*(8*L*r)) ≤ b*(E*E)) (by omega)
  have j : 8*L*r ≤ 7*a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<4*a)
    have := Nat.mul_le_mul he he
    products
  have c := congrArg (fun x => 8*L*x) eq
  change 8*L*(q*(d*e))=8*L*(k+r) at c
  constructor <;> products


def cost (C : Nat) := 64*(C*C)*(C*C)

theorem scale_bounds {C h t L a Z : Nat} (hh : 1≤h)
    (defZ : Z=C*h) (hl : L≤2*Z*C) (ht : t≤h*h) :
    L*L ≤ cost C*h^3 ∧ 4*a*(8*L)*(Z*Z) ≤ a*(cost C*h^3) ∧
      C*C*t ≤ Z*Z := by
  unfold cost
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  rw [defZ] at *
  refine ⟨?_,?_,?_⟩
  · have h1 := Nat.mul_le_mul hl hl
    have h2 := Nat.mul_le_mul_left (C*C*C*C*h*h) hh
    products
  · have h1 := Nat.mul_le_mul_left (a*(C*h)*(C*h)) hl
    products
  · have := Nat.mul_le_mul_left (C*C) ht
    products

theorem construct_rail {a t b C h : Nat} (hb : 8≤b) (ht : 0<t)
    (hc : 144*b≤C) (hf : fac (2*(16*b)) ≤ C) (sq : t≤h*h)
    (cover : ∀ x : Nat, x ≤ 3*a → Covers x t) : Rail b a (cost C*h^3) := by
  intro ha
  have ha' : 0<a := by omega
  have hh : 1≤h := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z] at sq
    omega
  obtain ⟨Z,defZ⟩ : ∃ Z, Z=C*h := ⟨_,rfl⟩
  have hZ : 0<Z := by rw [defZ]; exact Nat.mul_pos (by omega) hh
  obtain ⟨n,hn,h2⟩ := next_power hZ
  obtain ⟨L,hLdef⟩ : ∃ L, L=2^n*fac (2*(16*b)) := ⟨_,rfl⟩
  have hL : 0<L := by
    rw [hLdef]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (fac_pos _)
  have hl : L≤2*Z*C := by rw [hLdef]; exact Nat.mul_le_mul h2 hf
  obtain ⟨budget,fit,zt⟩ := scale_bounds (a:=a) hh defZ hl sq
  have hz := Nat.le_trans (Nat.mul_le_mul_right t (Nat.mul_le_mul hc hc)) zt
  have hw : b*(t+2) ≤ Z*Z := by
    have j := Nat.mul_le_mul_left b ht
    have k := Nat.mul_le_mul_left (b*t) hb
    products
  refine ⟨L,hL,budget,?_⟩
  intro k hk wide tail
  unfold H at tail
  obtain ⟨E,hs⟩ := Nat.exists_eq_add_of_le hk
  rw [hs,Nat.add_sub_cancel_left] at wide
  have pos := Nat.mul_pos ha' (Nat.lt_of_lt_of_le (Nat.mul_pos hL hL) budget)
  have he : 0<E := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z, Nat.zero_mul] at wide
    omega
  have hE : E ≤ 5*a := by omega
  obtain ⟨q,hq,f₁,f₂⟩ := bracket ha' hL (Nat.mul_pos hZ hZ) (Nat.le_trans fit wide)
  obtain ⟨d,e,r,_,hd,hde,hr,eq,near,speed⟩ := choose_centre ha' hb he hE hL hq hs hw f₁ cover
  obtain ⟨l,u⟩ := size_bound ha' hb hs hE eq near
  obtain ⟨m,p,hm,dvd,pd,hp,le,ri⟩ := choose_side ha' hb ht hn hz hE hd hde f₁ f₂ l u
  exact ⟨r,wire ha' hb he hL hs hr eq near speed hm (by rw [hLdef]; exact dvd) pd hp le ri⟩

theorem cover_to_rail {b : Nat} (hb : 8≤b) (cov : Small Covers) : Small (Rail b) := by
  refine transfer (c:=4) (b:=1) (by decide) rail_mono ?_ cov
  intro n
  obtain ⟨C,hc,hf⟩ : ∃ C, 144*b≤C ∧ fac (2*(16*b)) ≤ C :=
    ⟨144*b+fac (2*(16*b)),by omega,by omega⟩
  refine ⟨cost C+3,?_⟩
  intro t ht cover a ha
  have ht' : 0<t := by omega
  have bound : cost C*t^3 ≤ t^4 := by
    rw [Nat.pow_succ t 3,Nat.mul_comm (t^3)]
    exact Nat.mul_le_mul_right _ (by omega)
  apply rail_mono bound
  apply construct_rail hb ht' hc hf (Nat.le_mul_of_pos_right _ ht')
  intro x hx
  apply cover x
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.le_trans hx (Nat.mul_le_mul (by omega) ha)

end Routes

#print axioms Routes.wire
#print axioms Routes.next_power
#print axioms Routes.bracket
#print axioms Routes.size_bound
#print axioms Routes.scale_bounds
#print axioms Routes.construct_rail
#print axioms Routes.cover_to_rail
