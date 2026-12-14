import RouteMath
import WindowBarrier
import SecondaryLower

namespace Routes
open SumProduct Component LayerBarrier WindowBarrier

/-- A one-sided product with a bound on the actual factor ratio. -/
def Hit (x t : Nat) : Prop :=
  ∃ d e : Nat, 0 < d ∧ d ≤ e ∧ e ≤ d*t ∧ d*e ≤ x ∧ x ≤ d*e+t

def Covers (x t : Nat) : Prop := 1 ≤ x → Hit x t

/-- Literal integral power form of the target estimate for S(a). -/
def Secondary (a t : Nat) : Prop :=
  32 ≤ a → ∃ M, FirstForcing a M ∧
    (M-a*a*a)*(M-a*a*a) ≤ a^5*t

def Good (a b s j : Nat) : Prop :=
  0 < j ∧ Adj a (fun _ => True) s (s+j) ∧
  b*((s-2*a)*(s-2*a)) ≤ b*(4*a*j)+4*((s-2*a)*(s-2*a))

/-- A whole progression of starts with a high-quality step back to the
    progression until the tail is reached. The step size may depend on the start. -/
def Rail (b a t : Nat) : Prop :=
  32 ≤ a → ∃ L : Nat, 0<L ∧ L*L ≤ t ∧
    ∀ k : Nat, 2*a ≤ 4*L*k → a*t ≤ (4*L*k-2*a)*(4*L*k-2*a) →
      4*L*k < H a → ∃ r : Nat, Good a b (4*L*k) (8*L*r)

inductive Run (a b L : Nat) : Nat → Prop
  | done (k) (finish : H a ≤ 4*L*k) : Run a b L k
  | next (k r) (before : 4*L*k < H a) (move : Good a b (4*L*k) (8*L*r))
      (rest : Run a b L (k+2*r)) : Run a b L k

def Escape (b a t : Nat) : Prop :=
  32 ≤ a → ∃ L k : Nat, 0<L ∧ L*L≤t ∧ 2*a ≤ 4*L*k ∧
    (4*L*k-2*a)*(4*L*k-2*a) ≤ a*t ∧ Run a b L k

theorem hit_mono {x s t : Nat} (h : s ≤ t) (hs : Covers x s) : Covers x t := by
  intro hx
  obtain ⟨d,e,hd,hle,he,lo,hi⟩ := hs hx
  exact ⟨d,e,hd,hle,Nat.le_trans he (Nat.mul_le_mul_left d h),lo,by omega⟩

theorem rail_mono {a b s t : Nat} (h : s ≤ t) (hs : Rail b a s) : Rail b a t := by
  intro ha
  obtain ⟨L,hl,hc,hstep⟩ := hs ha
  exact ⟨L,hl,Nat.le_trans hc h, fun k hk hw => hstep k hk
    (Nat.le_trans (Nat.mul_le_mul_left _ h) hw)⟩

theorem escape_mono {a b s t : Nat} (h : s ≤ t) (hs : Escape b a s) : Escape b a t := by
  intro ha
  obtain ⟨L,k,hl,hm,hk,hw,path⟩ := hs ha
  exact ⟨L,k,hl,Nat.le_trans hm h,hk,Nat.le_trans hw (Nat.mul_le_mul_left _ h),path⟩

theorem secondary_mono {a s t : Nat} (h : s ≤ t) (hs : Secondary a s) : Secondary a t := by
  intro ha
  obtain ⟨M,hM,hw⟩ := hs ha
  exact ⟨M,hM,Nat.le_trans hw (Nat.mul_le_mul_left _ h)⟩

/-- A sufficient condition written in terms of the two sides of a rectangle.
    In particular the order of the inner factors is strict. -/
theorem legal {a b E p u v : Nat} (hb : 8≤b)
    (hp : 0<p) (hu : 0<u) (hE : 0<E)
    (left : b*(2*a*u) ≤ b*(p*E) + 2*a*u) (right : p*E ≤ 2*a*u)
    (near : b*(4*a*(u*v))+2*(E*E) ≤ b*(E*E)) :
    2*(p*v) < E ∧ (2*p+u)*a + p*(p*v) ≤ p*(2*a+E) ∧
       2*p*(p*v)+2*u*(p*v) < u*(2*a+E) := by
  have hspeed : b*(2*p*v)+2*E ≤ b*E := by
    apply Nat.le_of_mul_le_mul_left _ hE
    have h := Nat.mul_le_mul_left (2*b*v) right
    products
  have hstrict : 2*(p*v) < E := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    products
  have coarse : a*u ≤ p*E := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b)
    have h := Nat.mul_le_mul_right (a*u) hb
    products
  have room : (2*p+u)*a + p*(p*v) ≤ p*(2*a+E) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*b)
    have hh := Nat.mul_le_mul_left p hspeed
    products
  refine ⟨hstrict,room,?_⟩
  have x := Nat.mul_lt_mul_of_pos_left hstrict hp
  have y := Nat.mul_lt_mul_of_pos_left hstrict hu
  products

theorem edge {a E p u v f : Nat} (ha : 0<a) (hp : 0<p) (hu : 0<u) (hv : 0<v)
    (prod : (2*p+u)*f = 2*(2*a+E)+u*v)
    (even : ∃ w z, f=2*w ∧ v=2*z)
    (hs : 2*(p*v) < E)
    (room : (2*p+u)*a + p*(p*v) ≤ p*(2*a+E))
    (sep : 2*p*(p*v)+2*u*(p*v) < u*(2*a+E)) :
    Adj a (fun _ => True) (2*a+E) (2*a+E+u*v) := by
  have hfv : v < f := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*p+u)
    products
  obtain ⟨w,z,hw,hz⟩ := even
  let t := w-z
  have ht : f=2*t+v := by unfold t; omega
  have sum : 2*a+E = 2*p*t+u*t+p*v := by rw [ht] at prod; products
  have cut : a ≤ p*t := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*p+u)
    rw [sum] at room
    products
  have order : p*v < u*t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*p+u)
    rw [sum] at sep
    products
  have r : Rectangle a (2*a+E) (2*a+E+u*v)
      ((t*p)*((t+v)*(p+u))) t p v u := by
    refine ⟨by omega,hp,hv,hu,by rwa [Nat.mul_comm],?_,?_,?_,?_,rfl⟩
    · products
    · have hpos := Nat.mul_pos hp hv
      products
    · products
    · products
  exact ⟨_,trivial,r.represents⟩

theorem strict_envelope {a s j : Nat} (ha : 1≤a) (hj : 0<j)
    (adj : Adj a (fun _ => True) s (s+j)) :
    4*a*j < (s-2*a)*(s-2*a) := by
  obtain ⟨n,_,hs,ht⟩ := adj
  obtain ⟨p,t,u,v,r⟩ := rectangle_of_representations ha (by omega : s<s+j) hs ht
  obtain ⟨sum,sz,_⟩ := r.equations
  have h1 := r.cutoff
  have order : t*u < p*v := by
    have := r.inner_order
    products
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt order)
  have pos := Nat.mul_pos (by omega : 0<d) (by omega : 0<d)
  have strict : 4*((p*v)*(t*u)) < (p*v+t*u)*(p*v+t*u) := by
    rw [eq]
    products
  have lower : p*v+t*u ≤ s-2*a := by omega
  have cut := Nat.mul_le_mul_right (u*v) h1
  rw [show j=u*v by omega]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul lower lower)
  products

end Routes

#print axioms Routes.hit_mono
#print axioms Routes.rail_mono
#print axioms Routes.escape_mono
#print axioms Routes.secondary_mono
#print axioms Routes.legal
#print axioms Routes.edge
#print axioms Routes.strict_envelope
