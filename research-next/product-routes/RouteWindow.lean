import RouteLift
namespace Routes

/-- An integer-only version of the fixed divisor interval
   [u sqrt(x)/w, v sqrt(x)/w]. The first disjunct handles bounded x. -/
def Window (u v w x t : Nat) : Prop :=
  x ≤ t ∨ ∃ d e : Nat, 0 < d ∧ 0 < e ∧
    u*u*x ≤ (w*d)*(w*d) ∧ (w*d)*(w*d) ≤ v*v*x ∧ d*e ≤ x ∧ x ≤ d*e+t

theorem window_mono {u v w x s t : Nat} (h : s ≤ t) (hs : Window u v w x s) :
    Window u v w x t := by
  rcases hs with h'|⟨d,e,hd,he,l,r,p,q⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨d,e,hd,he,l,r,p,by omega⟩

theorem rescale {t x L U : Nat} (hL : 0<L)
    (cost : 2*(L*(t+1)) ≤ U) (hx : U<x) (cov : ∀ y, y≤x → Covers y t) :
    ∃ d e, 0<d ∧ d≤e ∧ e≤d*t ∧ L*(d*e) ≤ x ∧ x ≤ 2*(L*(d*e)) ∧
      x ≤ L*(d*e)+U := by
  have lt := Nat.le_mul_of_pos_right L (show 0<t+1 by omega)
  obtain ⟨y,lo,hi⟩ : ∃ y, L*y ≤ x ∧ x < L*(y+1) := ⟨_,floor_div (by omega)⟩
  have h : 1≤y := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_one] at hi
    omega
  have hy : y≤x := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<L)) lo
  obtain ⟨d,e,hd,ord,he,l,r⟩ := cov y hy h
  have l' := Nat.mul_le_mul_left L l
  have hgap : x ≤ L*(d*e)+L*(t+1) := by
    have := Nat.mul_le_mul_left L r
    products
  exact ⟨d,e,hd,ord,he,by omega,by omega,by omega⟩

theorem divisor_range {t x L d e R A N : Nat}
    (hL : A*A≤L) (hl : 8*L*t≤N*N)
    (hd : d≤e) (he : e≤d*t) (lo : L*(d*e) ≤ x) (hi : x ≤ 2*(L*(d*e)))
    (hx : 1≤x) (sl : R*R≤x) (su : x<(R+1)*(R+1)) :
    A*d ≤ R ∧ R+1 ≤ N*d := by
  have lower : A*d < R+1 := by
    apply lt_sq
    have h := Nat.mul_le_mul hL (Nat.mul_le_mul_left d hd)
    products
  have hR : 1≤R := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z] at su
    omega
  have upper : R+1 ≤ N*d := by
    apply sq_le
    have k := Nat.mul_le_mul (show R+1≤2*R by omega) (show R+1≤2*R by omega)
    have u := Nat.mul_le_mul_left L (Nat.mul_le_mul_left d he)
    have y := Nat.mul_le_mul_right (d*d) hl
    products
  exact ⟨by omega,upper⟩

theorem shrink {u v w R D : Nat} (hu : 1≤u) (uv : u<v) (vw : v≤w) (hR : 4*w ≤ R)
    (h : (4*w)*D ≤ (4*w+1)*(u*(R+1))) : D ≤ v*R := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<4*w)
  have h1 := Nat.mul_le_mul_right R (show u≤w by omega)
  have h2 := Nat.mul_le_mul_left (4*w) (show u≤w by omega)
  have h3 := Nat.mul_le_mul_left w hR
  have h4 := Nat.mul_le_mul_left (4*w*R) (show u+1≤v by omega)
  have h5 := Nat.le_mul_of_pos_right w (show 0<R by omega)
  products


theorem scales {A K F t : Nat} (ht : 1≤t) (f : 1≤F)
    (low : A*A≤K) (big : 8*F≤K) :
    ∃ n L, L=2^n*F ∧ 0<L ∧ A*A≤L ∧ 8*L*t≤2^n*2^n ∧
      2*(L*(t+1)) ≤ 8*K*F*(t*t) ∧ 4 ≤ 8*K*F*(t*t) := by
  have hk : 1≤K := by omega
  obtain ⟨n,lo,hi⟩ := next_power (Nat.mul_pos hk ht)
  have hp := Nat.pow_pos (by decide : 0<2) (n:=n)
  have h1 := Nat.le_mul_of_pos_right (2^n) f
  have h2 := Nat.le_mul_of_pos_right K ht
  refine ⟨n,2^n*F,rfl,Nat.mul_pos hp f,by omega,?_,?_,?_⟩
  · have yu := Nat.mul_le_mul_left (2^n) (Nat.le_trans (Nat.mul_le_mul_right t big) lo)
    products
  · have h := Nat.mul_le_mul_right F (Nat.mul_le_mul hi (show t+1≤2*t by omega))
    rw [Nat.two_mul]
    products
  · have h := Nat.mul_pos (Nat.mul_pos hk f) (Nat.mul_pos ht ht)
    products

def meshSize (w : Nat) := (4*w*w)*(4*w*w)+8*fac (2*(4*w))
def windowCost (w : Nat) := 8*meshSize w*fac (2*(4*w))

theorem place {u v w t x : Nat} (hu : 1≤u) (uv : u<v) (vw : v≤w)
    (ht : 1≤t) (cov : ∀ y, y≤x → Covers y t) : Window u v w x (windowCost w*(t*t)) := by
  by_cases hx : x≤windowCost w*(t*t)
  · exact Or.inl hx
  obtain ⟨n,L,eq,pos,hL,hl,cost,hu'⟩ := scales (A:=4*w*w) (K:=meshSize w) ht
    (fac_pos (2*(4*w))) (by unfold meshSize; omega) (by unfold meshSize; omega)
  change 4≤windowCost w*(t*t) at hu'
  obtain ⟨d,e,hd,ord,he,lo,hi,err⟩ := rescale pos cost
    (by omega : windowCost w*(t*t)<x) cov
  obtain ⟨R,hr,sl,su⟩ := lower_root 2 x (by decide) (by omega)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at sl su
  obtain ⟨low,up⟩ := divisor_range hL hl ord he lo hi (by omega) sl su
  have hR : 4*w ≤ R := by
    have h := Nat.le_mul_of_pos_right (4*w) (show 0<w by omega)
    have := Nat.le_mul_of_pos_right (4*w*w) hd
    omega
  have left : 4*w*(w*d) ≤ u*(R+1) := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (R+1) hu)
  have right : u*(R+1) ≤ 2^n*(2*(4*w)*(w*d)) := by
    have h := Nat.mul_le_mul (show u≤w by omega) up
    have j := Nat.mul_le_mul_left (2^n)
      (Nat.le_mul_of_pos_left (w*d) (show 0<2*(4*w) by omega))
    rw [show w*(2^n*d)=2^n*(w*d) by ac_rfl] at h
    exact Nat.le_trans h j
  obtain ⟨m,hm,dvd,l,r⟩ := divisor_net n (by omega : 0<4*w)
    (Nat.mul_pos (by omega : 0<w) hd) left right
  have sub := shrink hu uv vw hR r
  rw [←eq] at dvd
  obtain ⟨z,hz⟩ := dvd
  have hz' : 0<z := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at hz
    omega
  have final : (m*d)*(z*e) = L*(d*e) := by rw [hz]; ac_rfl
  refine Or.inr ⟨m*d,z*e,Nat.mul_pos hm hd,Nat.mul_pos hz' (by omega),?_,?_,by rwa [final],by rwa [final]⟩
  · have h := Nat.mul_le_mul l l
    have := Nat.mul_le_mul_left (u*u) (Nat.le_of_lt su)
    products
  · have h := Nat.mul_le_mul sub sub
    have := Nat.mul_le_mul_left (v*v) sl
    products

theorem cover_to_window {u v w : Nat} (hu : 1≤u) (uv : u<v) (vw : v≤w)
    (h : Small Covers) : Small (Window u v w) := by
  refine transfer (c:=3) (b:=0) (by decide) window_mono ?_ h
  intro n
  refine ⟨windowCost w+1,?_⟩
  intro t ht all x hx
  have cost : windowCost w*(t*t) ≤ t^3 := by
    rw [Nat.pow_succ t 2,Nat.pow_succ,Nat.pow_one,Nat.mul_comm (t*t)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact window_mono cost (place hu uv vw (by omega) (fun y hy => all y (Nat.le_trans hy hx)))

theorem window_to_cover {u v w : Nat} (hu : 1≤u) (uv : u<v) (vw : v≤w)
    (h : Small (Window u v w)) : Small Covers := by
  refine transfer (c:=2) (b:=0) (by decide) hit_mono ?_ h
  intro n
  refine ⟨w+2,?_⟩
  intro t ht all x hx pos
  rw [Nat.pow_succ,Nat.pow_one]
  have cost := Nat.mul_le_mul_right t (show 2≤t by omega)
  by_cases small : x≤2*t
  · exact ⟨1,1,by decide,by decide,by rw [Nat.one_mul]; omega,by omega,by omega⟩
  rcases all x hx with a|⟨d,e,hd,he,l,r,lo,hi⟩
  · omega
  have wh : 0<w := by omega
  by_cases ord : d≤e
  · refine ⟨d,e,hd,ord,?_,lo,by omega⟩
    apply Nat.le_of_mul_le_mul_left _ hd
    have h1 := Nat.le_mul_of_pos_left x (Nat.mul_pos hu hu)
    have h2 := Nat.mul_le_mul_right (d*d) (Nat.mul_le_mul (show w≤t by omega) (show w≤t by omega))
    products
  · refine ⟨e,d,he,by omega,?_,by rw [Nat.mul_comm]; exact lo,by rw [Nat.mul_comm]; omega⟩
    have hl : d*d ≤ x := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos wh wh)
      have h1 := Nat.mul_le_mul_right x (Nat.mul_le_mul vw vw)
      products
    have wl : d ≤ e*2 := by
      apply Nat.le_of_mul_le_mul_left _ hd
      products
    exact Nat.le_trans wl (Nat.mul_le_mul_left _ (by omega))

end Routes

#print axioms Routes.window_mono
#print axioms Routes.rescale
#print axioms Routes.divisor_range
#print axioms Routes.shrink
#print axioms Routes.scales
#print axioms Routes.place
#print axioms Routes.cover_to_window
#print axioms Routes.window_to_cover
