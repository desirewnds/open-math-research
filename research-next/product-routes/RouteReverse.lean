import RoutePath
namespace Routes
open SumProduct Component WindowBarrier

theorem first_location {a t R m : Nat} (ha : 32≤a) (h : Secondary a t)
    (hm : IsFirst a m) (hr : a*t < (R+1)*(R+1)) : m ≤ 2*a+R+1 := by
  obtain ⟨M,hM,hw⟩ := h ha
  have base := cutoff ha hm
  have eq : M=a*a*(m-a-1) := Nat.le_antisymm (hM.2 _ base.1) (base.2 _ hM.1)
  by_cases hh : m≤2*a+1
  · omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 2*a+1≤m by omega)
  have rem : M-a*a*a=a*a*z := by
    rw [eq,show m-a-1=a+z by omega,Nat.mul_add,Nat.add_sub_cancel_left]
  rw [rem] at hw
  have hz' : z*z ≤ a*t := by
    have a2 := Nat.mul_pos (by omega : 0<a) (by omega : 0<a)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos a2 a2)
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at hw
    products
  have := lt_sq (Nat.lt_of_le_of_lt hz' hr)
  omega

theorem ratio_convert {x n t D : Nat} (tab : InTable (4*D) n) (low : n≤x) (high : x≤n+65*t)
    (large : 4096*t≤x) (size : D*D≤4*(x*t)) : Hit x (4096*t) := by
  obtain ⟨j,k,hj,uj,hk,uk,prod⟩ := tab
  obtain ⟨d,e,hd,ord,ue,p⟩ : ∃ d e, 0<d ∧ d≤e ∧ e≤4*D ∧ n=d*e := by
    by_cases f : j≤k
    · exact ⟨j,k,hj,f,uk,prod⟩
    · exact ⟨k,j,hk,by omega,uj,by rw [prod,Nat.mul_comm]⟩
  rw [p] at low high
  have cost : 128*t≤4096*t := by omega
  refine ⟨d,e,hd,ord,?_,low,by omega⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left d cost)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<e)
  have h := Nat.mul_le_mul ue ue
  have v := Nat.mul_le_mul_right t (show x≤2*(d*e) by omega)
  products

theorem cover_of_threshold {x t : Nat} (ht : 1≤t)
    (hs : ∀ a, a ≤ x → Secondary a t) : Covers x (4096*t) := by
  intro hx
  by_cases small : x≤4096*t
  · exact ⟨1,1,by decide,by decide,by rw [Nat.one_mul]; omega,by omega,by omega⟩
  have hbig := Nat.mul_le_mul (show 4≤x by omega) ht
  obtain ⟨R,hr,lo,hi⟩ := lower_root 2 (x*t) (by decide) (by omega)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at lo hi
  have hR : 64*t≤R := by
    have h : 64*t<R+1 := by
      apply lt_sq
      have := Nat.mul_le_mul_right t (show 4096*t ≤ x by omega)
      products
    omega
  have hrx : 64*R≤x := by
    apply sq_le
    have := Nat.mul_le_mul_left x (show 4096*t ≤ x by omega)
    products
  obtain ⟨a,down,up⟩ : ∃ a, 4*(a+R) ≤ x ∧ x≤4*(a+R)+3 :=
    ⟨x/4-R,by omega,by omega⟩
  obtain ⟨L,left,right⟩ : ∃ L, 2*L+32*t ≤ x ∧ x≤2*L+32*t+1 :=
    ⟨(x-32*t)/2,by omega,by omega⟩
  have ha : 32≤a := by omega
  have sz : (R+2)*(R+2) ≤ 4*(x*t) := by
    have := Nat.mul_le_mul (show R+2≤2*R by omega) (show R+2≤2*R by omega)
    products
  have wt : (R+2)*(R+2) ≤ a*(32*t) := by
    have := Nat.mul_le_mul_right t (show x≤8*a by omega)
    products
  obtain ⟨m,hm⟩ := first_exists a
  have hl := first_location ha (hs a (by omega)) hm
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (show a≤x by omega)) hi)
  obtain ⟨n,tab,low,high⟩ := bounded_window (by omega) hm.1 (L:=L) (by omega)
    (by unfold H; omega) (by omega) wt
  exact ratio_convert tab (by omega) (by omega) (by omega) sz

theorem secondary_to_cover (h : Small Secondary) : Small Covers := by
  refine transfer (c:=2) (b:=0) (by decide) hit_mono ?_ h
  intro n
  refine ⟨4096,?_⟩
  intro t ht all x hx
  have cost : 4096*t≤t^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.mul_le_mul_right _ ht
  exact hit_mono cost (cover_of_threshold (by omega : 1≤t) (fun a ha => all a (Nat.le_trans ha hx)))

end Routes

#print axioms Routes.first_location
#print axioms Routes.ratio_convert
#print axioms Routes.cover_of_threshold
#print axioms Routes.secondary_to_cover
