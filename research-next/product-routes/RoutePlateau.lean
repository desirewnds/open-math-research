import RouteLaunch
namespace Routes

/-- An exact initial plateau and the position of its first increase. -/
def Attained (b X g : Nat) : Prop :=
  Prefix b X g ∧ ∃ y z, Consecutive b y z ∧ z≤X ∧ z-y=g

theorem consecutive_mid {b r : Nat} (hb : 1≤b) (hr : b≤r) :
    Balanced b (r*(r+1)) :=
  ⟨r,r+1,by omega,by omega,by products,rfl⟩

theorem square_before {z : Nat} (hz : 2≤z) :
    ∃ r, 1≤r ∧ r*r<z ∧ z≤(r+1)*(r+1) := by
  by_cases small : z≤4
  · exact ⟨1,by decide,by omega,by omega⟩
  obtain ⟨r,hr,lo,hi⟩ := lower_root 2 (z-1) (by decide) (by omega)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at lo hi
  exact ⟨r,by omega,by omega,by omega⟩

theorem prefix_upper {b X g : Nat} (hb : 1≤b) (hg : 2*b≤g+1)
    (hX : X<(g+1)*(g+1)) : Prefix b X g := by
  intro y z adj hz
  obtain ⟨d,e,hd,he,_,eq⟩ := adj.1
  have hy := Nat.mul_pos hd (show 0<e by omega)
  have yz := adj.2.2.1
  obtain ⟨r,hr,l,h⟩ := square_before (show 2≤z by omega)
  have cap := lt_sq (by omega : r*r<(g+1)*(g+1))
  have low := adj.2.2.2 _ (square_member b hr) l
  by_cases early : r<b
  · products
  have mid := consecutive_mid hb (show b≤r by omega)
  by_cases small : z≤r*(r+1)
  · products
  have jump := adj.2.2.2 _ mid (by omega)
  by_cases eqg : r=g
  · rw [←eqg] at hX
    products
  · products

theorem plateau {b X : Nat} (hb : 2≤b) (lo : b*b≤X) (hi : X<(2*b)*(2*b)) :
    Attained b X (2*b-1) := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  have h : r+1=b := by omega
  have adj := thin_gap (b:=b) (by omega : 1≤r) (by omega)
  refine ⟨prefix_upper (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact hi),
    r*r,(r+1)*(r+1),adj,by rwa [h],?_⟩
  products

theorem first_rise {b : Nat} (hb : 1≤b) : Attained b ((2*b)*(2*b)) (2*b) := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show 1≤2*b by omega)
  have h : r+1=2*b := by omega
  refine ⟨prefix_upper hb (by omega) (by products),r*(r+1),(2*b)*(2*b),?_,Nat.le_refl _,?_⟩
  · refine ⟨consecutive_mid hb (by omega),square_member b (by omega),?_,?_⟩
    · rw [←h]; products
    rintro m ⟨d,e,hd,ord,ratio,prod⟩ lt
    have step := Nat.mul_le_mul_left d ord
    have dlt := lt_sq (by omega : d*d<(2*b)*(2*b))
    have cap : e≤d+1 := by
      by_cases bad : d+2≤e
      · have := Nat.mul_le_mul_left b bad
        products
      · omega
    rw [prod]
    exact Nat.mul_le_mul (by omega) (by omega)
  · rw [←h]; products

end Routes

#print axioms Routes.consecutive_mid
#print axioms Routes.square_before
#print axioms Routes.prefix_upper
#print axioms Routes.plateau
#print axioms Routes.first_rise
