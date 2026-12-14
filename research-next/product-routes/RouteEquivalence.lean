import RouteWindow
import RouteExponent

namespace Routes

/-- The largest backward distance to a product with a divisor in the
    indicated interval has exponent zero (uniformly over all large x). -/
def DivisorGaps (u v w : Nat) : Prop :=
  ∀ n : Nat, 1≤n → ∃ A : Nat, ∀ x : Nat, A≤x →
    ∃ d e, 0<d ∧ 0<e ∧ u*u*x ≤ (w*d)*(w*d) ∧ (w*d)*(w*d) ≤ v*v*x ∧
      d*e ≤ x ∧ (x-d*e)^n ≤ x

/-- The analogous statement for a fixed set of products, independent of x. -/
def ProductGaps (b : Nat) : Prop :=
  ∀ n : Nat, 1≤n → ∃ A : Nat, ∀ x : Nat, A≤x →
    ∃ d e, 0<d ∧ d≤e ∧ b*e ≤ (b+1)*d ∧ d*e≤x ∧ (x-d*e)^n ≤ x

theorem fixed_iff {u v w : Nat} : DivisorGaps u v w ↔ Small (Window u v w) := by
  constructor
  · intro h
    apply pointwise_small (P:=Window u v w) window_mono (fun x => ⟨x,Or.inl (Nat.le_refl _)⟩)
    intro n hn
    obtain ⟨A,hA⟩ := h n hn
    refine ⟨A,?_⟩
    intro x hx
    obtain ⟨d,e,hd,he,l,r,lo,hi⟩ := hA x hx
    exact ⟨x-d*e,hi,Or.inr ⟨d,e,hd,he,l,r,lo,by omega⟩⟩
  · intro h n hn
    obtain ⟨A,hA⟩ := small_pointwise h (n+1) (by omega)
    refine ⟨A+2,?_⟩
    intro x hx
    obtain ⟨t,ht,hw⟩ := hA x (by omega)
    rcases hw with u'|⟨d,e,hd,he,l,r,lo,hi⟩
    · have h1 := Nat.pow_le_pow_right (show 0<t by omega) (show 2≤n+1 by omega)
      have h2 := Nat.mul_le_mul_left t (show 2≤t by omega)
      rw [Nat.pow_succ t 1,Nat.pow_one] at h1
      omega
    refine ⟨d,e,hd,he,l,r,lo,?_⟩
    by_cases eq : t=0
    · rw [show x-d*e=0 by omega,Nat.zero_pow (by omega)]
      omega
    exact Nat.le_trans (Nat.pow_le_pow_left (show x-d*e≤t by omega) n)
      (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<t) (by omega : n≤n+1)) ht)

theorem close_ratio {b d e x t : Nat} (hb : 1≤b) (hd : 0<d)
    (low : (2*b+1)*(2*b+1)*x ≤ ((2*b+2)*d)*((2*b+2)*d))
    (high : ((2*b+2)*d)*((2*b+2)*d) ≤ (2*b+2)*(2*b+2)*x)
    (lo : d*e≤x) (hi : x≤d*e+t) (size : (b+1)*t≤x) :
    b*e≤(b+1)*d ∧ b*d≤(b+1)*e := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hd
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<4*(b+1))
    have l := Nat.mul_le_mul_left (4*(b+1)*b) lo
    products
  · have h : d*d≤x := by
      have hp : 0<2*b+2 := by omega
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
      products
    apply Nat.le_of_mul_le_mul_left _ hd
    have h1 := Nat.mul_le_mul_left b h
    have h2 := Nat.mul_le_mul_left (b+1) hi
    products

theorem narrow_products {b : Nat} (hb : 1≤b) (cov : Small Covers) : ProductGaps b := by
  have hw := cover_to_window (u:=2*b+1) (v:=2*b+2) (w:=2*b+2)
    (by omega) (by omega) (by omega) cov
  intro n hn
  obtain ⟨A,hA⟩ := fixed_iff.mpr hw (n+1) (by omega)
  refine ⟨A+(b+1)*(b+1),?_⟩
  intro x hx
  obtain ⟨d,e,hd,he,l,r,lo,hi⟩ := hA x (by omega)
  obtain ⟨t,eq⟩ : ∃ t, t=x-d*e := ⟨_,rfl⟩
  rw [←eq] at hi
  have size : (b+1)*t ≤ x := by
    by_cases big : b+1≤t
    · have h := Nat.pow_le_pow_right (show 0<t by omega) (show 2≤n+1 by omega)
      rw [Nat.pow_succ t 1,Nat.pow_one] at h
      exact Nat.le_trans (Nat.mul_le_mul_right t big) (Nat.le_trans h hi)
    · have := Nat.mul_le_mul_left (b+1) (show t≤b+1 by omega)
      omega
  obtain ⟨lt,gt⟩ := close_ratio hb hd l r lo (by omega) size
  have h : (x-d*e)^n ≤ x := by
    rw [←eq]
    by_cases z : t=0
    · rw [z,Nat.zero_pow (by omega)]
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<t) (by omega : n≤n+1)) hi
  by_cases ord : d≤e
  · exact ⟨d,e,hd,ord,lt,lo,h⟩
  · exact ⟨e,d,he,by omega,gt,by rwa [Nat.mul_comm],by rwa [Nat.mul_comm e d]⟩

theorem gaps_to_cover {b : Nat} (hb : 1≤b) (g : ProductGaps b) : Small Covers := by
  apply pointwise_small (P:=Covers) hit_mono
  · intro x
    exact ⟨x,fun hx => ⟨1,1,by decide,by decide,by rw [Nat.one_mul]; omega,by omega,by omega⟩⟩
  intro n hn
  obtain ⟨A,hA⟩ := g n hn
  refine ⟨A+2^n,?_⟩
  intro x hx
  obtain ⟨d,e,hd,ord,hb',lo,hi⟩ := hA x (Nat.le_trans (Nat.le_add_right A _) hx)
  have ratio : e ≤ d*2 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have := Nat.mul_le_mul_right d hb
    products
  by_cases le : x-d*e≤2
  · exact ⟨2,Nat.le_trans (Nat.le_add_left _ A) hx,fun _ => ⟨d,e,hd,ord,ratio,lo,by omega⟩⟩
  · exact ⟨x-d*e,hi,fun _ => ⟨d,e,hd,ord,Nat.le_trans ratio
      (Nat.mul_le_mul_left d (by omega)),lo,by omega⟩⟩

theorem threshold_iff_cover : FiveHalves ↔ Small Covers :=
  power_iff.trans ⟨secondary_to_cover, fun h =>
    escape_to_secondary (rail_to_escape (cover_to_rail (b:=8) (by decide) h))⟩

theorem threshold_iff_divisor {u v w : Nat} (hu : 1≤u) (uv : u<v) (vw : v≤w) :
    FiveHalves ↔ DivisorGaps u v w :=
  threshold_iff_cover.trans (Iff.trans ⟨cover_to_window hu uv vw,window_to_cover hu uv vw⟩
    fixed_iff.symm)

theorem threshold_iff_products {b : Nat} (hb : 1≤b) : FiveHalves ↔ ProductGaps b :=
  threshold_iff_cover.trans ⟨narrow_products hb,gaps_to_cover hb⟩

theorem threshold_iff_rail {b : Nat} (hb : 8≤b) : FiveHalves ↔ Small (Rail b) :=
  ⟨fun h => cover_to_rail hb (threshold_iff_cover.mp h),
   fun h => power_iff.mpr (escape_to_secondary (rail_to_escape h))⟩

theorem threshold_iff_escape {b : Nat} (hb : 8≤b) : FiveHalves ↔ Small (Escape b) :=
  ⟨fun h => rail_to_escape ((threshold_iff_rail hb).mp h),
   fun h => power_iff.mpr (escape_to_secondary h)⟩

end Routes

#print axioms Routes.fixed_iff
#print axioms Routes.close_ratio
#print axioms Routes.narrow_products
#print axioms Routes.gaps_to_cover
#print axioms Routes.threshold_iff_cover
#print axioms Routes.threshold_iff_divisor
#print axioms Routes.threshold_iff_products
#print axioms Routes.threshold_iff_rail
#print axioms Routes.threshold_iff_escape
