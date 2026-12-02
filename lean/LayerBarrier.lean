import ComponentThreshold

/-! Integer barriers in the equal-product graph and factorization of a crossing. -/

namespace SumProduct.LayerBarrier

open Component

/-- A finite path that starts on or below `L` and ends strictly above it has an
    upward crossing edge, with the same restrictions on the witnessing product. -/
theorem crossing_of_path {a L s t : Nat} {allow : Nat → Prop}
    (path : Path a allow s t) (hs : s ≤ L) (ht : L < t) :
    ∃ i j, i ≤ L ∧ L < j ∧ Adj a allow i j := by
  induction path with
  | refl => omega
  | @step s u t e _ ih =>
    by_cases hu : L < u
    · exact ⟨s,u,hs,hu,e⟩
    · exact ih (by omega) ht

def Crosses (a L : Nat) : Prop :=
  ∃ s t, s ≤ L ∧ L < t ∧ Adj a (fun _ => True) s t

/-- A direct lower bound from an empty cut. The set of sums above `L` is closed
    under common products, and every admissible product lies above `L`. The
    generic lower colouring therefore applies before `a²(L-a)`. -/
theorem forcing_lower_of_empty_cut {a L N : Nat} (_ha : 2 ≤ a) (haL : a ≤ L)
    (hL : L < a*(a+1)) (hwall : ¬ Crosses a L) (hN : Forces a N) :
    a*a*(L-a) ≤ N := by
  apply Decidable.byContradiction
  intro hno
  let side := fun s : Nat => L < s
  have hclosed : Closed a side := by
    intro s t v rs rt
    change (L < s) ↔ (L < t)
    constructor
    · intro hs
      by_cases ht : L < t
      · exact ht
      · exact (hwall ⟨t,s,by omega,hs,v,trivial,rt,rs⟩).elim
    · intro ht
      by_cases hs : L < s
      · exact hs
      · exact (hwall ⟨s,t,by omega,ht,v,trivial,rs,rt⟩).elim
  have hmin (s : Nat) (hs : side s) : a+(L-a)+1 ≤ s := by
    change L < s at hs
    omega
  have hprod {s v : Nat} (hr : Represents a s v) : side v := by
    obtain ⟨x,y,hx,hxy,_,rfl⟩ := hr
    exact Nat.lt_of_lt_of_le hL (Nat.mul_le_mul hx (by omega : a+1 ≤ y))
  obtain ⟨c,hc⟩ := finite_lower (k := L-a) (by omega : N < a*a*(L-a)) hclosed hmin
    (fun hr => hprod hr)
  exact hc (hN c)

theorem component_above {a L s : Nat} (hL : L < H a) (hwall : ¬ Crosses a L)
    (hK : K a s) : L < s := by
  by_cases hs : s ≤ L
  · exact (hwall (crossing_of_path hK hs hL)).elim
  · omega

/-- A cut with no crossing forces the least element of the tail component above
    the cut, and therefore moves every forcing cutoff up by the component formula. -/
theorem forcing_lower {a L N : Nat} (ha : 32 ≤ a) (hL : L < H a)
    (hwall : ¬ Crosses a L) (hN : Forces a N) : a*a*(L-a) ≤ N := by
  obtain ⟨m,hm,form⟩ := exact_threshold ha
  have hgt := component_above hL hwall hm.1
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : L-a ≤ m-a-1)) ((form N).mp hN)

/-- The two original strict factorizations, their common product and minimum
    factor. The positive increments `u,v` correspond to the sides of the rectangle. -/
structure Rectangle (a s S n p t u v : Nat) : Prop where
  p_pos : 0 < p
  t_pos : 0 < t
  u_pos : 0 < u
  v_pos : 0 < v
  cutoff : a ≤ p*t
  inner_order : (p+u)*t < p*(t+v)
  outer_order : p*t < (p+u)*(t+v)
  inner_sum : s = (p+u)*t + p*(t+v)
  outer_sum : S = p*t + (p+u)*(t+v)
  common : n = (p*t)*((p+u)*(t+v))

/-- Every equal-product pair with different sums gives this factorization over
    positive integers. Scale cancellation uses `gcd(ry,xy)=gcd(r,x)*y`. -/
theorem rectangle_of_representations {a s S n : Nat} (ha : 1 ≤ a) (hlt : s < S)
    (hs : Represents a s n) (hS : Represents a S n) :
    ∃ p t u v, Rectangle a s S n p t u v := by
  obtain ⟨x,y,hx,hxy,hsum,hn₁⟩ := hs
  obtain ⟨r,w,hr,hrw,hSum,hn₂⟩ := hS
  have hprod : x*y = r*w := hn₁.symm.trans hn₂
  have hxmin : r < x := by
    by_cases hxr : x ≤ r
    · have h := min_product (a := x) (s := r+w) (v := r*w) ⟨r,w,hxr,hrw,rfl,rfl⟩
      rw [← hprod] at h
      have := Nat.le_of_mul_le_mul_left h (by omega : 0 < x)
      omega
    · omega
  let t := Nat.gcd r x
  have ht : 0 < t := Nat.gcd_pos_of_pos_left x (by omega)
  obtain ⟨p,hp⟩ := Nat.gcd_dvd_left r x
  obtain ⟨q,hq⟩ := Nat.gcd_dvd_right r x
  change r = t*p at hp
  change x = t*q at hq
  have hdiv : r ∣ x*y := by rw [hprod]; exact Nat.dvd_mul_right r w
  have hz₀ := Nat.dvd_gcd (Nat.dvd_mul_right r y) hdiv
  rw [Nat.gcd_mul_right] at hz₀
  change r ∣ t*y at hz₀
  obtain ⟨z,hz₀⟩ := hz₀
  have hy : y = p*z := Nat.eq_of_mul_eq_mul_left ht (by
    calc t*y = r*z := hz₀
         _ = t*(p*z) := by rw [hp,Nat.mul_assoc])
  have hw : w = q*z := by
    apply Eq.symm
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
    calc r*(q*z) = x*y := by rw [hp,hq,hy]; ac_rfl
         _ = r*w := hprod
  have hr' : p*t = r := by rw [hp,Nat.mul_comm p t]
  have hp₀ : 0 < p := by
    by_cases hpz : p=0
    · rw [hpz,Nat.mul_zero] at hp; omega
    · omega
  have hqp : p < q := by
    by_cases h : q ≤ p
    · have := Nat.mul_le_mul_left t h; omega
    · omega
  have htz : t < z := by
    by_cases h : z ≤ t
    · have := Nat.mul_le_mul_left p h; omega
    · omega
  let u := q-p
  let v := z-t
  have hq' : p+u = q := by dsimp [u]; omega
  have hz' : t+v = z := by dsimp [v]; omega
  have hx' : (p+u)*t = x := by rw [hq',Nat.mul_comm q t,← hq]
  have hy' : p*(t+v) = y := by rw [hz',← hy]
  have hw' : (p+u)*(t+v) = w := by rw [hq',hz',← hw]
  exact ⟨p,t,u,v, hp₀,ht,by omega,by omega,by rwa [hr'],by rwa [hx',hy'],
    by rwa [hr',hw'],by rwa [hx',hy'],by rwa [hr',hw'],by rwa [hr',hw']⟩

theorem Rectangle.equations {a s S n p t u v : Nat} (r : Rectangle a s S n p t u v) :
    s = 2*(p*t)+p*v+t*u ∧ S = s+u*v ∧ 2*s+u*v = (2*p+u)*(2*t+v) := by
  rw [r.outer_sum,r.inner_sum]
  simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_comm u t]
  constructor <;> (first | omega | constructor <;> omega)

/-- Conversely the recorded ordered pairs really are admissible representations,
    so this factorization exactly characterizes increasing equal-product edges. -/
theorem Rectangle.represents {a s S n p t u v : Nat} (r : Rectangle a s S n p t u v) :
    Represents a s n ∧ Represents a S n := by
  have hinner : a ≤ (p+u)*t := Nat.le_trans r.cutoff
    (Nat.mul_le_mul_right t (Nat.le_add_right p u))
  refine ⟨⟨(p+u)*t,p*(t+v),hinner,r.inner_order,r.inner_sum,?_⟩,
    ⟨p*t,(p+u)*(t+v),r.cutoff,r.outer_order,r.outer_sum,r.common⟩⟩
  rw [r.common]; ac_rfl

theorem crossing_iff_rectangle {a L : Nat} (ha : 1 ≤ a) : Crosses a L ↔
    ∃ s S n p t u v, s ≤ L ∧ L < S ∧ Rectangle a s S n p t u v := by
  constructor
  · rintro ⟨s,S,hs,hS,n,_,r₁,r₂⟩
    obtain ⟨p,t,u,v,rr⟩ := rectangle_of_representations ha (by omega : s<S) r₁ r₂
    exact ⟨s,S,n,p,t,u,v,hs,hS,rr⟩
  · rintro ⟨s,S,n,_,_,_,_,hs,hS,rr⟩
    exact ⟨s,S,hs,hS,n,trivial,rr.represents⟩

private theorem four_product_le_square (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  have ordered (i j : Nat) (h : i ≤ j) : 4*(i*j) ≤ (i+j)*(i+j) := by
    let b := j-i
    have hb : i+b = j := by dsimp [b]; omega
    rw [← hb]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm b i]
    omega
  cases Nat.le_total x y with
  | inl h => exact ordered x y h
  | inr h => simpa only [Nat.mul_comm y x,Nat.add_comm y x] using ordered y x h

/-- The jump `e=uv` across a cut is bounded using integral AM--GM. -/
theorem Rectangle.jump_bound {a L s S n p t u v : Nat} (r : Rectangle a s S n p t u v)
    (hs : s ≤ L) : 4*a*(u*v) ≤ (L-2*a)*(L-2*a) := by
  have hsum := r.equations.1
  have hmin := r.cutoff
  have hwidth : p*v+t*u ≤ L-2*a := by omega
  calc
    4*a*(u*v) = 4*(a*(u*v)) := by ac_rfl
    _ ≤ 4*((p*t)*(u*v)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hmin)
    _ = 4*((p*v)*(t*u)) := by ac_rfl
    _ ≤ (p*v+t*u)*(p*v+t*u) := four_product_le_square _ _
    _ ≤ (L-2*a)*(L-2*a) := Nat.mul_le_mul hwidth hwidth

theorem crossing_parameters {a L : Nat} (ha : 1 ≤ a) (h : Crosses a L) :
    ∃ s p t u v, 0 < p ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧ a ≤ p*t ∧ s ≤ L ∧ L < s+u*v ∧
      s = 2*(p*t)+p*v+t*u ∧ 2*s+u*v = (2*p+u)*(2*t+v) ∧
      4*a*(u*v) ≤ (L-2*a)*(L-2*a) := by
  obtain ⟨s,S,n,p,t,u,v,hs,hS,r⟩ := (crossing_iff_rectangle ha).mp h
  obtain ⟨he₁,he₂,he₃⟩ := r.equations
  exact ⟨s,p,t,u,v,r.p_pos,r.t_pos,r.u_pos,r.v_pos,r.cutoff,hs,he₂ ▸ hS,
    he₁,he₃,r.jump_bound hs⟩

end SumProduct.LayerBarrier

#check @SumProduct.LayerBarrier.crossing_of_path
#check @SumProduct.LayerBarrier.forcing_lower_of_empty_cut
#check @SumProduct.LayerBarrier.forcing_lower
#check @SumProduct.LayerBarrier.rectangle_of_representations
#check @SumProduct.LayerBarrier.crossing_iff_rectangle
#check @SumProduct.LayerBarrier.crossing_parameters
#print axioms SumProduct.LayerBarrier.crossing_of_path
#print axioms SumProduct.LayerBarrier.forcing_lower_of_empty_cut
#print axioms SumProduct.LayerBarrier.component_above
#print axioms SumProduct.LayerBarrier.forcing_lower
#print axioms SumProduct.LayerBarrier.rectangle_of_representations
#print axioms SumProduct.LayerBarrier.Rectangle.equations
#print axioms SumProduct.LayerBarrier.crossing_iff_rectangle
#print axioms SumProduct.LayerBarrier.Rectangle.jump_bound
#print axioms SumProduct.LayerBarrier.crossing_parameters
