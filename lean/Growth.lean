import ComponentThreshold

/-! Explicit upper bounds for the least forcing cutoff. The final theorem
    expresses convergence to the cubic main term using just natural numbers. -/

namespace SumProduct.Component

private theorem growth_edge {a p t r : Nat} (ha : a ≤ p*t) (hr : p*r < t) :
    Path a (fun _ => True) ((2*p+1)*t+p*r) ((2*p+1)*t+(p+1)*r) := by
  have hstart : (2*p+1)*t = p*t + (p+1)*t := by
    rw [show 2*p+1 = p+(p+1) by omega, Nat.add_mul]
  have hpt : p*(t+r) = p*t+p*r := Nat.mul_add _ _ _
  have hqt : (p+1)*t = p*t+t := by rw [Nat.add_mul, Nat.one_mul]
  have hqr : (p+1)*(t+r) = (p+1)*t+(p+1)*r := Nat.mul_add _ _ _
  have hs : Represents a ((2*p+1)*t+p*r) ((p*(t+r))*((p+1)*t)) :=
    ⟨p*(t+r),(p+1)*t,by omega,by omega,by omega,rfl⟩
  have ht : Represents a ((2*p+1)*t+(p+1)*r) ((p*(t+r))*((p+1)*t)) :=
    ⟨p*t,(p+1)*(t+r),ha,by omega,by omega,by ac_rfl⟩
  exact .step ⟨_,trivial,hs,ht⟩ (.refl _)

/-- Two distinct-factor identities advance the integer parameter from t to t+1. -/
theorem growth_step {a p t : Nat} (ha : a ≤ p*t) (ht : p*(p+1) < t) :
    Path a (fun _ => True) ((2*p+1)*t+p*p) ((2*p+1)*(t+1)+p*p) := by
  have hpp : p*p < t := by rw [Nat.mul_succ] at ht; omega
  have e₁ := growth_edge (r := p) ha hpp
  have e₂ := growth_edge (r := p+1) ha ht
  rw [Nat.mul_comm (p+1) p] at e₁
  have he : (2*p+1)*t+(p+1)*(p+1) = (2*p+1)*(t+1)+p*p := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  rw [← he]
  exact e₁.trans e₂

/-- The least vertex of the true tail component satisfies the parametric
    bound in the paper. h a p = (a+p-1)/p is the ceiling of a/p for p>0. -/
theorem growth_component_bound {a p m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hp : 1 ≤ p) (hh : p*(p+1) < h a p) :
    m ≤ (2*p+1)*h a p+p*p := by
  have travel (n : Nat) :
      Path a (fun _ => True) ((2*p+1)*h a p+p*p) ((2*p+1)*(h a p+n)+p*p) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      have ht : a ≤ p*(h a p+n) :=
        Nat.le_trans (ceil_covers hp) (Nat.mul_le_mul_left p (by omega))
      exact ih.trans (growth_step ht (by omega))
  have scale := Nat.mul_le_mul_right (h a p+H a) (by omega : 1 ≤ 2*p+1)
  simp only [Nat.one_mul] at scale
  have reach := tail_in_K (s := (2*p+1)*(h a p+H a)+p*p) ha (by omega)
  exact hm.2 _ ((travel (H a)).trans reach)

private theorem first_cutoff_eq {a m M : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hf : FirstForcing a M) : M = a*a*(m-a-1) := by
  have forced := component_formula ha hm
  exact Nat.le_antisymm (hf.2 _ ((forced _).mpr (Nat.le_refl _))) ((forced M).mp hf.1)

/-- Every actual least forcing cutoff is at most 2a³ for a ≥ 32. -/
theorem cubic_upper {a M : Nat} (ha : 32 ≤ a) (hf : FirstForcing a M) :
    M ≤ 2*(a*a*a) := by
  obtain ⟨m,hm⟩ := first_exists a
  have hp : 1*(1+1) < h a 1 := by simp [h]; omega
  have hb := growth_component_bound ha hm (p := 1) (by decide) hp
  simp [h] at hb
  calc
    M = a*a*(m-a-1) := first_cutoff_eq ha hm hf
    _ ≤ a*a*(2*a) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(a*a*a) := by ac_rfl

private theorem cubic_lower {a m M : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hf : FirstForcing a M) : a*a*a ≤ M := by
  have any_start {s t : Nat} (hr : Path a (fun _ => True) s t) (ht : 2*a+1 ≤ t) :
      2*a+1 ≤ s := by
    cases hr with
    | refl => exact ht
    | step e _ =>
      obtain ⟨_,_,⟨x,y,hx,hxy,rfl,_⟩,_⟩ := e
      omega
  have hstart : 2*a+1 ≤ m := any_start hm.1 (by unfold H; omega)
  rw [first_cutoff_eq ha hm hf]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Given any positive denominator d, all sufficiently large cutoffs lie
    between a³ and (1+1/d)a³, expressed without real division. -/
theorem eventual_ratio_bounds (d : Nat) (hd : 0 < d) :
    ∃ A, ∀ a, A ≤ a → ∀ M, FirstForcing a M →
      a*a*a ≤ M ∧ d*M ≤ (d+1)*(a*a*a) := by
  let p := 2*d
  let cost := 2*p+p*p
  refine ⟨32 + (p*(p*(p+1))+1) + (p+2*(d*cost)), ?_⟩
  intro a hA M hM
  have ha : 32 ≤ a := by omega
  have hp : 1 ≤ p := by dsimp [p]; omega
  have cover := ceil_covers (a := a) hp
  have hh : p*(p+1) < h a p := by
    apply Decidable.byContradiction
    intro hn
    have cap := Nat.mul_le_mul_left p (by omega : h a p ≤ p*(p+1))
    omega
  have phcap : p*h a p ≤ a+p := by
    have eq := Nat.mod_add_div (a+p-1) p
    unfold h
    omega
  obtain ⟨m,hm⟩ := first_exists a
  have hb := growth_component_bound ha hm hp hh
  have hcoef : (2*p+1)*h a p = 2*(p*h a p)+h a p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [hcoef] at hb
  have hk : m-a-1 ≤ a+h a p+cost := by dsimp [cost]; omega
  have scaled := Nat.mul_le_mul_left d hk
  simp only [Nat.mul_add] at scaled
  have hdh : 2*(d*h a p) ≤ a+p := by
    rw [← Nat.mul_assoc]
    exact phcap
  have budget : p + 2*(d*cost) ≤ a := by omega
  have hk' : d*(m-a-1) ≤ (d+1)*a := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨cubic_lower ha hm hM, ?_⟩
  calc
    d*M = d*(a*a*(m-a-1)) := by rw [first_cutoff_eq ha hm hM]
    _ = (a*a)*(d*(m-a-1)) := by ac_rfl
    _ ≤ (a*a)*((d+1)*a) := Nat.mul_le_mul_left _ hk'
    _ = (d+1)*(a*a*a) := by ac_rfl

end SumProduct.Component

#check @SumProduct.Component.growth_component_bound
#check @SumProduct.Component.cubic_upper
#check @SumProduct.Component.eventual_ratio_bounds
#print axioms SumProduct.Component.growth_step
#print axioms SumProduct.Component.growth_component_bound
#print axioms SumProduct.Component.cubic_upper
#print axioms SumProduct.Component.eventual_ratio_bounds
