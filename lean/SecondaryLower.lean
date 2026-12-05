import ComponentThreshold

/-! The square-root secondary lower bound in its integer, division-free form. -/

namespace SumProduct.SecondaryLower

open Component

private theorem strict_four_product {i j : Nat} (hij : i < j) :
    4*(i*j) < (i+j)*(i+j) := by
  let r := j-i
  have hr : i+r = j := by dsimp [r]; omega
  have hpos : 0 < r := by dsimp [r]; omega
  have hpos₂ := Nat.mul_pos hpos hpos
  calc
    4*(i*j) < 4*(i*j)+r*r := by omega
    _ = (i+j)*(i+j) := by
      rw [← hr]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm r i]
      omega

/-- An admissible pair with sum in the initial range has product strictly below
    the smallest possible product at the next sum. -/
theorem initial_product_cap {a d s v : Nat} (hd : d*d ≤ 4*a) (hs : s ≤ 2*a+d)
    (h : Represents a s v) : v < a*(s-a+1) := by
  obtain ⟨x,y,hx,hxy,hsum,hprod⟩ := h
  let i := x-a
  let j := y-a
  have ex : x=a+i := by dsimp [i]; omega
  have ey : y=a+j := by dsimp [j]; omega
  have hi : i+j ≤ d := by omega
  have hgap := strict_four_product (by omega : i < j)
  have hsquare := Nat.mul_le_mul hi hi
  have hsmall : i*j < a := by omega
  have es : s-a = a+i+j := by omega
  have ev : v = a*(s-a)+i*j := by
    rw [hprod,es]
    conv => lhs; rw [ex,ey]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm i a]
    omega
  rw [ev,Nat.mul_succ]
  omega

/-- Distinct sums cannot share a product when either sum falls in the initial
    interval. The bound must be applied to the smaller of the two sums. -/
theorem initial_isolated {a d s t v : Nat} (hd : d*d ≤ 4*a) (hs : s ≤ 2*a+d)
    (rs : Represents a s v) (rt : Represents a t v) : s=t := by
  have no_larger {i j : Nat} (hi : i ≤ 2*a+d) (hij : i < j)
      (ri : Represents a i v) (rj : Represents a j v) : False := by
    have hfloor : a ≤ i := by obtain ⟨x,y,hx,_,rfl,_⟩ := ri; omega
    have hcap := initial_product_cap hd hi ri
    have hmin := min_product rj
    have hmono := Nat.mul_le_mul_left a (by omega : i-a+1 ≤ j-a)
    omega
  by_cases hst : s < t
  · exact (no_larger hs hst rs rt).elim
  by_cases hts : t < s
  · exact (no_larger (by omega) hts rt rs).elim
  omega

theorem initial_path_fixed {a d s t : Nat} {allow : Nat → Prop}
    (hd : d*d ≤ 4*a) (h : Path a allow s t) (hs : s ≤ 2*a+d) : s=t := by
  induction h with
  | refl => rfl
  | step e _ ih =>
    obtain ⟨_,_,rs,rt⟩ := e
    have he := initial_isolated hd hs rs rt
    exact he.trans (ih (he ▸ hs))

theorem component_sum_gt {a d s : Nat} (hdpos : 1 ≤ d) (hd : d*d ≤ 4*a)
    (hK : K a s) : 2*a+d < s := by
  apply Decidable.byContradiction
  intro hno
  have he := initial_path_fixed hd hK (by omega)
  change s = H a at he
  have hle : d ≤ d*d := by simpa using Nat.mul_le_mul_right d hdpos
  unfold H at he
  omega

/-- Every forcing cutoff meets the integer form of the secondary lower bound. -/
theorem forcing_lower {a d N : Nat} (ha : 32 ≤ a) (hdpos : 1 ≤ d)
    (hd : d*d ≤ 4*a) (hN : Forces a N) : a*a*(a+d) ≤ N := by
  obtain ⟨m,hm,form⟩ := exact_threshold ha
  have hsum := component_sum_gt hdpos hd hm.1
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : a+d ≤ m-a-1)) ((form N).mp hN)

theorem first_forcing_lower {a d M : Nat} (ha : 32 ≤ a) (hdpos : 1 ≤ d)
    (hd : d*d ≤ 4*a) (hM : FirstForcing a M) : a*a*(a+d) ≤ M :=
  forcing_lower ha hdpos hd hM.1

end SumProduct.SecondaryLower

#check @SumProduct.SecondaryLower.initial_isolated
#check @SumProduct.SecondaryLower.component_sum_gt
#check @SumProduct.SecondaryLower.forcing_lower
#check @SumProduct.SecondaryLower.first_forcing_lower
#print axioms SumProduct.SecondaryLower.initial_product_cap
#print axioms SumProduct.SecondaryLower.initial_isolated
#print axioms SumProduct.SecondaryLower.initial_path_fixed
#print axioms SumProduct.SecondaryLower.component_sum_gt
#print axioms SumProduct.SecondaryLower.forcing_lower
#print axioms SumProduct.SecondaryLower.first_forcing_lower
