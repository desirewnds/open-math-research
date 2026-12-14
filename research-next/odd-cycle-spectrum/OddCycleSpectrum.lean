import Std

/-! The first triangle in the finite sum--product graph. Only Std is imported. -/

namespace OddCycleSpectrum

/-- Both endpoints belong to `[1,N]`; the first is the sum and the second the product
of two distinct natural factors whose smaller member is at least `a`. -/
def Edge (a N s p : Nat) : Prop :=
  (1 ≤ s ∧ s ≤ N) ∧ (1 ≤ p ∧ p ≤ N) ∧
    ∃ x y : Nat, a ≤ x ∧ x < y ∧ x + y = s ∧ x * y = p

def Adj (a N u v : Nat) : Prop := Edge a N u v ∨ Edge a N v u

/-- Each triangle of the undirected graph is recorded in increasing vertex order. -/
def Triangle (a N s b c : Nat) : Prop :=
  s < b ∧ b < c ∧ Adj a N s b ∧ Adj a N b c ∧ Adj a N s c

def bottom (a : Nat) := 4 * (a * a) - a - 1
def middle (a : Nat) := a * (bottom a - a)
def cutoff (a : Nat) := (a * a) * (4 * (a * a) - 2 * a - 2)

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem thrice (x : Int) : 3*x = x+x+x := by omega
private theorem fourTimes (x : Int) : 4*x = x+x+x+x := by omega
private theorem timesTwo (x : Int) : x*2 = x+x := by omega
private theorem timesThree (x : Int) : x*3 = x+x+x := by omega
private theorem timesFour (x : Int) : x*4 = x+x+x+x := by omega

local macro "polynomial" : tactic => `(tactic|
  ((try simp only [twice, thrice, fourTimes, timesTwo, timesThree, timesFour,
      Int.add_mul, Int.mul_add, Int.sub_mul,
      Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, Int.mul_one,
      Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.sub_zero])
    <;> (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])
    <;> omega))

private def Represents (a s p : Int) : Prop :=
  ∃ x y : Int, a ≤ x ∧ x < y ∧ x + y = s ∧ x * y = p

private def low (a : Int) := 4 * (a*a) - a - 1
private def mid (a : Int) := a * (low a - a)
private def top (a : Int) := (a*a) * (4 * (a*a) - 2*a - 2)

private theorem cast_values {a : Nat} (ha : 2 ≤ a) :
    (bottom a : Int) = low a ∧ (middle a : Int) = mid a ∧ (cutoff a : Int) = top a := by
  have sq : 2*a ≤ a*a := Nat.mul_le_mul_right a ha
  have s : (bottom a : Int) = low a := by
    simp only [bottom, low, Int.ofNat_sub (by omega : 1 ≤ 4*(a*a)-a),
      Int.ofNat_sub (by omega : a ≤ 4*(a*a)), Int.ofNat_mul] <;> rfl
  have hb : a ≤ bottom a := by unfold bottom; omega
  refine ⟨s, ?_, ?_⟩
  · simp only [middle, mid, Int.ofNat_mul, Int.ofNat_sub hb, s]
  · simp only [cutoff, top, Int.ofNat_mul, Int.ofNat_sub (by omega : 2 ≤ 4*(a*a)-2*a),
      Int.ofNat_sub (by omega : 2*a ≤ 4*(a*a))] <;> rfl

private theorem represents_cast {a s p : Nat} :
    (∃ x y : Nat, a ≤ x ∧ x < y ∧ x+y = s ∧ x*y = p) ↔ Represents a s p := by
  constructor
  · rintro ⟨x,y,hx,hxy,rfl,rfl⟩
    exact ⟨x,y,by omega,by omega,(Int.ofNat_add _ _).symm,(Int.ofNat_mul _ _).symm⟩
  · rintro ⟨x,y,hx,hxy,hs,hp⟩
    have ex := Int.toNat_of_nonneg (by omega : 0 ≤ x)
    have ey := Int.toNat_of_nonneg (by omega : 0 ≤ y)
    refine ⟨x.toNat,y.toNat,by omega,by omega,?_,?_⟩
    · apply Int.ofNat_inj.mp
      rwa [Int.ofNat_add,ex,ey]
    · apply Int.ofNat_inj.mp
      rwa [Int.ofNat_mul,ex,ey]

private theorem bounds {a s p : Int} (ha : 2 ≤ a) (e : Represents a s p) :
    2*a+1 ≤ s ∧ s < p ∧ a*(s-a) ≤ p ∧ 4*p < s*s := by
  obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := e
  have nonneg := Int.mul_nonneg (by omega : 0 ≤ x-a) (by omega : 0 ≤ y-a)
  have gap := Int.mul_nonneg (by omega : 0 ≤ x-2) (by omega : 0 ≤ y-1)
  have positive := Int.mul_pos (by omega : 0 < y-x) (by omega : 0 < y-x)
  have h₁ : x*y-a*(x+y-a) = (x-a)*(y-a) := by polynomial
  have h₂ : x*y-(x+y) = (x-2)*(y-1)+(y-2) := by polynomial
  have h₃ : (x+y)*(x+y) = 4*(x*y)+(y-x)*(y-x) := by polynomial
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem orient {a N u v : Nat} (ha : 2 ≤ a) (huv : u < v) (e : Adj a N u v) :
    Edge a N u v := by
  rcases e with h | h
  · exact h
  · have wrong := (bounds (by omega : (2:Int) ≤ a) (represents_cast.mp h.2.2)).2.1
    omega

private theorem top_eq (a : Int) : top a = a*(mid a-a) := by
  unfold top mid low
  polynomial

private theorem barriers {a s b c : Int} (ha : 2 ≤ a) (sb : Represents a s b)
    (bc : Represents a b c) (sc : Represents a s c) :
    low a ≤ s ∧ mid a ≤ b ∧ top a ≤ c ∧
      (c ≤ top a → s = low a ∧ b = mid a ∧ c = top a) := by
  have h₁ := bounds ha sb
  have h₂ := bounds ha bc
  have h₃ := bounds ha sc
  have minB := h₁.2.2.1
  have minC := h₂.2.2.1
  have cap := h₃.2.2.2
  have scaled := Int.mul_le_mul_of_nonneg_left
    (by omega : a*(s-a)-a ≤ b-a) (by omega : 0 ≤ a)
  have reduce : a*(a*(s-a)-a) = (a*a)*(s-a-1) := by polynomial
  rw [reduce] at scaled
  have small : low a ≤ s := by
    apply Decidable.byContradiction
    intro missing
    have nonneg := Int.mul_nonneg (by omega : 0 ≤ s-a-2)
      (by unfold low at missing; omega : 0 ≤ 4*(a*a)-a-2-s)
    have err := Int.mul_nonneg (by omega : 0 ≤ a-2) (by omega : 0 ≤ 3*a+2)
    have identity : 4*((a*a)*(s-a-1))-s*s =
        (s-a-2)*(4*(a*a)-a-2-s)+(a-2)*(3*a+2) := by polynomial
    omega
  have sbound := Int.mul_le_mul_of_nonneg_left
    (by omega : low a-a ≤ s-a) (by omega : 0 ≤ a)
  have mb : mid a ≤ b := by unfold mid; omega
  have bbound := Int.mul_le_mul_of_nonneg_left
    (by omega : mid a-a ≤ b-a) (by omega : 0 ≤ a)
  have tc : top a ≤ c := by rw [top_eq]; omega
  refine ⟨small,mb,tc,?_⟩
  intro endpoint
  have eb : b = mid a := by
    apply Decidable.byContradiction
    intro neq
    have more := Int.mul_lt_mul_of_pos_left
      (by omega : mid a-a < b-a) (by omega : 0 < a)
    rw [top_eq] at endpoint
    omega
  have es : s = low a := by
    apply Decidable.byContradiction
    intro neq
    have more := Int.mul_lt_mul_of_pos_left
      (by omega : low a-a < s-a) (by omega : 0 < a)
    unfold mid at eb
    omega
  exact ⟨es,eb,by omega⟩

private theorem witnesses {a : Int} (ha : 2 ≤ a) :
    Represents a (low a) (mid a) ∧ Represents a (mid a) (top a) ∧
    Represents a (low a) (top a) := by
  have sq := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a)
  have lowLarge : 2*a < low a := by unfold low; omega
  have first : Represents a (low a) (mid a) :=
    ⟨a,low a-a,by omega,by omega,by omega,rfl⟩
  have midLarge := (bounds ha first).2.1
  refine ⟨first, ⟨a,mid a-a,by omega,by omega,by omega,(top_eq a).symm⟩, ?_⟩
  refine ⟨2*(a*a)-a-1,2*(a*a),by omega,by omega,?_,?_⟩
  · unfold low; omega
  · unfold top; polynomial

/-- Every sorted triangle obeys all three coordinate bounds. -/
theorem triangle_bounds {a N s b c : Nat} (ha : 2 ≤ a) (h : Triangle a N s b c) :
    bottom a ≤ s ∧ middle a ≤ b ∧ cutoff a ≤ c ∧ c ≤ N := by
  obtain ⟨hs,hb,sb,bc,sc⟩ := h
  have e₁ := orient ha hs sb
  have e₂ := orient ha hb bc
  have e₃ := orient ha (by omega : s<c) sc
  obtain ⟨lo,mi,hi,_⟩ := barriers (by omega : (2:Int) ≤ a)
    (represents_cast.mp e₁.2.2) (represents_cast.mp e₂.2.2) (represents_cast.mp e₃.2.2)
  obtain ⟨hs₀,hb₀,hc₀⟩ := cast_values ha
  exact ⟨by omega,by omega,by omega,e₂.2.1.2⟩

/-- The three explicit factorizations produce a triangle at and above the cutoff. -/
theorem explicit_triangle {a N : Nat} (ha : 2 ≤ a) (hN : cutoff a ≤ N) :
    Triangle a N (bottom a) (middle a) (cutoff a) := by
  obtain ⟨hs₀,hb₀,hc₀⟩ := cast_values ha
  obtain ⟨sb,bc,sc⟩ := witnesses (by omega : (2:Int) ≤ a)
  have b₁ := bounds (by omega : (2:Int) ≤ a) sb
  have b₂ := bounds (by omega : (2:Int) ≤ a) bc
  rw [← hs₀,← hb₀] at sb
  rw [← hb₀,← hc₀] at bc
  rw [← hs₀,← hc₀] at sc
  have sm : 1 ≤ bottom a ∧ bottom a ≤ N := by constructor <;> omega
  have bm : 1 ≤ middle a ∧ middle a ≤ N := by constructor <;> omega
  have cm : 1 ≤ cutoff a ∧ cutoff a ≤ N := by constructor <;> omega
  exact ⟨by omega,by omega,Or.inl ⟨sm,bm,represents_cast.mpr sb⟩,
    Or.inl ⟨bm,cm,represents_cast.mpr bc⟩,Or.inl ⟨sm,cm,represents_cast.mpr sc⟩⟩

/-- The exact threshold for the existence of an undirected triangle, for all cutoffs. -/
theorem first_triangle_iff {a N : Nat} (ha : 2 ≤ a) :
    (∃ s b c, Triangle a N s b c) ↔ cutoff a ≤ N := by
  constructor
  · rintro ⟨s,b,c,h⟩
    obtain ⟨_,_,hc,hN⟩ := triangle_bounds ha h
    exact Nat.le_trans hc hN
  · intro h
    exact ⟨_,_,_,explicit_triangle ha h⟩

/-- At the first cutoff a sorted triple is a triangle if and only if it is the stated one. -/
theorem unique_first_triangle {a s b c : Nat} (ha : 2 ≤ a) :
    Triangle a (cutoff a) s b c ↔ s = bottom a ∧ b = middle a ∧ c = cutoff a := by
  constructor
  · rintro ⟨hs,hb,sb,bc,sc⟩
    have e₁ := orient ha hs sb
    have e₂ := orient ha hb bc
    have e₃ := orient ha (by omega : s<c) sc
    have last := (barriers (by omega : (2:Int) ≤ a)
      (represents_cast.mp e₁.2.2) (represents_cast.mp e₂.2.2) (represents_cast.mp e₃.2.2)).2.2.2
    obtain ⟨hs₀,hb₀,hc₀⟩ := cast_values ha
    have hc := e₂.2.1.2
    obtain ⟨es,eb,ec⟩ := last (by omega)
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact explicit_triangle ha (Nat.le_refl _)

/-- A three-cycle with arbitrary vertex names and all three undirected edges. -/
def ThreeCycle (a N x y z : Nat) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ Adj a N x y ∧ Adj a N y z ∧ Adj a N z x

private theorem adj_symm {a N x y : Nat} (e : Adj a N x y) : Adj a N y x :=
  e.elim Or.inr Or.inl

private theorem sort_cycle {a N x y z : Nat} (h : ThreeCycle a N x y z) :
    ∃ s b c, Triangle a N s b c ∧
      ∀ n, (n = x ∨ n = y ∨ n = z) ↔ (n = s ∨ n = b ∨ n = c) := by
  obtain ⟨hxy,hyz,hzx,xy,yz,zx⟩ := h
  by_cases left : x < y
  · by_cases right : y < z
    · exact ⟨x,y,z,⟨left,right,xy,yz,adj_symm zx⟩,fun _ => Iff.rfl⟩
    · by_cases inner : x < z
      · exact ⟨x,z,y,⟨inner,by omega,adj_symm zx,adj_symm yz,xy⟩,by intro n; omega⟩
      · exact ⟨z,x,y,⟨by omega,left,zx,xy,adj_symm yz⟩,by intro n; omega⟩
  · by_cases right : x < z
    · exact ⟨y,x,z,⟨by omega,right,adj_symm xy,adj_symm zx,yz⟩,by intro n; omega⟩
    · by_cases inner : y < z
      · exact ⟨y,z,x,⟨inner,by omega,yz,zx,adj_symm xy⟩,by intro n; omega⟩
      · exact ⟨z,y,x,⟨by omega,by omega,adj_symm yz,adj_symm xy,zx⟩,by intro n; omega⟩

/-- The threshold with no ordering imposed on the vertices in the graph predicate. -/
theorem three_cycle_iff {a N : Nat} (ha : 2 ≤ a) :
    (∃ x y z, ThreeCycle a N x y z) ↔ cutoff a ≤ N := by
  constructor
  · rintro ⟨x,y,z,h⟩
    obtain ⟨s,b,c,sorted,_⟩ := sort_cycle h
    exact (first_triangle_iff ha).mp ⟨s,b,c,sorted⟩
  · intro hN
    obtain ⟨hs,hb,sb,bc,sc⟩ := explicit_triangle ha hN
    exact ⟨bottom a,middle a,cutoff a,by omega,by omega,by omega,sb,bc,adj_symm sc⟩

/-- Every three-cycle at the first cutoff has precisely this unordered vertex set. -/
theorem three_cycle_vertices {a x y z : Nat} (ha : 2 ≤ a) (h : ThreeCycle a (cutoff a) x y z)
    (n : Nat) : (n = x ∨ n = y ∨ n = z) ↔
      (n = bottom a ∨ n = middle a ∨ n = cutoff a) := by
  obtain ⟨s,b,c,sorted,vertices⟩ := sort_cycle h
  obtain ⟨rfl,rfl,rfl⟩ := (unique_first_triangle ha).mp sorted
  exact vertices n

#print axioms triangle_bounds
#print axioms explicit_triangle
#print axioms first_triangle_iff
#print axioms unique_first_triangle
#print axioms three_cycle_iff
#print axioms three_cycle_vertices

end OddCycleSpectrum
