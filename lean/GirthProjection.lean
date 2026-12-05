import PathDistance

/-! Alternation in the finite sum-product graph and its double-exponential
growth bound after projection to equal-product factorizations. -/
namespace SumProduct.GirthProjection
open SumProduct.Component

/-- A sum-product edge with both endpoints in the finite interval. -/
def Link (a N s t : Nat) : Prop :=
  s ≤ N ∧ t ≤ N ∧ (Represents a s t ∨ Represents a t s)

/-- Every edge along this counted walk changes the specified colour. -/
inductive ProperWalk (a N : Nat) (c : Nat → Bool) : Nat → Nat → Nat → Prop where
  | refl (s) : ProperWalk a N c 0 s s
  | step {n s t w} : c s ≠ c t → Link a N s t →
      ProperWalk a N c n t w → ProperWalk a N c (n+1) s w

private theorem cap {a s P : Nat} (rep : Represents a s P) : 4*P ≤ s*s := by
  obtain ⟨x,y,_,hxy,rfl,rfl⟩ := rep
  let d := y-x
  have hy : x+d=y := by dsimp [d]; omega
  rw [← hy]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm d x]
  omega

private theorem product_floor {a s P : Nat} (rep : Represents a s P) : a*(a+1) ≤ P := by
  obtain ⟨x,y,hx,hxy,_,rfl⟩ := rep
  exact Nat.mul_le_mul hx (by omega)

private theorem no_switch {a N s P : Nat} (ha : 32 ≤ a) (inK : K a s)
    (rs : Represents a s P) (hPN : P ≤ N)
    (hc : cutColour a N (K a) s ≠ cutColour a N (K a) P) : ¬ Active a N P := by
  classical
  intro active
  have hs : Active a N s := ⟨P,rs,hPN⟩
  have hfloor := product_floor rs
  have hbound := Nat.mul_le_mul_left a (by omega : 7 ≤ a+1)
  have hpK : K a P := tail_in_K ha (by unfold H; omega)
  simp [cutColour,hs,active,inK,hpK] at hc

/-- Along an actual properly coloured walk in the finite graph, each projected
step consumes two edges until the first sum at or above B. The target M can
be any of the terminal products arising in the first threshold window. -/
theorem project {a N M B n s : Nat} (ha : 32 ≤ a)
    (hfloor : B ≤ a*(a+1)) (hcap : (B-1)*(B-1) < 4*M) (hM : B ≤ M)
    (inK : K a s) (walk : ProperWalk a N (cutColour a N (K a)) n s M) :
    ∃ t j, B ≤ t ∧ 2*j ≤ n ∧ PathDistance.Walk a (fun P => P ≤ N) j s t := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hdone : B ≤ s
    · exact ⟨s,0,hdone,by omega,.refl s⟩
    cases walk with
    | refl _ => omega
    | @step n x P _ hc edge rest =>
      obtain ⟨_,hPN,hr | backwards⟩ := edge
      · have notM : P ≠ M := by
          have hs : s ≤ B-1 := by omega
          have h := Nat.le_trans (cap hr) (Nat.mul_le_mul hs hs)
          omega
        have inactive := no_switch ha inK hr hPN hc
        cases rest with
        | refl _ => exact False.elim (notM rfl)
        | @step l _ y _ _ edge2 later =>
          obtain ⟨_,hyN,forwards | hr2⟩ := edge2
          · exact False.elim (inactive ⟨y,forwards,hyN⟩)
          · have ey : Adj a (fun P => P≤N) s y := ⟨P,hPN,hr,hr2⟩
            have hy : K a y := .step ⟨P,trivial,hr2,hr⟩ inK
            obtain ⟨t,j,hB,hj,path⟩ := ih l (by omega) hy later
            exact ⟨t,j+1,hB,by omega,.step ey path⟩
      · have := product_floor backwards
        omega

private theorem one_step {a s t B : Nat} {allow : Nat → Prop} (ha : 1 ≤ a)
    (e : Adj a allow s t) (hs : s ≤ a*B) : t ≤ a*(B*B) := by
  obtain ⟨P,_,rs,rt⟩ := e
  have ht : a*t ≤ 2*P := by
    obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := rt
    have h1 : a*x ≤ x*y := by
      rw [Nat.mul_comm a x]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : a*y ≤ x*y := Nat.mul_le_mul_right _ hx
    rw [Nat.mul_add]
    omega
  have hcap := cap rs
  have hab := Nat.mul_le_mul hs hs
  have hfinal : a*t ≤ a*(a*(B*B)) := by
    calc
      a*t ≤ s*s := by omega
      _ ≤ (a*B)*(a*B) := hab
      _ = a*(a*(B*B)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hfinal ha

/-- Any j equal-product steps, even with reversals and an arbitrary product
cutoff, take a sum at most a*B to a sum at most a*B^(2^j). -/
theorem iterated_scale {a j s t B : Nat} {allow : Nat → Prop} (ha : 1 ≤ a)
    (walk : PathDistance.Walk a allow j s t) (hs : s ≤ a*B) :
    t ≤ a*B^(2^j) := by
  induction walk generalizing B with
  | refl x => simpa using hs
  | @step n x y z edge rest ih =>
    have h := ih (one_step ha edge hs)
    calc
      z ≤ a*(B*B)^(2^n) := h
      _ = a*(B^2)^(2^n) := by rw [Nat.pow_two]
      _ = a*B^(2*(2^n)) := by rw [Nat.pow_mul]
      _ = a*B^(2^(n+1)) := by rw [Nat.pow_succ 2 n,Nat.mul_comm 2 (2^n)]

private theorem unrestricted {a n s t : Nat} {allow : Nat → Prop}
    (walk : PathDistance.Walk a allow n s t) :
    PathDistance.Walk a (fun _ => True) n s t := by
  induction walk with
  | refl x => exact .refl x
  | step edge _ rest =>
      obtain ⟨P,_,hs,ht⟩ := edge
      exact .step ⟨P,trivial,hs,ht⟩ rest

/-- Split a walk where it first reaches H. Squaring the bound 7a on the
preceding sum bounds the first such sum by 49a. -/
private theorem split_tail {a n s t : Nat} {allow : Nat → Prop} (ha : 32 ≤ a)
    (walk : PathDistance.Walk a allow n s t) (hs : s ≤ a*49) (ht : H a ≤ t) :
    ∃ u i j, H a ≤ u ∧ u ≤ a*49 ∧ i+j=n ∧
      PathDistance.Walk a allow i s u ∧ PathDistance.Walk a allow j u t := by
  induction walk with
  | refl x => exact ⟨x,0,0,ht,hs,rfl,.refl x,.refl x⟩
  | @step n x y z edge rest ih =>
    by_cases hx : H a ≤ x
    · exact ⟨x,0,n+1,hx,hs,by omega,.refl x,.step edge rest⟩
    · have small : x ≤ a*7 := by unfold H at hx; omega
      have hy : y ≤ a*49 := one_step (by omega) edge small
      obtain ⟨u,i,j,hu,hU,hadd,left,right⟩ := ih hy ht
      exact ⟨u,i+1,j,hu,hU,by omega,.step edge left,right⟩

/-- Finite integer form of the two additive lower bounds. L is any lower bound
on the unrestricted distance from m to the tail. The extra j projected steps
must reach B from a sum bounded by 49a. -/
theorem two_ranges {a N R B n m L : Nat} (ha : 32 ≤ a)
    (hfloor : B ≤ a*(a+1)) (hcap : (B-1)*(B-1)<4*R) (hR : B ≤ R)
    (hm : IsFirst a m) (hB : H a ≤ B)
    (distance : ∀ u i, H a ≤ u → PathDistance.Walk a (fun _ => True) i m u → L ≤ i)
    (walk : ProperWalk a N (cutColour a N (K a)) n m R) :
    ∃ j, 2*(L+j) ≤ n ∧ B ≤ a*49^(2^j) := by
  obtain ⟨t,q,hBt,hlen,path⟩ := project ha hfloor hcap hR hm.1 walk
  have hstart := hm.2 (H a) (tail_in_K ha (Nat.le_refl _))
  have hm49 : m ≤ a*49 := by unfold H at hstart; omega
  obtain ⟨u,i,j,hu,hU,hadd,left,right⟩ :=
    split_tail ha path hm49 (Nat.le_trans hB hBt)
  have hLi := distance u i hu (unrestricted left)
  have hg := iterated_scale (by omega : 1 ≤ a) right hU
  exact ⟨j,by omega,Nat.le_trans hBt hg⟩

end SumProduct.GirthProjection

#check @SumProduct.GirthProjection.project
#check @SumProduct.GirthProjection.iterated_scale
#check @SumProduct.GirthProjection.two_ranges
#print axioms SumProduct.GirthProjection.project
#print axioms SumProduct.GirthProjection.iterated_scale
#print axioms SumProduct.GirthProjection.two_ranges
