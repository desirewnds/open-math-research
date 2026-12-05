import LayerBarrier

/-! Distinct multiplication-table entries forced by separated cuts. -/

namespace SumProduct.WindowBarrier

open Component LayerBarrier

def InTable (b n : Nat) : Prop :=
  ∃ j k, 1 ≤ j ∧ j ≤ b ∧ 1 ≤ k ∧ k ≤ b ∧ n = j*k

/-- A single crossing supplies a multiplication-table entry near `2L`. -/
theorem product_near_cut {a L : Nat} (ha : 1 ≤ a) (hc : Crosses a L) :
    ∃ n e, 0 < e ∧ InTable (2*(L-2*a)) n ∧ n ≤ 2*L+e ∧
      2*L+2 ≤ n+e ∧ 4*a*e ≤ (L-2*a)*(L-2*a) := by
  obtain ⟨s,p,t,u,v,hp,ht,hu,hv,hmin,hlo,hhi,hs,he,hjump⟩ := crossing_parameters ha hc
  have hp' : p ≤ p*v := by simpa using Nat.mul_le_mul_left p hv
  have ht' : t ≤ t*u := by simpa using Nat.mul_le_mul_left t hu
  have hu' : u ≤ t*u := by simpa using Nat.mul_le_mul_right u ht
  have hv' : v ≤ p*v := by simpa using Nat.mul_le_mul_right v hp
  have hw : p*v+t*u ≤ L-2*a := by omega
  refine ⟨(2*p+u)*(2*t+v),u*v,Nat.mul_pos hu hv,
    ⟨2*p+u,2*t+v,by omega,by omega,by omega,by omega,rfl⟩,?_,?_,hjump⟩
  · rw [← he]; omega
  · rw [← he]; omega

/-- Within the range of the chosen cuts, the quadratic bound on the jump is
    exactly strong enough to give the integer upper bound `K`. -/
theorem jump_le {a L D K e : Nat} (ha : 1 ≤ a) (hL : L ≤ 2*a+2*D)
    (hDK : D*D ≤ a*K) (he : 4*a*e ≤ (L-2*a)*(L-2*a)) : e ≤ K := by
  have hwidth : L-2*a ≤ 2*D := by omega
  have hscaled : (4*a)*e ≤ (4*a)*K := by
    calc
      (4*a)*e ≤ (L-2*a)*(L-2*a) := he
      _ ≤ (2*D)*(2*D) := Nat.mul_le_mul hwidth hwidth
      _ = 4*(D*D) := by change _ = (2*2)*(D*D); ac_rfl
      _ ≤ 4*(a*K) := Nat.mul_le_mul_left 4 hDK
      _ = (4*a)*K := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos (by decide) (by omega))

/-- The cut anywhere between `m` and `H` gives one table entry within `K` of
    twice the cut. Here both individual factors lie in `[1,4D]`. -/
theorem bounded_window {a D K m L : Nat} (ha : 1 ≤ a) (hm : Component.K a m)
    (hmL : m ≤ L) (hLH : L < H a) (hL : L ≤ 2*a+2*D) (hDK : D*D ≤ a*K) :
    ∃ n, InTable (4*D) n ∧ n ≤ 2*L+K ∧ 2*L ≤ n+K := by
  have hc : Crosses a L := crossing_of_path hm hmL hLH
  obtain ⟨n,e,_,⟨j,k,hj,hj',hk,hk',hn⟩,hnhi,hnlo,hjump⟩ := product_near_cut ha hc
  have he := jump_le ha hL hDK hjump
  exact ⟨n,⟨j,k,hj,by omega,hk,by omega,hn⟩,by omega,by omega⟩

def cut (a D K i : Nat) := 2*a+D+(K+1)*i

private theorem cut_spacing {a D K i j : Nat} (h : i < j) :
    cut a D K i + (K+1) ≤ cut a D K j := by
  have hm := Nat.mul_le_mul_left (K+1) (by omega : i+1 ≤ j)
  rw [Nat.mul_succ] at hm
  unfold cut
  omega

/-- An explicit finite injection into the multiplication table. The choice of a
    witness for each cut is arbitrary; the spacing alone makes them distinct. -/
theorem many_products {a D K m r : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hmD : m ≤ 2*a+D) (hH : 2*a+2*D < H a) (hDK : D*D ≤ a*K)
    (hcount : (K+1)*(r-1) ≤ D) :
    ∃ f : Fin r → Nat, (∀ i j, f i = f j → i = j) ∧
      ∀ i, InTable (4*D) (f i) ∧ f i ≤ 2*cut a D K i.val+K ∧
        2*cut a D K i.val ≤ f i+K := by
  classical
  have win (i : Fin r) : ∃ n, InTable (4*D) n ∧ n ≤ 2*cut a D K i.val+K ∧
        2*cut a D K i.val ≤ n+K := by
    have hi := i.isLt
    have hmul := Nat.le_trans
      (Nat.mul_le_mul_left (K+1) (by omega : i.val ≤ r-1)) hcount
    have hcut : cut a D K i.val ≤ 2*a+2*D := by unfold cut; omega
    exact bounded_window (by omega) hm.1 (by unfold cut; omega) (by omega) hcut hDK
  let f := fun i : Fin r => Classical.choose (win i)
  have hf (i : Fin r) : InTable (4*D) (f i) ∧ f i ≤ 2*cut a D K i.val+K ∧
      2*cut a D K i.val ≤ f i+K := Classical.choose_spec (win i)
  have different (i j : Fin r) (hij : i.val < j.val) (he : f i = f j) : False := by
    have hspace := cut_spacing (a := a) (D := D) (K := K) hij
    have hsmall := (hf i).2.1
    have hlarge := (hf j).2.2
    rw [← he] at hlarge
    omega
  refine ⟨f,?_,hf⟩
  intro i j he
  apply Fin.ext
  by_cases hij : i.val < j.val
  · exact (different i j hij he).elim
  by_cases hji : j.val < i.val
  · exact (different j i hji he.symm).elim
  omega

end SumProduct.WindowBarrier

#check @SumProduct.WindowBarrier.product_near_cut
#check @SumProduct.WindowBarrier.jump_le
#check @SumProduct.WindowBarrier.bounded_window
#check @SumProduct.WindowBarrier.many_products
#print axioms SumProduct.WindowBarrier.product_near_cut
#print axioms SumProduct.WindowBarrier.jump_le
#print axioms SumProduct.WindowBarrier.bounded_window
#print axioms SumProduct.WindowBarrier.many_products
