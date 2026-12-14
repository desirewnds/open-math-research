import WindowBarrier

/-! Finite implications of a gap in a multiplication table.
    The bound on the gap is a hypothesis.  No analytic estimate is imported. -/

namespace SumProduct.GapBarrier
open Component LayerBarrier WindowBarrier

def Gap (M b h : Nat) : Prop :=
  ∀ n, b < n → n ≤ b+h → ¬ InTable M n

/-- No divisors in a closed interval implies absence from the table.
    A factor strictly below lo is impossible since lo*M ≤ b.
    Two factors strictly above hi have product above the block. -/
theorem gap_of_no_divisor {M b h lo hi : Nat}
    (hlo : lo*M ≤ b) (hhi : b+h < (hi+1)*(hi+1))
    (avoid : ∀ n d, b < n → n ≤ b+h → lo ≤ d → d ≤ hi → ¬ d ∣ n) :
    Gap M b h := by
  intro n hn hn' table
  obtain ⟨x,y,_,hx,_,hy,rfl⟩ := table
  have lx : lo ≤ x := by
    apply Decidable.byContradiction
    intro bad
    have := Nat.mul_le_mul (by omega : x ≤ lo) hy
    omega
  have ly : lo ≤ y := by
    apply Decidable.byContradiction
    intro bad
    have := Nat.mul_le_mul (by omega : y ≤ lo) hx
    rw [Nat.mul_comm y x] at this
    omega
  by_cases tx : x ≤ hi
  · exact avoid _ _ hn hn' lx tx ⟨y,rfl⟩
  by_cases ty : y ≤ hi
  · exact avoid _ _ hn hn' ly ty ⟨x,Nat.mul_comm x y⟩
  have := Nat.mul_le_mul (by omega : hi+1 ≤ x) (by omega : hi+1 ≤ y)
  omega

/-- Applies even to nonmonotone paths and does not assume a first vertex. -/
theorem uncrossed {a D K b h L : Nat} (ha : 1 ≤ a)
    (hL : L ≤ 2*a+2*D) (hK : D*D ≤ a*K)
    (left : b+K < 2*L) (right : 2*L+K ≤ b+h)
    (gap : Gap (4*D) b h) : ¬ Crosses a L := by
  intro hc
  obtain ⟨n,e,_,⟨x,y,hx,hx',hy,hy',hn⟩,up,low,j⟩ :=
    product_near_cut ha hc
  have he := jump_le ha hL hK j
  exact gap n (by omega) (by omega)
    ⟨x,y,hx,by omega,hy,by omega,hn⟩

/-- The adjacency predicate of the project permits self-loops.
    Isolation excludes every distinct neighbour. -/
theorem isolated {a D K b h s : Nat} (ha : 1 ≤ a)
    (hs : s ≤ 2*a+2*D) (hK : D*D ≤ a*K)
    (left : b+K+2 < 2*s) (right : 2*s+K ≤ b+h)
    (gap : Gap (4*D) b h) :
    ∀ t, Adj a (fun _ => True) s t → t = s := by
  intro t adj
  by_cases hst : s < t
  · exact (uncrossed ha hs hK (by omega) right gap ⟨s,t,by omega,hst,adj⟩).elim
  by_cases hts : t < s
  · obtain ⟨v,hv,rs,rt⟩ := adj
    have no := uncrossed (b := b) (h := h) (L := s-1) ha (by omega) hK (by omega) (by omega) gap
    exact (no ⟨t,s,by omega,by omega,v,hv,rt,rs⟩).elim
  omega

theorem lower_of_gap {a D K b h L N : Nat} (ha : 2 ≤ a)
    (fromD : 2*a+D ≤ L) (hL : L ≤ 2*a+2*D) (hmax : L < a*(a+1))
    (hK : D*D ≤ a*K) (left : b+K < 2*L) (right : 2*L+K ≤ b+h)
    (gap : Gap (4*D) b h) (force : Forces a N) :
    a*a*a+a*a*D ≤ N := by
  have hc := uncrossed (by omega : 1 ≤ a) hL hK left right gap
  have bound := forcing_lower_of_empty_cut ha (by omega) hmax hc force
  rw [← Nat.mul_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : a+D ≤ L-a)) bound

/-- An explicit divisor-free interval excludes a finite forcing cutoff. -/
theorem threshold_of_divisor_block {a D K b h L N lo hi : Nat}
    (ha : 2 ≤ a) (fromD : 2*a+D ≤ L)
    (hL : L ≤ 2*a+2*D) (hmax : L < a*(a+1))
    (hK : D*D ≤ a*K) (left : b+K < 2*L) (right : 2*L+K ≤ b+h)
    (hlo : lo*(4*D) ≤ b) (hhi : b+h < (hi+1)*(hi+1))
    (avoid : ∀ n d, b < n → n ≤ b+h → lo ≤ d → d ≤ hi → ¬ d ∣ n)
    (force : Forces a N) : a*a*a+a*a*D ≤ N :=
  lower_of_gap ha fromD hL hmax hK left right (gap_of_no_divisor hlo hhi avoid) force

#print axioms threshold_of_divisor_block
#print axioms gap_of_no_divisor
#print axioms uncrossed
#print axioms isolated
#print axioms lower_of_gap
end SumProduct.GapBarrier
