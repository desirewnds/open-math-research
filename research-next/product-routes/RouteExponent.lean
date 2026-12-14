import RouteReverse
namespace Routes
open SumProduct Component

/-- Eventual pointwise subpower bound. -/
def Pointwise (P : Nat → Nat → Prop) : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ A : Nat, ∀ x : Nat, A ≤ x → ∃ t, t^n ≤ x ∧ P x t

theorem small_pointwise {P : Nat → Nat → Prop} (h : Small P) : Pointwise P := by
  intro n hn
  obtain ⟨t₀,all⟩ := h (2*n)
  refine ⟨(t₀+2)^n,?_⟩
  intro x hx
  obtain ⟨r,hr,lo,hi⟩ := lower_root n x hn (Nat.le_trans
    (Nat.pow_le_pow_left (show 2≤t₀+2 by omega) _) hx)
  have h₀ : t₀≤r := by
    by_cases less : r+1 ≤ t₀+2
    · have := Nat.pow_le_pow_left less n; omega
    · omega
  have pow : r+1≤r^2 := by
    have := Nat.mul_le_mul_right r hr
    rw [Nat.pow_succ,Nat.pow_one]
    omega
  refine ⟨r,lo,all r h₀ x ?_⟩
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_lt hi) (Nat.pow_le_pow_left pow n)

theorem cancel_power {x y n : Nat} (hn : 1≤n) (h : x^n ≤ y^n) : x≤y := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk,Nat.add_comm,Nat.pow_succ,Nat.pow_succ] at h
  have yx : y<x := by omega
  have lo := Nat.mul_le_mul_right y (Nat.pow_le_pow_left (Nat.le_of_lt yx) k)
  have hi := Nat.mul_lt_mul_of_pos_left yx (Nat.pow_pos (by omega : 0<x) (n:=k))
  omega

theorem pointwise_small {P : Nat → Nat → Prop}
    (mono : ∀ {x r t}, r≤t → P x r → P x t)
    (finite : ∀ x, ∃ t, P x t) (h : Pointwise P) : Small P := by
  have uniform (A : Nat) : ∃ t, ∀ x≤A, P x t := by
    induction A with
    | zero =>
      obtain ⟨t,ht⟩ := finite 0
      exact ⟨t,fun x hx => by rw [show x=0 by omega]; exact ht⟩
    | succ A ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨r,hr⟩ := finite (A+1)
      refine ⟨s+r,?_⟩
      intro x hx
      by_cases hl : x≤A
      · exact mono (by omega) (hs x hl)
      · rw [show x=A+1 by omega]; exact mono (by omega) hr
  intro n
  obtain ⟨A,hA⟩ := h (n+1) (by omega)
  obtain ⟨s,hs⟩ := uniform A
  refine ⟨s+1,?_⟩
  intro t ht x hx
  by_cases small : x≤A
  · exact mono (by omega) (hs x small)
  obtain ⟨r,hr,Hr⟩ := hA x (by omega)
  have pow := Nat.pow_le_pow_right (show 0<t by omega) (by omega : n≤n+1)
  exact mono (cancel_power (n:=n+1) (by omega) (by omega)) Hr

def FiveHalves : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ A : Nat, ∀ a : Nat, A ≤ a →
    ∃ M, FirstForcing a M ∧ a^5 ≤ (M-a^3)^2 ∧ ((M-a^3)^2)^n ≤ (a^5)^n*a

theorem power_iff : FiveHalves ↔ Small Secondary := by
  constructor
  · intro h
    apply pointwise_small (P:=Secondary) secondary_mono
    · intro a
      obtain ⟨m,hm⟩ := first_exists a
      refine ⟨(a*a*(m-a-1)-a*a*a)*(a*a*(m-a-1)-a*a*a),?_⟩
      intro ha
      exact ⟨_,cutoff ha hm,Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))⟩
    intro n hn
    obtain ⟨A,hA⟩ := h (2*n) (by omega)
    refine ⟨A+2^n,?_⟩
    intro a ha
    obtain ⟨M,hM,_,up⟩ := hA a (Nat.le_trans (Nat.le_add_right A _) ha)
    obtain ⟨r,hr,lo,hi⟩ := lower_root n a hn (Nat.le_trans (Nat.le_add_left _ A) ha)
    refine ⟨r,lo,fun ha' => ⟨M,hM,?_⟩⟩
    have h3 : a^3=a*a*a := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    rw [h3,Nat.pow_succ (M-a*a*a) 1,Nat.pow_one] at up
    have pow : r+1≤r^2 := by
      have := Nat.mul_le_mul_right r hr
      rw [Nat.pow_succ,Nat.pow_one]
      omega
    apply cancel_power (by omega : 1≤2*n)
    rw [Nat.mul_pow (a^5) r]
    refine Nat.le_trans up (Nat.mul_le_mul_left _ ?_)
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.le_of_lt hi) (Nat.pow_le_pow_left pow n)
  · intro h n hn
    obtain ⟨A,hA⟩ := small_pointwise h n hn
    refine ⟨A+32,?_⟩
    intro a ha
    obtain ⟨t,ht,ts⟩ := hA a (by omega)
    obtain ⟨M,hM,hb⟩ := ts (by omega)
    have floor := sharp_floor (by omega) hM
    have h3 : a^3=a*a*a := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    refine ⟨M,hM,?_⟩
    rw [h3,Nat.pow_succ (M-a*a*a) 1,Nat.pow_one]
    refine ⟨floor,Nat.le_trans (Nat.pow_le_pow_left hb n) ?_⟩
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ ht

end Routes

#print axioms Routes.small_pointwise
#print axioms Routes.cancel_power
#print axioms Routes.pointwise_small
#print axioms Routes.power_iff
