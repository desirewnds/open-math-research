import Lean
namespace Routes

/-! Arithmetic over naturals only. The tactic distributes and sorts products,
    then presents left-associated monomials to the linear solver. -/
macro "products" : tactic => `(tactic|
  (simp only [Nat.add_mul, Nat.mul_add, Nat.mul_zero, Nat.zero_mul,
              Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm,
              Nat.mul_assoc] at *
   try simp only [← Nat.mul_assoc] at *
   all_goals omega))

theorem sq_le {a b : Nat} (h : a*a ≤ b*b) : a ≤ b := by
  apply Decidable.byContradiction
  intro hno
  have h' := Nat.mul_le_mul (by omega : b+1 ≤ a) (by omega : b+1 ≤ a)
  products

theorem lt_sq {a b : Nat} (h : a*a < b*b) : a < b := by
  apply Decidable.byContradiction
  intro hno
  have h' := Nat.mul_le_mul (by omega : b ≤ a) (by omega : b ≤ a)
  omega

theorem floor_div {n d : Nat} (hd : 0 < d) :
    d*(n/d) ≤ n ∧ n < d*(n/d+1) := by
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  rw [Nat.mul_add,Nat.mul_one]
  omega

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos (by omega : 0<n+1) ih

theorem dvd_fac {i n : Nat} (hi : 0 < i) (h : i ≤ n) : i ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    by_cases eq : i=n+1
    · rw [eq]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- A fixed multiple of a power of two has a sufficiently fine mesh of divisors. -/
theorem divisor_net {B x y : Nat} (n : Nat) (hB : 0<B) (hy : 0<y)
    (lo : B*y ≤ x) (hi : x ≤ 2^n * (2*B*y)) :
    ∃ m, 0<m ∧ m ∣ 2^n * fac (2*B) ∧ x ≤ m*y ∧ B*(m*y) ≤ (B+1)*x := by
  induction n generalizing y with
  | _ =>
    by_cases small : x ≤ 2*B*y
    · let m := (x+y-1)/y
      obtain ⟨l,r⟩ := floor_div (n:=x+y-1) hy
      have hx : 0 < x := Nat.lt_of_lt_of_le (Nat.mul_pos hB hy) lo
      have close : x ≤ m*y ∧ m*y < x+y := by
        rw [Nat.mul_add, Nat.mul_one] at r
        unfold m; rw [Nat.mul_comm _ y]; omega
      have hm : 0<m := by
        by_cases hz : m=0
        · rw [hz,Nat.zero_mul] at close; omega
        · exact Nat.pos_of_ne_zero hz
      have mb : m ≤ 2*B := by
        have z : m*y < (2*B+1)*y := by rw [Nat.add_mul,Nat.one_mul]; omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right z)
      refine ⟨m,hm,Nat.dvd_trans (dvd_fac hm mb) (Nat.dvd_mul_left _ _),close.1,?_⟩
      have h := Nat.mul_le_mul_left B (Nat.le_of_lt close.2)
      rw [Nat.mul_add] at h
      rw [Nat.add_mul, Nat.one_mul]; omega
    · try (simp only [Nat.pow_zero, Nat.one_mul] at hi; omega)
      all_goals
       rename_i n ih
       have hi' : x ≤ 2^n * (2*B*(2*y)) := by
         rw [Nat.pow_succ] at hi
         products
       obtain ⟨m,hm,hd,hu,hv⟩ := ih (show 0<2*y by omega) (by products) hi'
       refine ⟨2*m,by omega,?_,by products,by products⟩
       rw [Nat.pow_succ,show 2^n * 2 * fac (2*B) = 2*(2^n * fac (2*B)) by ac_rfl]
       exact Nat.mul_dvd_mul (Nat.dvd_refl 2) hd


/-- The use of t^n as a horizon makes subpower statements purely integral. -/
def Small (P : Nat → Nat → Prop) : Prop :=
  ∀ n : Nat, ∃ t₀ : Nat, ∀ t : Nat, t₀ ≤ t → ∀ x : Nat, x ≤ t^n → P x t

theorem lower_root (c t : Nat) (hc : 0<c) (ht : 2^c ≤ t) :
    ∃ r : Nat, 2 ≤ r ∧ r^c ≤ t ∧ t < (r+1)^c := by
  have grow {k : Nat} (hk : 1≤k) : k ≤ k^c := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hk hc
  have go (d k : Nat) (hd : t-k=d) (h : 2≤k) (hw : k^c ≤ t) :
      ∃ r : Nat, 2 ≤ r ∧ r^c ≤ t ∧ t < (r+1)^c := by
    induction d using Nat.strongRecOn generalizing k with
    | ind d ih =>
      by_cases he : (k+1)^c ≤ t
      · have := grow (show 1 ≤ k+1 by omega)
        exact ih (t-(k+1)) (by omega) (k+1) rfl (by omega) he
      · exact ⟨k,h,hw,by omega⟩
  exact go _ 2 rfl (by decide) ht

theorem transfer {P Q : Nat → Nat → Prop} {c b : Nat} (hc : 0 < c)
    (mono : ∀ {x r t}, r ≤ t → Q x r → Q x t)
    (h : ∀ n : Nat, ∃ r₀, ∀ r : Nat, r₀ ≤ r →
         (∀ y, y ≤ r^(n+b) → P y r) → ∀ x, x ≤ r^n → Q x (r^c))
    (hp : Small P) : Small Q := by
  intro n
  obtain ⟨v,hv⟩ := h ((2*c)*n)
  obtain ⟨u,hu⟩ := hp ((2*c)*n+b)
  let k := 2+v+u
  refine ⟨k^c,?_⟩
  intro t ht x hx
  obtain ⟨r,hr,lo,hi⟩ := lower_root c t hc
    (Nat.le_trans (Nat.pow_le_pow_left (by unfold k; omega) c) ht)
  have hk : k ≤ r := by
    by_cases h' : r+1 ≤ k
    · have := Nat.pow_le_pow_left h' c; omega
    · omega
  have hh : r+1 ≤ r^2 := by
    have aux := Nat.mul_le_mul_right r hr
    rw [Nat.pow_succ,Nat.pow_one]; omega
  have htop : t ≤ r^(2*c) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.le_of_lt hi) (Nat.pow_le_pow_left hh c)
  have hx' : x ≤ r^(2*c*n) := by
    rw [Nat.pow_mul r (2*c)]
    exact Nat.le_trans hx (Nat.pow_le_pow_left htop n)
  exact mono lo (hv r (by unfold k at hk; omega) (hu r (by unfold k at hk; omega)) x hx')

end Routes

#print axioms Routes.sq_le
#print axioms Routes.lt_sq
#print axioms Routes.floor_div
#print axioms Routes.fac_pos
#print axioms Routes.dvd_fac
#print axioms Routes.divisor_net
#print axioms Routes.lower_root
#print axioms Routes.transfer
