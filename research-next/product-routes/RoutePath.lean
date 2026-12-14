import RouteGraph
namespace Routes
open SumProduct Component SecondaryLower

theorem cutoff {a m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m) :
    FirstForcing a (a*a*(m-a-1)) :=
  ⟨(component_formula ha hm _).mpr (Nat.le_refl _), fun N => (component_formula ha hm N).mp⟩

theorem run_in_K {a b L k : Nat} (ha : 32≤a) (hr : Run a b L k) : K a (4*L*k) := by
  induction hr with
  | done k finish => exact tail_in_K ha finish
  | next k r _ move _ ih =>
    rw [show 4*L*(k+2*r)=4*L*k+8*L*r by products] at ih
    exact Path.step move.2.1 ih

theorem follow {a b L t : Nat}
    (steps : ∀ k : Nat, 2*a ≤ 4*L*k → a*t ≤ (4*L*k-2*a)*(4*L*k-2*a) →
      4*L*k < H a → ∃ r : Nat, Good a b (4*L*k) (8*L*r))
    (k : Nat) (base : 2*a≤4*L*k) (band : a*t ≤ (4*L*k-2*a)*(4*L*k-2*a)) :
    Run a b L k := by
  have go (d k : Nat) (hd : H a-4*L*k=d) (hk : 2*a≤4*L*k)
      (hw : a*t ≤ (4*L*k-2*a)*(4*L*k-2*a)) : Run a b L k := by
    induction d using Nat.strongRecOn generalizing k with
    | ind d ih =>
      by_cases finish : H a ≤ 4*L*k
      · exact .done k finish
      obtain ⟨r,mv⟩ := steps k hk hw (by omega)
      have pos := mv.1
      have adv : 4*L*(k+2*r)=4*L*k+8*L*r := by products
      have inc : 4*L*k-2*a ≤ 4*L*(k+2*r)-2*a := by omega
      exact .next k r (by omega) mv
        (ih (H a-4*L*(k+2*r)) (by omega) (k+2*r) rfl (by omega)
          (Nat.le_trans hw (Nat.mul_le_mul inc inc)))
  exact go _ k rfl base band

theorem start_bound {a b t : Nat} (ht : 1≤t) (rail : Rail b a t) : Escape b a (4*t) := by
  intro ha
  obtain ⟨L,hL,hl,steps⟩ := rail ha
  have hbig := Nat.mul_le_mul ha ht
  obtain ⟨R,_,lo,hi⟩ := lower_root 2 (a*t) (by decide) (by omega)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at lo hi
  have gap : 4*L ≤ R := by
    have lt : 4*L < R+1 := by
      apply lt_sq
      have h := Nat.mul_le_mul (show 16≤a by omega) hl
      products
    omega
  obtain ⟨k,hk,hk'⟩ : ∃ k, 4*L*k ≤ 2*a+R ∧ 2*a+R < 4*L*(k+1) :=
    ⟨_,floor_div (by omega)⟩
  have off : R ≤ 4*L*(k+1)-2*a ∧ 4*L*(k+1)-2*a ≤ 2*R := by
    rw [Nat.mul_add,Nat.mul_one] at *
    omega
  have up := Nat.mul_le_mul off.2 off.2
  refine ⟨L,k+1,hL,by omega,by omega,?_,follow steps _ (by omega) (by
    have h := Nat.mul_le_mul (show R+1 ≤ 4*L*(k+1)-2*a by omega)
      (show R+1 ≤ 4*L*(k+1)-2*a by omega)
    omega)⟩
  apply Nat.le_trans up
  products

theorem rail_start {a b t : Nat} (ht : 4≤t) (rail : Rail b a t) : Escape b a (t^2) := by
  apply escape_mono _ (start_bound (by omega : 1≤t) rail)
  rw [Nat.pow_succ,Nat.pow_one]
  exact Nat.mul_le_mul_right t ht

theorem rail_to_escape {b : Nat} (h : Small (Rail b)) : Small (Escape b) := by
  refine transfer (c:=2) (b:=0) (by decide) escape_mono ?_ h
  exact fun _ => ⟨4,fun _ ht H x hx => rail_start ht (H x hx)⟩

theorem estimate {a b t : Nat} (esc : Escape b a t) : Secondary a t := by
  intro ha
  obtain ⟨L,k,_,_,base,hi,run⟩ := esc ha
  obtain ⟨m,hm⟩ := first_exists a
  have upper := hm.2 _ (run_in_K ha run)
  refine ⟨_,cutoff ha hm,?_⟩
  have u : m-a-1 ≤ a+(4*L*k-2*a) := by omega
  have v : a*a*(m-a-1) ≤ a*a*a+a*a*(4*L*k-2*a) := by
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left (a*a) u
  have z : a*a*(m-a-1)-a*a*a ≤ a*a*(4*L*k-2*a) := by omega
  apply Nat.le_trans (Nat.mul_le_mul z z)
  have w := Nat.mul_le_mul_left (a*a*(a*a)) hi
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  products

theorem escape_to_secondary {b : Nat} (h : Small (Escape b)) : Small Secondary := by
  intro n
  obtain ⟨t₀,step⟩ := h n
  exact ⟨t₀,fun t ht a ha => estimate (step t ht a ha)⟩

theorem sharp_floor {a M : Nat} (ha : 32≤a) (hM : FirstForcing a M) :
    a^5 ≤ (M-a*a*a)*(M-a*a*a) := by
  obtain ⟨r,hr,lo,hi⟩ := lower_root 2 a (by decide) (by omega)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at lo hi
  have h : (r+1)*(r+1) ≤ 4*a := by
    have x := Nat.mul_le_mul (show r+1≤2*r by omega) (show r+1≤2*r by omega)
    products
  have w := first_forcing_lower ha (by omega) h hM
  rw [Nat.mul_add] at w
  have z : a*a*(r+1) ≤ M-a*a*a := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul z z)
  have := Nat.mul_le_mul_left (a*a*(a*a)) (Nat.le_of_lt hi)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  products

end Routes

#print axioms Routes.cutoff
#print axioms Routes.run_in_K
#print axioms Routes.follow
#print axioms Routes.start_bound
#print axioms Routes.rail_start
#print axioms Routes.rail_to_escape
#print axioms Routes.estimate
#print axioms Routes.escape_to_secondary
#print axioms Routes.sharp_floor
