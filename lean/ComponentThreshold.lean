import SumProduct

/-! Finite proper colouring below the component threshold and the obstruction at it. -/

namespace SumProduct.Component

/-- An edge in the original sum--product graph before imposing the cutoff. -/
def Represents (a s v : Nat) : Prop :=
  ∃ x y, a ≤ x ∧ x < y ∧ s = x + y ∧ v = x * y

def Active (a N s : Nat) : Prop := ∃ v, Represents a s v ∧ v ≤ N

/-- An edge between two sums, witnessed by a common allowed product. Reflexive edges
    may be retained since they do not change reachability. -/
def Adj (a : Nat) (allow : Nat → Prop) (s t : Nat) : Prop :=
  ∃ v, allow v ∧ Represents a s v ∧ Represents a t v

inductive Path (a : Nat) (allow : Nat → Prop) : Nat → Nat → Prop where
  | refl (s) : Path a allow s s
  | step {s t u} : Adj a allow s t → Path a allow t u → Path a allow s u

theorem Path.trans {a s t u : Nat} {allow : Nat → Prop}
    (h : Path a allow s t) (g : Path a allow t u) : Path a allow s u := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

theorem Path.colour {a N s t : Nat} {c : Nat → Bool} (ha : 2 ≤ a) (hc : Avoids a N c)
    (h : Path a (fun v => v ≤ N) s t) : c s = c t := by
  induction h with
  | refl => rfl
  | step e _ ih =>
    obtain ⟨v, hv, ⟨x, y, hx, hxy, rfl, rfl⟩, ⟨i, j, hi, hij, rfl, he⟩⟩ := e
    exact (factor_swap ha hc hx hxy hi hij he hv).trans ih

private theorem product_decomposition {a x y : Nat} (hx : a ≤ x) (hy : a ≤ y) :
    x * y = a * (x + y - a) + (x-a) * (y-a) := by
  let i := x - a
  let j := y - a
  have ex : x = a + i := by dsimp [i]; omega
  have ey : y = a + j := by dsimp [j]; omega
  have es : x + y - a = a + i + j := by omega
  change x * y = a * (x + y - a) + i * j
  rw [es]
  conv => lhs; rw [ex, ey]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm i a]
  omega

theorem min_product {a s v : Nat} (h : Represents a s v) : a * (s-a) ≤ v := by
  obtain ⟨x, y, hx, hxy, rfl, rfl⟩ := h
  have := product_decomposition hx (by omega : a ≤ y)
  omega

private theorem sum_le_product {a s v : Nat} (ha : 2 ≤ a) (h : Represents a s v) : s ≤ v := by
  obtain ⟨x, y, hx, hxy, rfl, rfl⟩ := h
  have h2 := min_product (a := 2) (s := x+y) (v := x*y) ⟨x,y,by omega,hxy,rfl,rfl⟩
  omega

/-- Below `a²k`, any product that is itself an active sum has only representations
    with sum strictly below `a+k+1`. Both uses of the minimum-product inequality
    are inside the proof. -/
theorem overlap {a k N s v : Nat} (hN : N < a*a*k) (h : Represents a s v)
    (hv : Active a N v) : s < a+k+1 := by
  apply Decidable.byContradiction
  intro hno
  have hs : k+1 ≤ s-a := by omega
  have hbound := Nat.le_trans (Nat.mul_le_mul_left a hs) (min_product h)
  rw [Nat.mul_succ] at hbound
  obtain ⟨w, hw, hcut⟩ := hv
  have h' := Nat.le_trans (Nat.mul_le_mul_left a (by omega : a*k ≤ v-a)) (min_product hw)
  rw [← Nat.mul_assoc] at h'
  omega

def Closed (a : Nat) (K : Nat → Prop) : Prop :=
  ∀ {s t v}, Represents a s v → Represents a t v → (K s ↔ K t)

/-- An explicit classical two-colouring. An inactive vertex gets colour one exactly
    when it represents a product of a pair whose sum is outside `K`. -/
noncomputable def cutColour (a N : Nat) (K : Nat → Prop) (s : Nat) : Bool := by
  classical
  exact if Active a N s then decide (K s) else decide (∃ t, Represents a t s ∧ ¬ K t)

theorem lower {a k N : Nat} {K : Nat → Prop} (hN : N < a*a*k) (hclosed : Closed a K)
    (hmin : ∀ s, K s → a+k+1 ≤ s)
    (hprod : ∀ {s v}, Represents a s v → K v) : Avoids a N (cutColour a N K) := by
  classical
  intro x y hx hxy _ hcut
  have hrep : Represents a (x+y) (x*y) := ⟨x,y,hx,hxy,rfl,rfl⟩
  have hactive : Active a N (x+y) := ⟨x*y,hrep,hcut⟩
  by_cases hp : Active a N (x*y)
  · have hnot : ¬ K (x+y) := fun hK => Nat.not_le_of_lt (overlap hN hrep hp) (hmin _ hK)
    simp [cutColour, hactive, hp, hnot, hprod hrep]
  · have ho : (∃ t, Represents a t (x*y) ∧ ¬ K t) ↔ ¬ K (x+y) := by
      constructor
      · rintro ⟨t, ht, hn⟩ hs
        exact hn ((hclosed hrep ht).mp hs)
      · intro hnot
        exact ⟨x+y,hrep,hnot⟩
    by_cases hs : K (x+y) <;> simp [cutColour, hactive, hp, ho, hs]

/-- The constructed avoiding colouring restricted to the literal finite interval. -/
theorem finite_lower {a k N : Nat} {K : Nat → Prop} (hN : N < a*a*k) (hclosed : Closed a K)
    (hmin : ∀ s, K s → a+k+1 ≤ s) (hprod : ∀ {s v}, Represents a s v → K v) :
    ∃ c : Point N → Bool, ¬ FiniteMonochromatic a N c := by
  refine ⟨fun s => cutColour a N K s.val,?_⟩
  rintro ⟨x,y,hx,hxy,s,t,hs,ht,he⟩
  exact lower hN hclosed hmin hprod x y hx hxy (hs ▸ s.property.2) (ht ▸ t.property.2)
    (by simpa only [hs,ht] using he)

/-- The three original graph edges at the proposed cutoff. A bounded common-product
    path between the two outer sums forces a monochromatic edge. -/
theorem upper {a k : Nat} (ha : 2 ≤ a) (hak : a < k) (hka : k < a*a)
    (hbridge : Path a (fun v => v ≤ a*a*k) (a+k+1) (a*a+k))
    (c : Nat → Bool) : Monochromatic a (a*a*k) c := by
  apply Classical.byContradiction
  intro hno
  have hc : Avoids a (a*a*k) c := by
    intro x y hx hxy hsum hprod he
    exact hno ⟨x,y,hx,hxy,hsum,hprod,he⟩
  have hprod : a * (a*k) = k * (a*a) := by ac_rfl
  have hcut : a * (a*k) ≤ a*a*k := by rw [Nat.mul_assoc]; exact Nat.le_refl _
  have hstrict : a < a*k := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < k) (by omega : 0 < a)
  have hs := factor_swap ha hc (Nat.le_refl a) hstrict (by omega : a ≤ k) hka hprod hcut
  have hbridgeColour := hbridge.colour ha hc
  have hv : a*(k+1) = a + a*k := by rw [Nat.mul_succ]; omega
  have hr : Represents a (a+(k+1)) (a*(k+1)) := ⟨a,k+1,Nat.le_refl _,by omega,rfl,rfl⟩
  have hr' : Represents a (a*(k+1)) (a*(a*k)) := ⟨a,a*k,Nat.le_refl _,hstrict,hv,rfl⟩
  have hle := Nat.le_trans (sum_le_product ha hr') hcut
  have he := hc a (k+1) (Nat.le_refl _) (by omega) (Nat.le_trans (sum_le_product ha hr) hle) hle
  have h₁ : c (a+(k+1)) = c (a*a+k) := by simpa [Nat.add_assoc] using hbridgeColour
  have h₂ : c (a*(k+1)) = c (a*a+k) := by simpa only [hv, Nat.add_comm k (a*a)] using hs
  exact he (h₁.trans h₂.symm)

/-- The original finite Ramsey property, with a locally bounded colour domain. -/
def Forces (a N : Nat) : Prop := ∀ c : Point N → Bool, FiniteMonochromatic a N c

private theorem forces_iff {a N : Nat} (ha : 2 ≤ a) :
    Forces a N ↔ ∀ c : Nat → Bool, Monochromatic a N c := by
  classical
  constructor
  · intro h c
    obtain ⟨x,y,hx,hxy,s,t,hs,ht,he⟩ := h (fun p => c p.val)
    exact ⟨x,y,hx,hxy,hs ▸ s.property.2,ht ▸ t.property.2,by simpa [hs,ht] using he⟩
  · intro h c
    let ext := fun n : Nat => if hn : 1 ≤ n ∧ n ≤ N then c ⟨n,hn⟩ else false
    obtain ⟨x,y,hx,hxy,hs,ht,he⟩ := h ext
    have hs' : 1 ≤ x+y ∧ x+y ≤ N := ⟨by omega,hs⟩
    have ht' : 1 ≤ x*y ∧ x*y ≤ N := ⟨Nat.mul_pos (by omega) (by omega),ht⟩
    exact ⟨x,y,hx,hxy,⟨_,hs'⟩,⟨_,ht'⟩,rfl,rfl,by simpa only [ext,dif_pos hs',dif_pos ht'] using he⟩

/-- An exact threshold for every finite cutoff, under graph-theoretic hypotheses. -/
theorem threshold_from_component {a k : Nat} {K : Nat → Prop} (ha : 2 ≤ a)
    (hak : a < k) (hka : k < a*a) (hclosed : Closed a K)
    (hmin : ∀ s, K s → a+k+1 ≤ s) (hprod : ∀ {s v}, Represents a s v → K v)
    (hbridge : Path a (fun v => v ≤ a*a*k) (a+k+1) (a*a+k)) (N : Nat) :
    Forces a N ↔ a*a*k ≤ N := by
  rw [forces_iff ha]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hn
    have hc := lower (by omega : N < a*a*k) hclosed hmin hprod
    obtain ⟨x,y,hx,hxy,hs,ht,he⟩ := h (cutColour a N K)
    exact hc x y hx hxy hs ht he
  · intro hn c
    obtain ⟨x,y,hx,hxy,hs,ht,he⟩ := upper ha hak hka hbridge c
    exact ⟨x,y,hx,hxy,Nat.le_trans hs hn,Nat.le_trans ht hn,he⟩

private theorem Path.symm {a s t : Nat} {allow : Nat → Prop} (h : Path a allow s t) :
    Path a allow t s := by
  induction h with
  | refl => exact .refl _
  | step e _ ih =>
    obtain ⟨v,hv,hs,ht⟩ := e
    exact ih.trans (.step ⟨v,hv,ht,hs⟩ (.refl _))

private theorem Path.weaken {a s t : Nat} {P Q : Nat → Prop} (h : Path a P s t)
    (hPQ : ∀ v, P v → Q v) : Path a Q s t := by
  induction h with
  | refl => exact .refl _
  | step e _ ih =>
    obtain ⟨v,hv,hs,ht⟩ := e
    exact .step ⟨v,hPQ _ hv,hs,ht⟩ ih

private theorem split_path {a N x y r s : Nat} (hx : a ≤ x) (hxy : x < y)
    (hr : a ≤ r) (hrs : r < s) (he : x*y = r*s) (hN : x*y ≤ N) :
    Path a (fun v => v ≤ N) (x+y) (r+s) :=
  .step ⟨x*y,hN,⟨x,y,hx,hxy,rfl,rfl⟩,⟨r,s,hr,hrs,rfl,he⟩⟩ (.refl _)

/-- The bounded period as an actual path in the graph on sums. -/
theorem shift_path {a p n N : Nat} (hp : 1 ≤ p)
    (hlo : L a p ≤ n) (hN : B a p * n ≤ N) :
    Path a (fun v => v ≤ N) n (n-D p) := by
  let q := p+1
  let A := q*(T a p+p)
  change p*(h a p+p)+(p+1)*(q+A/p+1) ≤ n at hlo
  obtain ⟨t,u,htlo,htop,hU,hn₀⟩ := representation hlo
  change n = p*t+q*u at hn₀
  let v := u-q
  have huv : v+q = u := Nat.sub_add_cancel (Nat.le_trans
    (Nat.le_trans (Nat.le_add_right q (A/p)) (Nat.le_succ _)) hU)
  have hv : A/p+1 ≤ v := by omega
  have hfloor : A < p*(A/p+1) := by
    have := Nat.mod_lt A (by omega : 0 < p)
    have := Nat.mod_add_div A p
    rw [Nat.mul_succ]; omega
  have hgap : q*(t+p) < p*v := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left q (Nat.add_le_add_right htop p))
    (Nat.lt_of_lt_of_le hfloor (Nat.mul_le_mul_left p hv))
  have hpq : p ≤ q := by dsimp [q]; omega
  have hat := Nat.le_trans (ceil_covers (a := a) hp) (Nat.mul_le_mul_left p htlo)
  have hq₁ := Nat.mul_le_mul_right t hpq
  have hq₂ := Nat.mul_le_mul_right (t+p) hpq
  have hq₃ := Nat.mul_le_mul_right v hpq
  have hp₁ := Nat.mul_le_mul_left p (Nat.le_add_right t p)
  have hp₂ := Nat.mul_le_mul_left q (Nat.le_add_right t p)
  have hp₃ := Nat.mul_le_mul_left p (by omega : v ≤ u)
  have hp₄ := Nat.mul_le_mul_left q (by omega : v ≤ u)
  have hb : p*(t+p) ≤ B a p := Nat.mul_le_mul_left p (Nat.add_le_add_right htop p)
  have e₁ := split_path hat (by omega : p*t < q*u) (by omega : a ≤ q*t)
    (by omega : q*t < p*u) (by ac_rfl) (Nat.le_trans
      (Nat.mul_le_mul (by omega : p*t ≤ B a p) (by omega : q*u ≤ n)) hN)
  have e₂ := split_path (by omega : a ≤ p*(t+p)) (by omega : p*(t+p) < q*v)
    (by omega : a ≤ q*(t+p)) hgap (by ac_rfl) (Nat.le_trans
      (Nat.mul_le_mul hb (by omega : q*v ≤ n)) hN)
  have hw : q*t+p*u = q*(t+p)+p*v := by
    rw [← huv, Nat.mul_add p v q, Nat.mul_add q t p, Nat.mul_comm p q]; omega
  have he : n-D p = p*(t+p)+q*v := by
    change n-(q*q-p*p) = _
    have hpp := Nat.mul_le_mul hpq hpq
    rw [← huv, Nat.mul_add q v q] at hn₀
    rw [Nat.mul_add p t p]; omega
  rw [hw] at e₁
  rw [he, hn₀]
  exact e₁.trans e₂.symm

def H (a : Nat) := 6*a+30

private theorem tail_arithmetic {a : Nat} (ha : 32 ≤ a) :
    L a 1 ≤ H a ∧ L a 2 ≤ H a ∧ B a 1 = a+2 ∧ B a 2 ≤ a+9 ∧
    (a+9)*(H a+6) ≤ a*a*a := by
  have hcap : (a+9)*(H a+6) ≤ a*a*a := by
    calc
      (a+9)*(H a+6) ≤ (2*a)*(8*a) := Nat.mul_le_mul (by omega) (by unfold H; omega)
      _ = (a*a)*(2*8) := by ac_rfl
      _ ≤ a*a*a := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,?_,?_,?_,hcap⟩ <;> simp only [L,B,T,h,H] <;> omega

/-- Every tail vertex within the finite envelope has a bounded path to `H`. -/
theorem tail_path {a N : Nat} (ha : 32 ≤ a) (hN : a*a*a ≤ N) (s : Nat)
    (hs : H a ≤ s) (hcut : (a+2)*s ≤ N) : Path a (fun v => v ≤ N) s (H a) := by
  obtain ⟨hl₁,hl₂,hb₁,hb₂,hcap⟩ := tail_arithmetic ha
  have move₁ (n : Nat) (hn : H a ≤ n) (hbound : (a+2)*n ≤ N) :
      Path a (fun v => v ≤ N) n (n-3) :=
    shift_path (p := 1) (by decide) (Nat.le_trans hl₁ hn) (by simpa only [hb₁] using hbound)
  have move₂ (n : Nat) (hn : H a ≤ n) (hhigh : n ≤ H a+6) :
      Path a (fun v => v ≤ N) n (n-5) :=
    shift_path (p := 2) (by decide) (Nat.le_trans hl₂ hn)
      (Nat.le_trans (Nat.mul_le_mul hb₂ hhigh) (Nat.le_trans hcap hN))
  have small (n : Nat) (hn : n ≤ H a+6) : (a+2)*n ≤ N :=
    Nat.le_trans (Nat.mul_le_mul (by omega : a+2 ≤ a+9) hn) (Nat.le_trans hcap hN)
  have p₃ := move₁ (H a+3) (by omega) (small _ (by omega))
  have p₅ := move₁ (H a+5) (by omega) (small _ (by omega))
  have p₆ := move₁ (H a+6) (by omega) (small _ (by omega))
  have q₅ := move₂ (H a+5) (by omega) (by omega)
  have q₆ := move₂ (H a+6) (by omega) (by omega)
  have h₁ : Path a (fun v => v ≤ N) (H a+1) (H a) := by
    rw [show H a+6-5 = H a+1 by omega] at q₆
    rw [show H a+6-3 = H a+3 by omega] at p₆
    rw [show H a+3-3 = H a by omega] at p₃
    exact q₆.symm.trans (p₆.trans p₃)
  have h₂ : Path a (fun v => v ≤ N) (H a+2) (H a) := by
    rw [show H a+5-3 = H a+2 by omega] at p₅
    rw [show H a+5-5 = H a by omega] at q₅
    exact p₅.symm.trans q₅
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hlarge : H a+3 ≤ s
    · exact (move₁ s hs hcut).trans (ih (s-3) (by omega) (by omega)
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hcut))
    · have he : s=H a ∨ s=H a+1 ∨ s=H a+2 := by omega
      rcases he with he|he|he
      · rw [he]; exact .refl _
      · rw [he]; exact h₁
      · rw [he]; exact h₂

/-- The component of the vertex `H`, in the unbounded equal-product graph. -/
def K (a s : Nat) := Path a (fun _ => True) s (H a)

theorem tail_in_K {a s : Nat} (ha : 32 ≤ a) (hs : H a ≤ s) : K a s :=
  (tail_path (N := a*a*a+(a+2)*s) ha (by omega) s hs (by omega)).weaken (fun _ _ => trivial)

private theorem cap_small {a s v : Nat} (ha : 32 ≤ a) (hs : s ≤ 2*a+4)
    (h : Represents a s v) : v < a*(s-a+1) := by
  obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := h
  have hbound := Nat.mul_le_mul (by omega : x-a ≤ 4) (by omega : y-a ≤ 4)
  have hdecomp := product_decomposition hx (by omega : a ≤ y)
  rw [Nat.mul_succ]; omega

private theorem small_isolated {a s t v : Nat} (ha : 32 ≤ a) (hs : s ≤ 2*a+4)
    (h₁ : Represents a s v) (h₂ : Represents a t v) : s = t := by
  have no_larger {i j : Nat} (hi : i ≤ 2*a+4) (hij : i < j)
      (ri : Represents a i v) (rj : Represents a j v) : False := by
    have hstart : a ≤ i := by obtain ⟨x,y,hx,_,rfl,_⟩ := ri; omega
    have hcap := cap_small ha hi ri
    have hmin := min_product rj
    have hmono := Nat.mul_le_mul_left a (by omega : i-a+1 ≤ j-a)
    omega
  by_cases hst : s < t
  · exact (no_larger hs hst h₁ h₂).elim
  by_cases hts : t < s
  · exact (no_larger (by omega) hts h₂ h₁).elim
  omega

private theorem small_path_fixed {a s t : Nat} {allow : Nat → Prop} (ha : 32 ≤ a)
    (h : Path a allow s t) (hs : s ≤ 2*a+4) : s=t := by
  induction h with
  | refl => rfl
  | step e _ ih =>
    obtain ⟨_,_,r₁,r₂⟩ := e
    have he := small_isolated ha hs r₁ r₂
    exact he.trans (ih (he ▸ hs))

/-- A crossing from a sum below `H` uses a product of at most `28a²`, and its
    other endpoint is at most `29a`. These weaker integral constants suffice. -/
private theorem edge_cap {a s t : Nat} (ha : 32 ≤ a) (hs : s < H a)
    (e : Adj a (fun _ => True) s t) :
    ∃ v, v ≤ a*a*a ∧ Represents a s v ∧ Represents a t v ∧ t ≤ 29*a := by
  obtain ⟨v,_,rs,rt⟩ := e
  have hH : H a ≤ 7*a := by unfold H; omega
  have hcap : v ≤ (a*a)*28 := by
    obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := rs
    calc
      x*y ≤ (4*a)*(7*a) := Nat.mul_le_mul (by omega) (by omega)
      _ = (a*a)*(4*7) := by ac_rfl
  have hv : v ≤ a*a*a := Nat.le_trans hcap (Nat.mul_le_mul_left _ (by omega))
  have hmul : a*(t-a) ≤ a*(28*a) := by
    calc
      _ ≤ v := min_product rt
      _ ≤ (a*a)*28 := hcap
      _ = a*(28*a) := by ac_rfl
  have ht := Nat.le_of_mul_le_mul_left hmul (by omega)
  exact ⟨v,hv,rs,rt,by omega⟩

private theorem bounded_prefix {a s t : Nat} (ha : 32 ≤ a)
    (h : Path a (fun _ => True) s t) (ht : H a ≤ t) (hs : s ≤ 29*a) :
    ∃ r, H a ≤ r ∧ r ≤ 29*a ∧ Path a (fun v => v ≤ a*a*a) s r := by
  induction h with
  | refl => exact ⟨_,ht,hs,.refl _⟩
  | @step s u t e _ ih =>
    by_cases hc : H a ≤ s
    · exact ⟨s,hc,hs,.refl _⟩
    · obtain ⟨v,hv,rs,ru,hu⟩ := edge_cap ha (by omega : s < H a) e
      obtain ⟨r,hlo,hhi,hr⟩ := ih ht hu
      exact ⟨r,hlo,hhi,.step ⟨v,hv,rs,ru⟩ hr⟩

private theorem short_envelope {a r : Nat} (ha : 32 ≤ a) (hr : r ≤ 29*a) :
    (a+2)*r ≤ a*a*a := by
  have hsq := Nat.mul_le_mul_right a ha
  calc
    (a+2)*r ≤ (a+2)*(29*a) := Nat.mul_le_mul_left _ hr
    _ = a*(29*(a+2)) := by ac_rfl
    _ ≤ a*(a*a) := Nat.mul_le_mul_left _ (by omega)
    _ = a*a*a := by ac_rfl

private theorem z_envelope {a k : Nat} (ha : 32 ≤ a) (hk : a+4 ≤ k) :
    (a+2)*(a*a+k) ≤ a*a*k := by
  have hsq := Nat.mul_le_mul_right a ha
  have hbase : (a+2)*(a*a+(a+4)) ≤ a*a*(a+4) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm a (a*a)]
    omega
  let d := k-(a+4)
  have hd : k = (a+4)+d := by dsimp [d]; omega
  calc
    (a+2)*(a*a+k) = (a+2)*(a*a+(a+4))+(a+2)*d := by rw [hd,← Nat.add_assoc, Nat.mul_add (a+2) (a*a+(a+4)) d]
    _ ≤ a*a*(a+4)+a*a*d := Nat.add_le_add hbase (Nat.mul_le_mul_right d (by omega))
    _ = a*a*k := by rw [← Nat.mul_add, ← hd]

def IsFirst (a m : Nat) : Prop := K a m ∧ ∀ s, K a s → m ≤ s

theorem first_exists (a : Nat) : ∃ m, IsFirst a m := by
  classical
  have find_min (n : Nat) (hn : K a n) : ∃ m, IsFirst a m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : ∃ s, s<n ∧ K a s
      · obtain ⟨s,hs,hK⟩ := h
        exact ih s hs hK
      · refine ⟨n,hn,?_⟩
        intro s hK
        by_cases hs : s<n
        · exact (h ⟨s,hs,hK⟩).elim
        · omega
  exact find_min (H a) (.refl _)

/-- The full component formula with no path, connectivity, inequality or colouring
    hypotheses left over. `m` is any (necessarily unique) least element of the
    equal-product component of `H(a)`. -/
theorem component_formula {a m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m) (N : Nat) :
    Forces a N ↔ a*a*(m-a-1) ≤ N := by
  let k := m-a-1
  have hmH := hm.2 (H a) (.refl _)
  have hH : H a ≤ 7*a := by unfold H; omega
  have hsq := Nat.mul_le_mul_right a ha
  have hmlow : 2*a+4 < m := by
    apply Decidable.byContradiction
    intro hno
    have he := small_path_fixed ha hm.1 (by omega)
    change m = H a at he
    unfold H at he
    omega
  have he : m = a+k+1 := by dsimp [k]; omega
  have hk : a+4 ≤ k := by omega
  have hka : k < a*a := by omega
  have hM : a*a*a ≤ a*a*k := Nat.mul_le_mul_left _ (by omega)
  have hclosed : Closed a (K a) := by
    intro s t v rs rt
    exact ⟨fun hs => .step ⟨v,trivial,rt,rs⟩ hs, fun ht => .step ⟨v,trivial,rs,rt⟩ ht⟩
  have hproducts {s v} (hr : Represents a s v) : K a v := by
    obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := hr
    have hv := Nat.mul_le_mul hx (by omega : a ≤ y)
    exact tail_in_K ha (by omega)
  obtain ⟨r,hrlo,hrhi,hprefix⟩ := bounded_prefix ha hm.1 (Nat.le_refl _) (by omega)
  have hprefix' := hprefix.weaken (fun v hv => Nat.le_trans hv hM)
  have hrpath := tail_path ha hM r hrlo (Nat.le_trans (short_envelope ha hrhi) hM)
  have hzpath := tail_path ha hM (a*a+k) (by omega) (z_envelope ha hk)
  have bridge := hprefix'.trans (hrpath.trans hzpath.symm)
  rw [he] at bridge
  exact threshold_from_component (by omega) (by omega) hka hclosed
    (fun s hs => he ▸ hm.2 s hs) (fun rs => hproducts rs) bridge N

/-- The graph invariant in the formula always exists, for every parameter ≥ 32. -/
theorem exact_threshold {a : Nat} (ha : 32 ≤ a) :
    ∃ m, IsFirst a m ∧ ∀ N, Forces a N ↔ a*a*(m-a-1) ≤ N := by
  obtain ⟨m,hm⟩ := first_exists a
  exact ⟨m,hm,component_formula ha hm⟩

def FirstForcing (a M : Nat) : Prop := Forces a M ∧ ∀ N, Forces a N → M ≤ N

/-- Every parameter at least 32 has a least forcing cutoff divisible by its square. -/
theorem square_divisibility {a : Nat} (ha : 32 ≤ a) :
    ∃ M, FirstForcing a M ∧ a^2 ∣ M := by
  obtain ⟨m,_,hN⟩ := exact_threshold ha
  let k := m-a-1
  exact ⟨a*a*k,⟨(hN _).mpr (Nat.le_refl _),fun N h => (hN N).mp h⟩,
    ⟨k,by simp [Nat.pow_succ]⟩⟩

end SumProduct.Component

#check @SumProduct.Component.finite_lower
#check @SumProduct.Component.upper
#check @SumProduct.Component.tail_path
#check @SumProduct.Component.component_formula
#check @SumProduct.Component.exact_threshold
#check @SumProduct.Component.square_divisibility
#print axioms SumProduct.Component.overlap
#print axioms SumProduct.Component.finite_lower
#print axioms SumProduct.Component.upper
#print axioms SumProduct.Component.threshold_from_component
#print axioms SumProduct.Component.shift_path
#print axioms SumProduct.Component.tail_path
#print axioms SumProduct.Component.component_formula
#print axioms SumProduct.Component.exact_threshold
#print axioms SumProduct.Component.square_divisibility
