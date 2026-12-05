import SecondaryLower

/-! The unique monochromatic edge of the canonical colouring at the exact threshold. -/

namespace SumProduct.CriticalCore

open Component

/-- An oriented edge of the finite original graph. The first endpoint is the sum,
    the second is the product, and both belong to `[1,N]`. -/
structure Edge (a N s w : Nat) : Prop where
  represents : Represents a s w
  sum_mem : 1 ≤ s ∧ s ≤ N
  product_mem : 1 ≤ w ∧ w ≤ N

/-- Undirected adjacency, keeping the two numerical roles explicit. -/
def Neighbours (a N v j : Nat) : Prop := Edge a N j v ∨ Edge a N v j

private theorem strict_endpoints {a s w : Nat} (ha : 2 ≤ a) (e : Represents a s w) :
    1 ≤ s ∧ s < w := by
  obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := e
  have hmin := min_product (a := 2) (s := x+y) (v := x*y) ⟨x,y,by omega,hxy,rfl,rfl⟩
  constructor <;> omega

private theorem finite_edge {a N s w : Nat} (ha : 2 ≤ a) (e : Represents a s w)
    (hw : w ≤ N) : Edge a N s w := by
  obtain ⟨hs,hlt⟩ := strict_endpoints ha e
  exact ⟨e,⟨hs,by omega⟩,⟨by omega,hw⟩⟩

private theorem same_component {a s t w : Nat} (es : Represents a s w)
    (et : Represents a t w) : K a s ↔ K a t :=
  ⟨fun h => .step ⟨w,trivial,et,es⟩ h, fun h => .step ⟨w,trivial,es,et⟩ h⟩

private theorem product_large {a s w : Nat} (ha : 32 ≤ a) (e : Represents a s w) :
    H a ≤ w ∧ 2*a < w := by
  obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := e
  have hsq := Nat.mul_le_mul_right a ha
  have hw := Nat.mul_le_mul hx (by omega : a ≤ y)
  unfold H
  constructor <;> omega

/-- At a vertex above `2a`, the smallest eligible product is attained by `(a,w-a)`. -/
theorem active_iff_min_product {a N w : Nat} (hw : 2*a < w) :
    Active a N w ↔ a*(w-a) ≤ N := by
  constructor
  · rintro ⟨z,rep,hz⟩
    exact Nat.le_trans (min_product rep) hz
  · intro h
    exact ⟨a*(w-a),⟨a,w-a,Nat.le_refl _,by omega,by omega,rfl⟩,h⟩

/-- A monochromatic edge for the actual canonical rule has its sum in the tail
    component and its product active as a sum. 'Product-only' assignments are
    checked against all representations, including other factorizations. -/
theorem canonical_iff {a N s w : Nat} (ha : 32 ≤ a) (e : Edge a N s w) :
    cutColour a N (K a) s = cutColour a N (K a) w ↔ K a s ∧ Active a N w := by
  classical
  have es : Active a N s := ⟨w,e.represents,e.product_mem.2⟩
  have kw := tail_in_K ha (product_large ha e.represents).1
  by_cases ew : Active a N w
  · simp [cutColour,es,ew,kw]
  · have outside : (∃ t, Represents a t w ∧ ¬ K a t) ↔ ¬ K a s := by
      constructor
      · rintro ⟨t,et,ht⟩ hs
        exact ht ((same_component e.represents et).mp hs)
      · intro hs
        exact ⟨s,e.represents,hs⟩
    by_cases hks : K a s <;> simp [cutColour,es,ew,outside,hks]

/-- Throughout the first band, even below `M`, an oriented finite edge is
    monochromatic exactly when its sum is `m` and its product can also be a sum.
    The latter condition is expressed solely in terms of integers. -/
theorem first_band_iff {a k m N s w : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m = a+k+1) (hN : N < a*a*k + a*a) (e : Edge a N s w) :
    cutColour a N (K a) s = cutColour a N (K a) w ↔ s=m ∧ a*(w-a) ≤ N := by
  rw [canonical_iff ha e]
  have hactive := active_iff_min_product (N := N) (product_large ha e.represents).2
  constructor
  · rintro ⟨hs,hw⟩
    have hlow := hm.2 s hs
    have hbound : N < a*a*(k+1) := by rwa [Nat.mul_succ]
    have hhigh := overlap hbound e.represents hw
    exact ⟨by omega,hactive.mp hw⟩
  · rintro ⟨rfl,hcut⟩
    exact ⟨hm.1,hactive.mpr hcut⟩

private theorem central_edges {a k m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m = a+k+1) : Edge a (a*a*k) m (a*(k+1)) ∧ Edge a (a*a*k) (a*(k+1)) (a*a*k) := by
  have hg := SecondaryLower.component_sum_gt (a := a) (d := 1) (by decide) (by omega) hm.1
  have hak : a < a*k := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < k) (by omega : 0 < a)
  have e₁ : Represents a m (a*(k+1)) := ⟨a,k+1,Nat.le_refl _,by omega,by omega,rfl⟩
  have e₂ : Represents a (a*(k+1)) (a*a*k) :=
    ⟨a,a*k,Nat.le_refl _,hak,by rw [Nat.mul_succ]; omega,by ac_rfl⟩
  have hl := (strict_endpoints (by omega) e₂).2
  exact ⟨finite_edge (by omega) e₁ (Nat.le_of_lt hl),finite_edge (by omega) e₂ (Nat.le_refl _)⟩

/-- All factorizations of `v=a(k+1)` by eligible distinct factors have the same
    sum, even before a finite cutoff is imposed. -/
theorem critical_product_sums {a k m s : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m = a+k+1) : Represents a s (a*(k+1)) ↔ s=m := by
  have e := (central_edges ha hm hrel).1.represents
  constructor
  · intro es
    have hmin := hm.2 s ((same_component e es).mp hm.1)
    have hmax := Nat.le_of_mul_le_mul_left (min_product es) (by omega : 0 < a)
    omega
  · rintro rfl
    exact e

/-- At `M=a²k`, distinguish the two roles of `v=a(k+1)`: as a product its only
    neighbouring sum is `m`, and as a sum its only neighbouring product is `M`. -/
theorem critical_neighbour_roles {a k m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m = a+k+1) (j : Nat) :
    (Edge a (a*a*k) j (a*(k+1)) ↔ j=m) ∧
    (Edge a (a*a*k) (a*(k+1)) j ↔ j=a*a*k) := by
  obtain ⟨em,ev⟩ := central_edges ha hm hrel
  refine ⟨⟨fun e => (critical_product_sums ha hm hrel).mp e.represents,?_⟩,⟨?_,?_⟩⟩
  · rintro rfl; exact em
  · intro e
    have hmin := min_product e.represents
    have he : a*(k+1)-a = a*k := by rw [Nat.mul_succ]; omega
    rw [he,← Nat.mul_assoc] at hmin
    exact Nat.le_antisymm e.product_mem.2 hmin
  · rintro rfl; exact ev

theorem critical_neighbours {a k m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m = a+k+1) : m < a*(k+1) ∧ a*(k+1) < a*a*k ∧
    ∀ j, Neighbours a (a*a*k) (a*(k+1)) j ↔ j=m ∨ j=a*a*k := by
  obtain ⟨em,ev⟩ := central_edges ha hm hrel
  refine ⟨(strict_endpoints (by omega) em.represents).2,(strict_endpoints (by omega) ev.represents).2,?_⟩
  intro j
  obtain ⟨h₁,h₂⟩ := critical_neighbour_roles ha hm hrel j
  change (_ ∨ _) ↔ _
  rw [h₁,h₂]

/-- At the exact threshold, `(m,a(k+1))` exists and is the unique oriented
    monochromatic edge of the canonical colouring. -/
theorem unique_monochromatic_edge {a k m s w : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m = a+k+1) :
    (Edge a (a*a*k) s w ∧ cutColour a (a*a*k) (K a) s = cutColour a (a*a*k) (K a) w) ↔
    s=m ∧ w=a*(k+1) := by
  have haa := Nat.mul_pos (by omega : 0<a) (by omega : 0<a)
  have hN : a*a*k < a*a*k+a*a := by omega
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨hs,hupper⟩ := (first_band_iff ha hm hrel hN e).mp he
    have hlo := min_product e.represents
    have hsub : s-a = k+1 := by omega
    rw [hsub] at hlo
    rw [Nat.mul_assoc] at hupper
    have hu := Nat.le_of_mul_le_mul_left hupper (by omega : 0<a)
    have hv : a*(k+1) = a*k+a := Nat.mul_succ _ _
    exact ⟨hs,by omega⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨e,ev⟩ := central_edges ha hm hrel
    exact ⟨e,(canonical_iff ha e).mpr ⟨hm.1,⟨_,ev.represents,ev.product_mem.2⟩⟩⟩

/-- At a given sum, a product above the minimum costs at least `s-2a-1` more.
    Increasing the lower factor cutoff from `a` to `a+1` gives this gap. -/
theorem product_gap {a s j : Nat} (e : Represents a s j) :
    j=a*(s-a) ∨ a*(s-a)+(s-2*a-1) ≤ j := by
  obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := e
  by_cases he : x=a
  · left
    rw [he,show a+y-a = y by omega]
  · right
    have hmin := min_product (a := a+1) (s := x+y) (v := x*y) ⟨x,y,by omega,hxy,rfl,rfl⟩
    rw [Nat.add_mul,Nat.one_mul] at hmin
    have hsum : x+y-a = (x+y-(a+1))+1 := by omega
    have hmul : a*(x+y-a) = a*(x+y-(a+1))+a := by rw [hsum,Nat.mul_succ]
    have hgap : a+(x+y-2*a-1) = x+y-(a+1) := by omega
    omega

/-- In the full first window, the product endpoint `w` of every canonical
    monochromatic edge has exactly one neighbour in each role. Even globally,
    its eligible factorizations as a product all have the same sum `m`. -/
theorem first_band_neighbour_roles {a k m N s w : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m=a+k+1) (hN : N < a*a*k+a*a) (e : Edge a N s w)
    (he : cutColour a N (K a) s = cutColour a N (K a) w) :
    (∀ j, Represents a j w ↔ j=m) ∧ (∀ j, Edge a N w j ↔ j=a*(w-a)) := by
  obtain ⟨ks,aw⟩ := (canonical_iff ha e).mp he
  obtain ⟨hs,hR⟩ := (first_band_iff ha hm hrel hN e).mp he
  have hNk : N < a*a*(k+1) := by rwa [Nat.mul_succ]
  have hg := SecondaryLower.component_sum_gt (a := a) (d := 4) (by decide) (by omega) hm.1
  have hv := min_product e.represents
  have hsa : s-a=k+1 := by omega
  rw [hsa] at hv
  have hprod := Nat.le_trans (Nat.mul_le_mul_left a (by omega : a+5 ≤ k+1)) hv
  rw [Nat.mul_add,Nat.mul_comm a 5] at hprod
  have hgap : a*a < w-2*a-1 := by omega
  rw [Nat.mul_succ] at hv
  have hMR : a*a*k ≤ a*(w-a) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left a (by omega)
  constructor
  · intro j
    constructor
    · intro ej
      have kj := (same_component e.represents ej).mp ks
      have hjmin := hm.2 j kj
      have hjmax := overlap hNk ej aw
      omega
    · rintro rfl
      simpa only [hs] using e.represents
  · intro j
    constructor
    · intro ej
      cases product_gap ej.represents with
      | inl h => exact h
      | inr h => have := ej.product_mem.2; omega
    · rintro rfl
      have hlarge := (product_large ha e.represents).2
      exact finite_edge (by omega) ⟨a,w-a,Nat.le_refl _,by omega,by omega,rfl⟩ hR

theorem first_band_neighbours {a k m N s w : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (hrel : m=a+k+1) (hN : N < a*a*k+a*a) (e : Edge a N s w)
    (he : cutColour a N (K a) s = cutColour a N (K a) w) :
    m < w ∧ w < a*(w-a) ∧ ∀ j, Neighbours a N w j ↔ j=m ∨ j=a*(w-a) := by
  obtain ⟨r₁,r₂⟩ := first_band_neighbour_roles ha hm hrel hN e he
  have em := finite_edge (by omega : 2≤a) ((r₁ m).mpr rfl) e.product_mem.2
  have er := (r₂ (a*(w-a))).mpr rfl
  refine ⟨(strict_endpoints (by omega) em.represents).2,(strict_endpoints (by omega) er.represents).2,?_⟩
  intro j
  constructor
  · rintro (ej|ej)
    · exact .inl ((r₁ j).mp ej.represents)
    · exact .inr ((r₂ j).mp ej)
  · rintro (rfl|rfl)
    · exact .inl em
    · exact .inr er

end SumProduct.CriticalCore

#check @SumProduct.CriticalCore.canonical_iff
#check @SumProduct.CriticalCore.first_band_iff
#check @SumProduct.CriticalCore.critical_product_sums
#check @SumProduct.CriticalCore.critical_neighbour_roles
#check @SumProduct.CriticalCore.critical_neighbours
#check @SumProduct.CriticalCore.unique_monochromatic_edge
#check @SumProduct.CriticalCore.first_band_neighbour_roles
#check @SumProduct.CriticalCore.first_band_neighbours
#print axioms SumProduct.CriticalCore.active_iff_min_product
#print axioms SumProduct.CriticalCore.canonical_iff
#print axioms SumProduct.CriticalCore.first_band_iff
#print axioms SumProduct.CriticalCore.critical_product_sums
#print axioms SumProduct.CriticalCore.critical_neighbour_roles
#print axioms SumProduct.CriticalCore.critical_neighbours
#print axioms SumProduct.CriticalCore.unique_monochromatic_edge
#print axioms SumProduct.CriticalCore.product_gap
#print axioms SumProduct.CriticalCore.first_band_neighbour_roles
#print axioms SumProduct.CriticalCore.first_band_neighbours
