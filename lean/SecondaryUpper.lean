import Growth

/-! An integer second-order estimate. The cubic band chooses the integer part
    of the real cube root of a/2, without any real-analysis dependency. -/

namespace SumProduct.Component

private theorem twice_next_cube (p : Nat) :
    2*(p+1)^3 = 2*(p*p*p) + 6*(p*p) + 6*p + 2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.add_mul]
  omega

/-- Every a at least 16 has a band with index at least 2. -/
theorem secondary_cube_band (a : Nat) (ha : 16 ≤ a) :
    ∃ p, 2 ≤ p ∧ 2*p^3 ≤ a ∧ a < 2*(p+1)^3 := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases prev : 16 ≤ a
    · obtain ⟨p,hp,hl,hu⟩ := ih prev
      by_cases same : a+1 < 2*(p+1)^3
      · exact ⟨p,hp,by omega,same⟩
      · have growing (n : Nat) : 2*n^3 < 2*(n+1)^3 := by
          rw [twice_next_cube]
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          omega
        have next := growing (p+1)
        exact ⟨p+1,by omega,by omega,by omega⟩
    · have e : a+1 = 16 := by omega
      exact ⟨2,by decide,e ▸ (by decide),e ▸ (by decide)⟩

/-- Finite second-order bound in the band 2p³ ≤ a < 2(p+1)³.
    The leading correction is 3p²a², with an explicit remainder. -/
theorem secondary_upper {a p M : Nat} (ha : 32 ≤ a) (hp : 2 ≤ p)
    (hl : 2*p^3 ≤ a) (hu : a < 2*(p+1)^3) (hf : FirstForcing a M) :
    M ≤ a^3 + a^2*(3*p^2 + 8*p + 4) := by
  have hpos : 0 < p := by omega
  have grow : p*p < p*p*p := by
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (by omega : 1 < p) (Nat.mul_pos hpos hpos)
  have cover := ceil_covers (a := a) (by omega : 1 ≤ p)
  have hh : p*(p+1) < h a p := by
    apply Decidable.byContradiction
    intro hn
    have cap := Nat.mul_le_mul_left p (by omega : h a p ≤ p*(p+1))
    have e : p*(p*(p+1)) = p*p*p + p*p := by
      simp only [Nat.mul_add, Nat.mul_one]
      ac_rfl
    rw [e] at cap
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hl
    omega
  have rounded : p*h a p < a+p := by
    have eq := Nat.mod_add_div (a+p-1) p
    unfold h
    omega
  have hbound : a ≤ p*(2*(p*p)+6*p+7) := by
    rw [twice_next_cube] at hu
    have e : p*(2*(p*p)+6*p+7) = 2*(p*p*p)+6*(p*p)+7*p := by
      simp only [Nat.mul_add]
      ac_rfl
    rw [e]
    omega
  have hceil : h a p ≤ 2*(p*p)+6*p+7 := by
    apply Decidable.byContradiction
    intro hn
    have cap := Nat.mul_le_mul_left p (by omega : (2*(p*p)+6*p+7)+1 ≤ h a p)
    rw [Nat.mul_succ] at cap
    omega
  obtain ⟨m,hm⟩ := first_exists a
  have hb := growth_component_bound ha hm (by omega : 1 ≤ p) hh
  have coefficient : (2*p+1)*h a p = 2*(p*h a p)+h a p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [coefficient] at hb
  have hk : m-a-1 ≤ a+(3*(p*p)+8*p+4) := by omega
  have forced := component_formula ha hm (a*a*(m-a-1))
  calc
    M ≤ a*a*(m-a-1) := hf.2 _ (forced.mpr (Nat.le_refl _))
    _ ≤ a*a*(a+(3*(p*p)+8*p+4)) := Nat.mul_le_mul_left _ hk
    _ = a^3+a^2*(3*p^2+8*p+4) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]

/-- The estimate supplies its own band witness for each genuine cutoff. -/
theorem secondary_upper_exists {a M : Nat} (ha : 32 ≤ a) (hf : FirstForcing a M) :
    ∃ p, 2 ≤ p ∧ 2*p^3 ≤ a ∧ a < 2*(p+1)^3 ∧
      M ≤ a^3+a^2*(3*p^2+8*p+4) := by
  obtain ⟨p,hp,hl,hu⟩ := secondary_cube_band a (by omega)
  exact ⟨p,hp,hl,hu,secondary_upper ha hp hl hu hf⟩

end SumProduct.Component

#check @SumProduct.Component.secondary_upper
#check @SumProduct.Component.secondary_upper_exists
#print axioms SumProduct.Component.secondary_cube_band
#print axioms SumProduct.Component.secondary_upper
#print axioms SumProduct.Component.secondary_upper_exists
