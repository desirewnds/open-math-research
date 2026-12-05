import Growth
import SmallThresholds

/-! The square-divisibility statement on the actual finite interval for every positive
parameter. The two independent formalizations package interval witnesses differently.
The equivalence below keeps the same colouring and the same factor pair. -/

namespace ResearchResults

open SumProduct.Component

theorem sameFiniteProblem {a N : Nat} :
    Forces a N ↔ FiniteCorrections.ForcesOn a 1 N := by
  constructor
  · intro h c
    obtain ⟨x, y, hx, hy, ⟨s, hs⟩, ⟨t, ht⟩, hsum, hprod, he⟩ := h c
    change s = x + y at hsum
    change t = x * y at hprod
    subst s
    subst t
    exact ⟨x, y, hx, hy, hs, ht, he⟩
  · intro h c
    obtain ⟨x, y, hx, hy, hs, ht, he⟩ := h c
    exact ⟨x, y, hx, hy, ⟨x+y, hs⟩, ⟨x*y, ht⟩, rfl, rfl, he⟩

/-- The first forcing endpoint is exactly a multiple of a squared. -/
theorem exact_multiple {a : Nat} (ha : 1 ≤ a) :
    ∃ k : Nat, ∀ N, Forces a N ↔ a * a * k ≤ N := by
  by_cases small : a ≤ 31
  · obtain ⟨k, hcut, _⟩ := FiniteCorrections.small_threshold a ha small
    exact ⟨k, fun N => sameFiniteProblem.trans
      ((FiniteCorrections.finite_interval_iff ha).trans (hcut N))⟩
  · obtain ⟨m, _, hcut⟩ := exact_threshold (a := a) (by omega)
    exact ⟨m - a - 1, hcut⟩

theorem square_divides_first_threshold {a : Nat} (ha : 1 ≤ a) :
    ∃ M, FirstForcing a M ∧ a ^ 2 ∣ M := by
  obtain ⟨k, hcut⟩ := exact_multiple ha
  refine ⟨a * a * k, ⟨(hcut _).mpr (Nat.le_refl _), fun N hf => (hcut N).mp hf⟩, k, ?_⟩
  simp [Nat.pow_succ]

/-- The proposed upper bound holds at every parameter in its original domain. -/
theorem first_threshold_le_twice_cube {a M : Nat} (ha : 3 ≤ a) (hf : FirstForcing a M) :
    M ≤ 2 * a ^ 3 := by
  have hpos : 1 ≤ a := by omega
  by_cases small : a ≤ 31
  · obtain ⟨k, hcut, hbound⟩ := FiniteCorrections.small_threshold a hpos small
    have forced : Forces a (a * a * k) := sameFiniteProblem.mpr
      ((FiniteCorrections.finite_interval_iff hpos).mpr ((hcut _).mpr (Nat.le_refl _)))
    calc
      M ≤ a * a * k := hf.2 _ forced
      _ ≤ a * a * (2 * a) := Nat.mul_le_mul_left _ (hbound ha)
      _ = 2 * a ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  · simpa [Nat.pow_succ] using cubic_upper (a := a) (by omega) hf

end ResearchResults

#check @ResearchResults.square_divides_first_threshold
#check @ResearchResults.first_threshold_le_twice_cube
#print axioms ResearchResults.sameFiniteProblem
#print axioms ResearchResults.exact_multiple
#print axioms ResearchResults.square_divides_first_threshold
#print axioms ResearchResults.first_threshold_le_twice_cube
