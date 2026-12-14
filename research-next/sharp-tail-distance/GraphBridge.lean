import ComponentThreshold
import SharpStep

namespace SharpTailDistance
open SumProduct.Component

/-- Any two sums related by the published adjacency predicate obey the
strict jump bound. The predicate on products may impose an arbitrary cutoff. -/
theorem adj_jump_bound {a D j : Nat} {allow : Nat → Prop}
    (edge : Adj a allow (2*a+D) (2*a+D+j)) : 4*(a*j) < D*D := by
  obtain ⟨_, _, ⟨x, y, hx, hxy, hs, hp⟩, ⟨u, v, hu, huv, ht, hq⟩⟩ := edge
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ v by omega)
  exact strict_jump_bound hx hxy hs.symm (by omega : r+b = D+j) (hp.symm.trans hq)

/-- A rectangle with the smaller inner factor p*(t+j) is an actual edge
of the unrestricted published graph. The target sum is strictly larger. -/
theorem rectangle_adj {a p t j : Nat} (hj : 0 < j) (hcut : a ≤ p*t)
    (horder : p*j < t) :
    let s := (2*p+1)*t + p*j
    s < s+j ∧ Adj a (fun _ => True) s (s+j) := by
  obtain ⟨⟨x, y, hx, hxy, hs, hp⟩, ⟨u, v, hu, huv, ht, hq⟩⟩ :=
    rectangle_reverse hj hcut horder
  exact ⟨by omega, _, trivial,
    ⟨x, y, hx, hxy, hs.symm, hp.symm⟩, ⟨u, v, hu, huv, ht.symm, hq.symm⟩⟩

#print axioms adj_jump_bound
#print axioms rectangle_adj
end SharpTailDistance
