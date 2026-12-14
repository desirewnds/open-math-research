import Std

/-! Lifetimes of physical equal-product witnesses as the minimum factor varies.
    The predicate `window a s` can express an arbitrary real ceiling on integral
    sums. Only its persistence as `a` increases is assumed in the hull results. -/

namespace WitnessIntervals

def target (b c a : Nat) : Nat := (b + 1) * a + c

def WindowMonotone (window : Nat → Nat → Prop) : Prop :=
  ∀ {a u s}, a ≤ u → window a s → window u s

def sumAllowed (window : Nat → Nat → Prop) (b c s a : Nat) : Prop :=
  window a s ∧ s < target b c a

/-- A physical witness retains its product and inner sum across parameters. -/
def inner (P s : Nat) : Prop :=
  ∃ x y : Nat, 0 < x ∧ x < y ∧ x * y = P ∧ x + y = s

def outside (b c P a : Nat) : Prop :=
  ∃ A B : Nat, a ≤ A ∧ A < B ∧ A * B = P ∧ target b c a ≤ A + B

def physical (window : Nat → Nat → Prop) (b c P s a : Nat) : Prop :=
  0 < a ∧ sumAllowed window b c s a ∧
  (∃ x y : Nat, a ≤ x ∧ x < y ∧ x * y = P ∧ x + y = s) ∧ outside b c P a

private theorem target_mono {b c a u : Nat} (h : a ≤ u) :
    target b c a ≤ target b c u :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (b + 1) h) c

private theorem allowed_mono {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {a u b c s : Nat} (h : a ≤ u) (at_a : sumAllowed window b c s a) :
    sumAllowed window b c s u :=
  ⟨mono h at_a.1, Nat.lt_of_lt_of_le at_a.2 (target_mono h)⟩

private theorem outside_downward {b c P a u : Nat} (h : a ≤ u)
    (at_u : outside b c P u) : outside b c P a := by
  obtain ⟨A, B, hA, hAB, product, reaches⟩ := at_u
  exact ⟨A, B, Nat.le_trans h hA, hAB, product, Nat.le_trans (target_mono h) reaches⟩

/-- On a positive hyperbola, the factor pair with larger sum has the smaller
    first factor. The argument allows the inner factors to be in either order. -/
theorem outside_factor_lt {x y A B : Nat} (hx : 0 < x) (hAB : A ≤ B)
    (product : x * y = A * B) (sums : x + y < A + B) : A < x := by
  apply Nat.lt_of_not_ge
  intro h
  let u := A - x
  let v := B - x
  have hA : x + u = A := by dsimp [u]; omega
  have hB : x + v = B := by dsimp [v]; omega
  have rectangle : x * (x + u + v) + u * v = (x + u) * (x + v) := by
    simp only [Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm u x]
    ac_rfl
  have equ : x * (x + u + v) + u * v = x * y := calc
    _ = (x + u) * (x + v) := rectangle
    _ = A * B := by rw [hA, hB]
    _ = x * y := product.symm
  have hprod : x * (x + u + v) ≤ x * y := by omega
  have := Nat.le_of_mul_le_mul_left hprod hx
  omega

/-- The same product and a larger outer sum force the lower bound on the inner
    factors. In particular, one can reconstruct a witness from a fixed inner
    representation and the outside test alone once its inner sum is allowed. -/
theorem physical_iff {window : Nat → Nat → Prop} {b c P s a : Nat} :
    physical window b c P s a ↔
      0 < a ∧ sumAllowed window b c s a ∧ inner P s ∧ outside b c P a := by
  constructor
  · rintro ⟨positive, allowed, ⟨x, y, hx, hxy, hp, hs⟩, outer⟩
    exact ⟨positive, allowed, ⟨x, y, by omega, hxy, hp, hs⟩, outer⟩
  · rintro ⟨positive, allowed, ⟨x, y, hx, hxy, hp, hs⟩, outer⟩
    obtain ⟨A, B, hA, hAB, hout, reaches⟩ := outer
    have cmp := outside_factor_lt hx (Nat.le_of_lt hAB) (hp.trans hout.symm)
      (Nat.lt_of_lt_of_le (hs ▸ allowed.2) reaches)
    exact ⟨positive, allowed, ⟨x, y, by omega, hxy, hp, hs⟩,
      ⟨A, B, hA, hAB, hout, reaches⟩⟩

/-- A single outside pair at the last parameter and the sum restrictions at
    the first parameter characterize a joint hit at both endpoints. The old
    target comparison remains strict, including when the window is wide. -/
theorem endpoint_test {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {b c P s l u : Nat} (order : l ≤ u) :
    (physical window b c P s l ∧ physical window b c P s u) ↔
    (0 < l ∧ sumAllowed window b c s l ∧ inner P s ∧ outside b c P u) := by
  constructor
  · rintro ⟨leftHit, rightHit⟩
    obtain ⟨positive, allowed, represented, _⟩ := physical_iff.mp leftHit
    exact ⟨positive, allowed, represented, rightHit.2.2.2⟩
  · rintro ⟨positive, allowed, represented, outer⟩
    exact ⟨physical_iff.mpr ⟨positive, allowed, represented, outside_downward order outer⟩,
      physical_iff.mpr ⟨by omega, allowed_mono mono order allowed, represented, outer⟩⟩

/-- When the old window already lies strictly below the old target, the old
    window test is sufficient for the sum restriction at both endpoints. -/
theorem subtarget_endpoint_test {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {b c P s l u : Nat} (order : l ≤ u) (below : window l s → s < target b c l) :
    (physical window b c P s l ∧ physical window b c P s u) ↔
      (0 < l ∧ window l s ∧ inner P s ∧ outside b c P u) := by
  rw [endpoint_test (window := window) (b := b) (c := c) (P := P) (s := s) mono order]
  constructor
  · rintro ⟨positive, allowed, represented, outer⟩
    exact ⟨positive, allowed.1, represented, outer⟩
  · rintro ⟨positive, inside, represented, outer⟩
    exact ⟨positive, ⟨inside, below inside⟩, represented, outer⟩

/-- Equivalently one can count new-parameter witnesses using the old window.
    For a ceiling `R(a) + w` this uses width `w - (R(u) - R(l))` at `u`. -/
theorem joint_iff_new_at_old_window {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {b c P s l u : Nat} (positive : 0 < l) (order : l ≤ u) :
    (physical window b c P s l ∧ physical window b c P s u) ↔
      s < target b c l ∧ physical (fun _ t => window l t) b c P s u := by
  constructor
  · rintro ⟨leftHit, newPos, newAllowed, newInner, newOuter⟩
    exact ⟨leftHit.2.1.2, newPos, ⟨leftHit.2.1.1, newAllowed.2⟩, newInner, newOuter⟩
  · rintro ⟨oldStrict, newHit⟩
    obtain ⟨_, newAllowed, represented, outer⟩ := physical_iff.mp newHit
    exact (endpoint_test (window := window) mono order).mpr
      ⟨positive, ⟨newAllowed.1, oldStrict⟩, represented, outer⟩

theorem between_hits {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {b c P s l a u : Nat} (leftHit : physical window b c P s l)
    (rightHit : physical window b c P s u) (left : l ≤ a) (right : a ≤ u) :
    physical window b c P s a := by
  obtain ⟨positive, allowed, represented, _⟩ := physical_iff.mp leftHit
  exact physical_iff.mpr ⟨by omega, allowed_mono mono left allowed, represented,
    outside_downward right rightHit.2.2.2⟩

/-- A set of observation times containing its two extrema has the same joint
    witness condition as the complete integer interval between the extrema. -/
theorem observations_iff_hull {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {b c P s l u : Nat} {observed : Nat → Prop} (first : observed l) (last : observed u)
    (bounds : ∀ {a}, observed a → l ≤ a ∧ a ≤ u) :
    (∀ a, observed a → physical window b c P s a) ↔
      (∀ a, l ≤ a → a ≤ u → physical window b c P s a) := by
  constructor
  · intro h a ha hu
    exact between_hits mono (h l first) (h u last) ha hu
  · intro h a ha
    exact h a (bounds ha).1 (bounds ha).2

/-- The parameter cutoff supplied by the factor `A` of a fixed product. The
    truncated subtraction gives zero when its outside sum lies below `c`. -/
def factorCutoff (b c P A : Nat) : Nat :=
  if A ∣ P ∧ A < P / A then min A ((A + P / A - c) / (b + 1)) else 0

private def maxThrough (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxThrough f n) (f (n + 1))

/-- Maximum of the outer cutoffs over all positive factors, with empty maximum zero. -/
def rightEndpoint (b c P : Nat) : Nat := maxThrough (factorCutoff b c P) P

private theorem le_maxThrough_iff {f : Nat → Nat} {a n : Nat} (ha : 0 < a) :
    a ≤ maxThrough f n ↔ ∃ j, 0 < j ∧ j ≤ n ∧ a ≤ f j := by
  induction n with
  | zero =>
    constructor
    · intro h
      change a ≤ 0 at h
      exact False.elim (Nat.not_le_of_gt ha h)
    · rintro ⟨j, hj, hn, _⟩
      exact False.elim (Nat.not_le_of_gt hj hn)
  | succ n ih =>
    constructor
    · intro h
      have either : a ≤ maxThrough f n ∨ a ≤ f (n + 1) := by
        change a ≤ max (maxThrough f n) (f (n + 1)) at h
        rcases Nat.le_total (maxThrough f n) (f (n + 1)) with cmp | cmp
        · exact Or.inr ((Nat.max_eq_right cmp) ▸ h)
        · exact Or.inl ((Nat.max_eq_left cmp) ▸ h)
      rcases either with prior | now
      · obtain ⟨j, hj, hn, bound⟩ := ih.mp prior
        exact ⟨j, hj, Nat.le_trans hn (Nat.le_succ _), bound⟩
      · exact ⟨n + 1, Nat.succ_pos _, Nat.le_refl _, now⟩
    · rintro ⟨j, hj, hn, bound⟩
      change a ≤ max (maxThrough f n) (f (n + 1))
      rcases Nat.lt_or_eq_of_le hn with smaller | same
      · have prior := ih.mpr ⟨j, hj, Nat.le_of_lt_succ smaller, bound⟩
        exact Nat.le_trans prior (Nat.le_max_left _ _)
      · subst j
        exact Nat.le_trans bound (Nat.le_max_right _ _)

private theorem le_sum_cutoff_iff {b c a total : Nat} (ha : 0 < a) :
    a ≤ (total - c) / (b + 1) ↔ target b c a ≤ total := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos b), Nat.mul_comm a (b + 1)]
  unfold target
  constructor
  · intro h
    have feasible : c ≤ total := by
      apply Nat.le_of_not_gt
      intro rev
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt rev)] at h
      exact (Nat.not_le_of_gt (Nat.mul_pos (Nat.succ_pos b) ha)) h
    exact Nat.add_le_of_le_sub feasible h
  · exact Nat.le_sub_of_add_le

/-- The outside constraint is exactly the initial segment through the largest
    cutoff. Every positive parameter through that maximum can use an outside
    pair attaining it, even if other outside pairs also qualify. -/
theorem outside_iff_le_rightEndpoint {b c P a : Nat} (ha : 0 < a) :
    outside b c P a ↔ a ≤ rightEndpoint b c P := by
  constructor
  · rintro ⟨A, B, hA, hAB, product, reaches⟩
    have posA : 0 < A := by omega
    have posB : 0 < B := by omega
    have divisor : A ∣ P := ⟨B, product.symm⟩
    have partner : P / A = B := by rw [← product, Nat.mul_div_cancel_left B posA]
    have boundA : A ≤ P := product ▸ Nat.le_mul_of_pos_right A posB
    apply (le_maxThrough_iff ha).mpr
    refine ⟨A, posA, boundA, ?_⟩
    simp only [factorCutoff, divisor, partner, hAB, and_self, ↓reduceIte]
    exact Nat.le_min.mpr ⟨hA, (le_sum_cutoff_iff ha).mpr reaches⟩
  · intro endBound
    obtain ⟨A, posA, _, cutoff⟩ := (le_maxThrough_iff ha).mp endBound
    unfold factorCutoff at cutoff
    split at cutoff
    · rename_i h
      obtain ⟨hA, limit⟩ := Nat.le_min.mp cutoff
      exact ⟨A, P / A, hA, h.2, (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h.1),
        (le_sum_cutoff_iff ha).mp limit⟩
    · exact False.elim (Nat.not_le_of_gt ha cutoff)

/-- One outside pair simultaneously realizes the target crossing for all
    positive parameters up to the product's right endpoint. -/
theorem common_outside_pair {b c P : Nat} (nonempty : 0 < rightEndpoint b c P) :
    ∃ A B : Nat, A < B ∧ A * B = P ∧
      ∀ a, a ≤ rightEndpoint b c P → a ≤ A ∧ target b c a ≤ A + B := by
  obtain ⟨A, B, hA, hAB, product, reaches⟩ :=
    (outside_iff_le_rightEndpoint nonempty).mpr (Nat.le_refl _)
  exact ⟨A, B, hAB, product, fun _ bound =>
    ⟨Nat.le_trans bound hA, Nat.le_trans (target_mono bound) reaches⟩⟩

/-- The first positive allowed parameter, clipped at one past the right end
    when the sum never enters the window before that end. Counting through
    the last forbidden time makes the empty lifetime explicit. -/
def leftEndpoint (window : Nat → Nat → Prop) [DecidableRel window] (b c P s : Nat) : Nat :=
  maxThrough (fun j => if window j s ∧ s < target b c j then 0 else j)
    (rightEndpoint b c P) + 1

private theorem le_iff_allowed {window : Nat → Nat → Prop} [DecidableRel window]
    (mono : WindowMonotone window) {b c P s a : Nat} (ha : 0 < a)
    (bound : a ≤ rightEndpoint b c P) :
    leftEndpoint window b c P s ≤ a ↔ sumAllowed window b c s a := by
  let score := fun j => if window j s ∧ s < target b c j then 0 else j
  change maxThrough score (rightEndpoint b c P) + 1 ≤ a ↔ sumAllowed window b c s a
  constructor
  · intro first
    by_cases ok : window a s ∧ s < target b c a
    · exact ok
    · have prior := (le_maxThrough_iff (f := score) ha).mpr
          (show ∃ j, 0 < j ∧ j ≤ rightEndpoint b c P ∧ a ≤ score j from
            ⟨a, ha, bound, by simp [score, ok]⟩)
      exact False.elim (Nat.not_lt_of_ge prior first)
  · intro allowed
    apply Nat.le_of_not_gt
    intro late
    have h : a ≤ maxThrough score (rightEndpoint b c P) := by omega
    obtain ⟨j, _, _, weight⟩ := (le_maxThrough_iff ha).mp h
    by_cases ok : window j s ∧ s < target b c j
    · have zeroWeight : score j = 0 := if_pos ok
      rw [zeroWeight] at weight
      exact Nat.not_le_of_gt ha weight
    · have j_ge : a ≤ j := by simpa [score, ok] using weight
      exact ok (allowed_mono mono j_ge allowed)

/-- An exact closed integer interval, including the case in which its left
    endpoint exceeds its right endpoint. The right endpoint depends only on
    the product. A comparison with a real-valued window may use classical
    decidability or supply its own decision procedure. -/
theorem lifetime_interval {window : Nat → Nat → Prop} [DecidableRel window]
    (mono : WindowMonotone window) {b c P s a : Nat} :
    physical window b c P s a ↔
      inner P s ∧ leftEndpoint window b c P s ≤ a ∧ a ≤ rightEndpoint b c P := by
  constructor
  · intro hit
    obtain ⟨positive, allowed, represented, outer⟩ := physical_iff.mp hit
    have bound := (outside_iff_le_rightEndpoint positive).mp outer
    exact ⟨represented, (le_iff_allowed mono positive bound).mpr allowed, bound⟩
  · rintro ⟨represented, first, bound⟩
    have positive : 0 < a := by unfold leftEndpoint at first; omega
    exact physical_iff.mpr ⟨positive, (le_iff_allowed mono positive bound).mp first,
      represented, (outside_iff_le_rightEndpoint positive).mpr bound⟩

/-- Every nonempty lifetime for a product reaches the same final parameter. -/
theorem hit_at_rightEndpoint {window : Nat → Nat → Prop} (mono : WindowMonotone window)
    {b c P s a : Nat} (hit : physical window b c P s a) :
    physical window b c P s (rightEndpoint b c P) := by
  obtain ⟨positive, allowed, represented, outer⟩ := physical_iff.mp hit
  have bound := (outside_iff_le_rightEndpoint positive).mp outer
  have positiveEnd : 0 < rightEndpoint b c P := by omega
  exact physical_iff.mpr ⟨positiveEnd, allowed_mono mono bound allowed, represented,
    (outside_iff_le_rightEndpoint positiveEnd).mpr (Nat.le_refl _)⟩

/-- For ordinary upper ceilings the supports are nested in the inner sum. -/
theorem smaller_sum_persists {window : Nat → Nat → Prop}
    (down : ∀ {a s t}, s ≤ t → window a t → window a s) {b c P s t a : Nat}
    (sums : s ≤ t) (represented : inner P s) (hit : physical window b c P t a) :
    physical window b c P s a := by
  obtain ⟨positive, allowed, _, outer⟩ := physical_iff.mp hit
  exact physical_iff.mpr ⟨positive, ⟨down sums allowed.1, Nat.lt_of_le_of_lt sums allowed.2⟩,
    represented, outer⟩

#print axioms outside_factor_lt
#print axioms physical_iff
#print axioms endpoint_test
#print axioms subtarget_endpoint_test
#print axioms joint_iff_new_at_old_window
#print axioms between_hits
#print axioms observations_iff_hull
#print axioms outside_iff_le_rightEndpoint
#print axioms common_outside_pair
#print axioms lifetime_interval
#print axioms hit_at_rightEndpoint
#print axioms smaller_sum_persists

end WitnessIntervals
