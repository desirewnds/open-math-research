import Std

/-! Finite rectangle counts for a monotone map and its last-level inverse.
The hypotheses below concern only the two observed lattice corners. -/

namespace CrossingIncrements

/-- Sum the weights of the integers in the half-open interval [base, base + length). -/
def intervalSum (base : Int) (weight : Int → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => intervalSum base weight n + weight (base + (n : Int))

def cell (lower upper x : Int) : Nat :=
  if lower ≤ x ∧ x < upper then 1 else 0

private theorem sum_eq_on {base : Int} {f g : Int → Nat} (n : Nat)
    (agree : ∀ x, base ≤ x → x < base + (n : Int) → f x = g x) :
    intervalSum base f n = intervalSum base g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intervalSum]
    rw [ih (fun x hx hl => agree x hx (by omega)), agree (base + (n : Int)) (by omega) (by omega)]

private theorem sum_zero (base : Int) (n : Nat) :
    intervalSum base (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intervalSum, ih]

private theorem sum_add (base : Int) (f g : Int → Nat) (n : Nat) :
    intervalSum base (fun x => f x + g x) n =
        intervalSum base f n + intervalSum base g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intervalSum, ih]
    omega

/-- The unit-cell count with arbitrary clipping and possibly reversed cutoffs. -/
theorem count_interval (base lower upper : Int) (n : Nat) :
    intervalSum base (cell lower upper) n =
      (min (base + (n : Int)) upper - max base lower).toNat := by
  induction n with
  | zero =>
    simp only [intervalSum, Int.ofNat_zero, Int.add_zero]
    omega
  | succ n ih =>
    rw [intervalSum, ih]
    unfold cell
    split <;> omega

/-- Finite double counting with no sign or monotonicity assumption on the cells. -/
theorem sum_rectangle (a₀ s₀ : Int) (A S : Nat) (w : Int → Int → Nat) :
    intervalSum a₀ (fun a => intervalSum s₀ (w a) S) A =
        intervalSum s₀ (fun s => intervalSum a₀ (fun a => w a s) A) S := by
  induction A with
  | zero => exact (sum_zero s₀ S).symm
  | succ A ih =>
    simp only [intervalSum]
    rw [ih, sum_add]

/-- Two inverse tests at opposite corners give the same lattice strip,
including the half-open conventions at a plateau or a skipped level. -/
theorem strip_iff {B F : Int → Int} {a s n k : Int}
    (first : B a ≤ s ↔ a ≤ F s)
    (later : B (a + n) ≤ s + k ↔ a + n ≤ F (s + k)) :
    (B a ≤ s ∧ s < B (a + n) - k) ↔
      (F (s + k) - n + 1 ≤ a ∧ a < F s + 1) := by
  omega

private theorem cell_eq {B F : Int → Int} {a s n k : Int}
    (first : B a ≤ s ↔ a ≤ F s)
    (later : B (a + n) ≤ s + k ↔ a + n ≤ F (s + k)) :
    cell (B a) (B (a + n) - k) s = cell (F (s + k) - n + 1) (F s + 1) a := by
  have equiv := strip_iff first later
  by_cases inside : B a ≤ s ∧ s < B (a + n) - k
  · simp [cell, inside, equiv.mp inside]
  · have outside : ¬(F (s + k) - n + 1 ≤ a ∧ a < F s + 1) :=
      fun h => inside (equiv.mpr h)
    unfold cell
    rw [if_neg inside, if_neg outside]

/-- Exact finite positive-part identity clipped on both axes.
The two inverse tests need only hold within the displayed rectangle. -/
theorem clipped_increment_duality (B F : Int → Int) (a₀ s₀ n k : Int) (A S : Nat)
    (inverse : ∀ a, a₀ ≤ a → a < a₀ + (A : Int) →
      ∀ s, s₀ ≤ s → s < s₀ + (S : Int) →
      (B a ≤ s ↔ a ≤ F s) ∧ (B (a + n) ≤ s + k ↔ a + n ≤ F (s + k))) :
    intervalSum a₀ (fun a =>
        (min (s₀ + (S : Int)) (B (a + n) - k) - max s₀ (B a)).toNat) A =
      intervalSum s₀ (fun s =>
        (min (a₀ + (A : Int)) (F s + 1) - max a₀ (F (s + k) - n + 1)).toNat) S := by
  calc
    _ = intervalSum a₀ (fun a => intervalSum s₀ (cell (B a) (B (a + n) - k)) S) A :=
      sum_eq_on A (fun a _ _ => (count_interval s₀ (B a) (B (a + n) - k) S).symm)
    _ = intervalSum s₀ (fun s => intervalSum a₀ (fun a => cell (B a) (B (a+n)-k) s) A) S :=
      sum_rectangle a₀ s₀ A S (fun a s => cell (B a) (B (a+n)-k) s)
    _ = intervalSum s₀ (fun s => intervalSum a₀ (cell (F (s+k)-n+1) (F s+1)) A) S := by
      apply sum_eq_on S
      intro s hs hu
      apply sum_eq_on A
      intro a ha hv
      obtain ⟨h₁,h₂⟩ := inverse a ha hv s hs hu
      exact cell_eq h₁ h₂
    _ = _ := sum_eq_on S (fun s _ _ => count_interval a₀ (F (s+k)-n+1) (F s+1) A)

/-- Outer eligibility of the reflected factorization of n * (b * (n+k)).
The order and c ≤ k hypotheses are explicit, including at lag zero. -/
theorem reflected_outer_cutoff {b c n k j : Nat} (ordered : n + k < b * n) (shift : c ≤ k) :
    ((n+k) * (b*n) = n * (b*(n+k)) ∧
      n+j ≤ n+k ∧ n+k < b*n ∧ (b+1)*(n+j)+c ≤ (n+k)+b*n) ↔
      j ≤ (k-c)/(b+1) := by
  have same : (n+k) * (b*n) = n * (b*(n+k)) := by ac_rfl
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos b)]
  simp only [same, true_and, ordered, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  rw [Nat.mul_succ, Nat.mul_comm j b]
  omega

/-- A witness is active at U consecutive sites up to and including the switch,
then at V further sites. Count placements at lag r with the switch between them. -/
theorem placements_across_switch (U V r : Nat) :
    intervalSum 0 (cell ((U : Int) - r) ((U : Int) + V - r)) U =
        (U + V - r) - (U - r) - (V - r) := by
  rw [count_interval]
  omega

#print axioms count_interval
#print axioms sum_rectangle
#print axioms strip_iff
#print axioms clipped_increment_duality
#print axioms reflected_outer_cutoff
#print axioms placements_across_switch

end CrossingIncrements
