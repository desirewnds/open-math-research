import OddCycleSpectrum

/-! Integer-grid certificates for odd cycles in the original finite graph. -/
namespace OddCycleTransition
open OddCycleSpectrum

def Walk (a N m s t : Nat) : Prop :=
  ∃ f : Nat → Nat, f 0 = s ∧ f m = t ∧ ∀ i, i < m → Adj a N (f i) (f (i+1))

def SimpleOddCycle (a N m : Nat) : Prop :=
  3 ≤ m ∧ m % 2 = 1 ∧ ∃ f : Nat → Nat, f 0 = f m ∧
    (∀ i, i < m → Adj a N (f i) (f (i+1))) ∧
    (∀ i j, i < j → j < m → f i ≠ f j)

private theorem prepend {a N m x y z : Nat} (edge : Adj a N x y)
    (walk : Walk a N m y z) : Walk a N (m+1) x z := by
  obtain ⟨f, start, finish, step⟩ := walk
  refine ⟨fun i => match i with | 0 => x | j+1 => f j, rfl, finish, ?_⟩
  intro i hi
  cases i with
  | zero =>
    change Adj a N x (f 0)
    rw [start]
    exact edge
  | succ j => exact step j (by omega)

private theorem sum_lt {x y : Nat} (hx : 2 ≤ x) (hxy : x < y) : x+y < x*y := by
  have h := Nat.mul_le_mul_right y hx
  rw [Nat.two_mul] at h
  omega

private theorem no_loop {a N x : Nat} (ha : 2 ≤ a) (edge : Adj a N x x) : False := by
  have e : Edge a N x x := Or.elim edge id id
  obtain ⟨_, _, u, v, hu, huv, hs, hp⟩ := e
  have := sum_lt (Nat.le_trans ha hu) huv
  omega

/-- A repeated vertex splits a closed walk into two shorter closed walks. -/
theorem extract_odd {a N m x : Nat} (ha : 2 ≤ a)
    (walk : Walk a N m x x) (odd : m % 2 = 1) :
    ∃ n, n ≤ m ∧ SimpleOddCycle a N n := by
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    obtain ⟨f, start, finish, step⟩ := walk
    have closed := start.trans finish.symm
    have size : 3 ≤ m := by
      apply Classical.byContradiction
      intro h
      have hm : m = 1 := by omega
      subst m
      have e := step 0 (by omega)
      exact no_loop ha (show Adj a N (f 0) (f 0) from by
        change Adj a N (f 0) (f 1) at e
        rw [← closed] at e
        exact e)
    by_cases good : ∀ i j, i < j → j < m → f i ≠ f j
    · exact ⟨m, Nat.le_refl m, size, odd, f, closed, step, good⟩
    simp only [Classical.not_forall, not_imp] at good
    obtain ⟨i, j, hij, hj, impossible⟩ := good
    have same : f i = f j := Classical.byContradiction impossible
    by_cases segment : (j-i) % 2 = 1
    · have w : Walk a N (j-i) (f i) (f i) := by
        refine ⟨fun b => f (i+b), by simp, ?_, ?_⟩
        · change f (i+(j-i)) = f i
          rw [show i+(j-i) = j by omega]
          exact same.symm
        · intro b hb
          exact step (i+b) (by omega)
      obtain ⟨n, hn, cycle⟩ := ih (j-i) (by omega) w segment
      exact ⟨n, by omega, cycle⟩
    · let d := j-i
      let g := fun b => if b ≤ i then f b else f (b+d)
      have right : ∀ b, i ≤ b → g b = f (b+d) := by
        intro b hb
        by_cases eq : b = i
        · subst b
          simpa [g, show i+d = j by unfold d; omega] using same
        · simp [g, show ¬b ≤ i by omega]
      have hd : d = j-i := rfl
      have w : Walk a N (m-d) (f 0) (f 0) := by
        refine ⟨g, by simp [g], ?_, ?_⟩
        · rw [right (m-d) (by omega), show m-d+d = m by omega]
          exact closed.symm
        · intro b hb
          by_cases left : b < i
          · simpa only [g, if_pos (show b ≤ i by omega),
              if_pos (show b+1 ≤ i by omega)] using step b (by omega)
          · rw [right b (by omega), right (b+1) (by omega),
                show b+1+d = b+d+1 by omega]
            exact step (b+d) (by omega)
      obtain ⟨n, hn, cycle⟩ := ih (m-d) (by omega) w (by omega)
      exact ⟨n, by omega, cycle⟩

/-- A factor pair expressed in units of 1/D, with an integer product cap. -/
def Represents (D s p : Nat) : Prop :=
  ∃ x y : Nat, D ≤ x ∧ x < y ∧ x+y = s ∧ x*y = p

/-- k equal-product moves on a common grid. The cap is measured in units of 1/D². -/
inductive Chain (D cap : Nat) : Nat → Nat → Nat → Prop where
  | nil (s) : Chain D cap 0 s s
  | cons {k s t u p} (first : Represents D s p) (second : Represents D t p)
      (le : p ≤ cap) (tail : Chain D cap k t u) : Chain D cap (k+1) s u

theorem scale_edge {a D scale cap s p : Nat}
    (ha : 2 ≤ a) (hs : 0 < scale) (floor : a ≤ scale * D)
    (pair : Represents D s p) (bound : p ≤ cap) :
    Edge a (scale*scale*cap) (scale*s) (scale*scale*p) := by
  obtain ⟨x, y, hx, hxy, rfl, rfl⟩ := pair
  have low := Nat.le_trans floor (Nat.mul_le_mul_left scale hx)
  have strict := Nat.mul_lt_mul_of_pos_left hxy hs
  have sum : scale*x + scale*y = scale*(x+y) := (Nat.mul_add ..).symm
  have prod : scale*x * (scale*y) = scale*scale*(x*y) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have lt := sum_lt (Nat.le_trans ha low) strict
  rw [sum, prod] at lt
  have high := Nat.mul_le_mul_left (scale*scale) bound
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, high⟩,
    scale*x, scale*y, low, strict, sum, prod⟩

theorem lift_chain {a D scale cap k s t : Nat}
    (ha : 2 ≤ a) (hs : 0 < scale) (floor : a ≤ scale * D)
    (chain : Chain D cap k s t) :
    Walk a (scale*scale*cap) (2*k) (scale*s) (scale*t) := by
  induction chain with
  | nil s => exact ⟨fun _ => scale*s, rfl, rfl, by intro i hi; omega⟩
  | cons first second le _ ih =>
    rw [Nat.mul_succ]
    exact prepend (Or.inl (scale_edge ha hs floor first le))
      (prepend (Or.inr (scale_edge ha hs floor second le)) ih)

/-- Here scale = A/D, b = D(z₀−1). The endpoint equation is D zₖ = A b. -/
theorem grid_forces_cycle {a D scale cap k b : Nat}
    (ha : 2 ≤ a) (hs : 0 < scale) (floor : a ≤ scale * D)
    (strict : D < b) (bound : D*b ≤ cap)
    (chain : Chain D cap k (D+b) (scale*D*b)) :
    ∃ n, n ≤ 2*k+1 ∧ SimpleOddCycle a (scale*scale*cap) n := by
  have closing : Represents D (D+b) (D*b) := ⟨D,b,Nat.le_refl _,strict,rfl,rfl⟩
  have e := scale_edge ha hs floor closing bound
  have product : scale*scale*(D*b) = scale*(scale*D*b) := by
    simp only [Nat.mul_assoc]
  rw [product] at e
  exact extract_odd ha (prepend (Or.inr e) (lift_chain ha hs floor chain)) (by omega)

#print axioms extract_odd
#print axioms scale_edge
#print axioms lift_chain
#print axioms grid_forces_cycle

end OddCycleTransition
