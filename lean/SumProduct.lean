import Lean

/-! Finite two-colour sum--product forcing, using only the Lean distribution. -/

namespace SumProduct

/-- The two colours of a point are represented by `Bool`. All observed sums and products
    in this predicate lie in the finite interval (and are positive when `a ≥ 2`). -/
def Avoids (a N : Nat) (c : Nat → Bool) : Prop :=
  ∀ x y, a ≤ x → x < y → x + y ≤ N → x * y ≤ N → c (x + y) ≠ c (x * y)

def Monochromatic (a N : Nat) (c : Nat → Bool) : Prop :=
  ∃ x y, a ≤ x ∧ x < y ∧ x + y ≤ N ∧ x * y ≤ N ∧ c (x + y) = c (x * y)

def h (a p : Nat) := (a + p - 1) / p
def T (a p : Nat) := h a p + p
def B (a p : Nat) := p * (T a p + p)
def D (p : Nat) := (p + 1) * (p + 1) - p * p
def L (a p : Nat) :=
  p * T a p + (p + 1) * ((p + 1) + ((p + 1) * (T a p + p)) / p + 1)

theorem ceil_covers {a p : Nat} (hp : 1 ≤ p) : a ≤ p * h a p := by
  unfold h
  have hmod := Nat.mod_lt (a + p - 1) (by omega : 0 < p)
  have hdiv := Nat.mod_add_div (a + p - 1) p
  omega

theorem shift_value (p : Nat) : D p = p + p + 1 := by
  simp only [D, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem envelope_pos {a p : Nat} (hp : 1 ≤ p) : 1 ≤ B a p := by
  unfold B T
  exact Nat.mul_pos (by omega) (by omega)

private theorem sum_le_product {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    x + y ≤ x * y := by
  have ex : x = (x - 2) + 2 := by omega
  have ey : y = (y - 2) + 2 := by omega
  conv => rhs; rw [ex, ey]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_two, Nat.two_mul] <;> omega

private theorem two_colours {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Two admissible splittings of the same product force equality of the colours of
    their sums. The sum bounds are derived from the product bound. -/
theorem factor_swap {a N x y r s : Nat} {c : Nat → Bool} (ha : 2 ≤ a)
    (hc : Avoids a N c) (hx : a ≤ x) (hxy : x < y) (hr : a ≤ r) (hrs : r < s)
    (hprod : x * y = r * s) (hN : x * y ≤ N) : c (x + y) = c (r + s) := by
  have hN' : r * s ≤ N := hprod ▸ hN
  have h₁ := hc x y hx hxy (Nat.le_trans (sum_le_product (by omega) (by omega)) hN) hN
  have h₂ := hc r s hr hrs (Nat.le_trans (sum_le_product (by omega) (by omega)) hN') hN'
  rw [← hprod] at h₂
  exact two_colours h₁ h₂

/-- An explicit Euclidean-division construction of the congruence representative. -/
theorem representation {p H U n : Nat}
    (hthreshold : p * (H + p) + (p + 1) * U ≤ n) :
    ∃ t u, H ≤ t ∧ t ≤ H + p ∧ U ≤ u ∧ n = p * t + (p + 1) * u := by
  let q := p + 1
  let s := (n + H + p) % q
  let m := (n + H + p) / q
  let t := H + p - s
  have hs : s < q := Nat.mod_lt _ (by dsimp [q]; omega)
  have hdecomp : s + q * m = n + H + p := Nat.mod_add_div _ _
  have htlo : H ≤ t := by dsimp [t, q] at *; omega
  have hthi : t ≤ H + p := by dsimp [t]; omega
  have hnt : n + t = q * m := by dsimp [t, q] at *; omega
  have hpterm := Nat.mul_le_mul_left p hthi
  have hqt : q * t = p * t + t := by simp [q, Nat.add_mul]
  have hqtle : q * t ≤ q * m := by omega
  have htm : t ≤ m := Nat.le_of_mul_le_mul_left hqtle (by dsimp [q]; omega)
  let u := m - t
  have htu : t + u = m := by dsimp [u]; omega
  have hscale := congrArg (fun k : Nat => q * k) htu
  change q * (t + u) = q * m at hscale
  rw [Nat.mul_add] at hscale
  have hrep : n = p * t + q * u := by omega
  have hU : q * U ≤ q * u := by change p * (H + p) + q * U ≤ n at hthreshold; omega
  exact ⟨t, u, htlo, hthi,
    Nat.le_of_mul_le_mul_left hU (by dsimp [q]; omega), hrep⟩

private theorem floor_successor {m p : Nat} (hp : 1 ≤ p) : m < p * (m / p + 1) := by
  have hm := Nat.mod_lt m (by omega : 0 < p)
  have hd := Nat.mod_add_div m p
  rw [Nat.mul_succ]
  omega

/-- The product bound `B*n ≤ N` suffices for all four admissible factor pairs. The
    positive gap condition uses `v = u - q` to avoid truncated subtraction. -/
theorem swap_step {a N p q t v top n : Nat} {c : Nat → Bool}
    (ha : 2 ≤ a) (hc : Avoids a N c) (hpq : p ≤ q)
    (hat : a ≤ p * t) (htop : t ≤ top)
    (hgap : q * (t + p) < p * v) (hn : n = p * t + q * (v + q))
    (hN : (p * (top + p)) * n ≤ N) :
    c n = c (n - (q * q - p * p)) := by
  let u := v + q
  have hu : v ≤ u := by dsimp [u]; omega
  have hn' : n = p * t + q * u := hn
  have htp : t ≤ t + p := by omega
  have hptqt := Nat.mul_le_mul_right t hpq
  have hpqtp := Nat.mul_le_mul_right (t + p) hpq
  have hptp := Nat.mul_le_mul_left p htp
  have hqtp := Nat.mul_le_mul_left q htp
  have hpvu := Nat.mul_le_mul_left p hu
  have hqvu := Nat.mul_le_mul_left q hu
  have hpqv := Nat.mul_le_mul_right v hpq
  have h1 : p * t < q * u := by omega
  have h2 : q * t < p * u := by omega
  have h3 : p * (t + p) < q * v := by omega
  have hat2 : a ≤ q * t := by omega
  have hat3 : a ≤ p * (t + p) := by omega
  have hat4 : a ≤ q * (t + p) := by omega
  have htB := Nat.mul_le_mul_left p (Nat.add_le_add_right htop p)
  have hprod1 : (p * t) * (q * u) ≤ N := Nat.le_trans
    (Nat.mul_le_mul (by omega : p * t ≤ p * (top + p)) (by omega : q * u ≤ n)) hN
  have hprod2 : (p * (t + p)) * (q * v) ≤ N := Nat.le_trans
    (Nat.mul_le_mul htB (by omega : q * v ≤ n)) hN
  have e₁ := factor_swap ha hc hat h1 hat2 h2 (by ac_rfl) hprod1
  have e₂ := factor_swap ha hc hat3 h3 hat4 hgap (by ac_rfl) hprod2
  have hw : q * t + p * u = q * (t + p) + p * v := by
    simp only [u, Nat.mul_add, Nat.mul_comm p q]
    omega
  have hp2 := Nat.mul_le_mul hpq hpq
  have hshift : p * (t + p) + q * v = n - (q * q - p * p) := by
    rw [Nat.mul_add] at hn
    rw [Nat.mul_add]
    omega
  calc
    c n = c (p * t + q * u) := congrArg c hn'
    _ = c (q * t + p * u) := e₁
    _ = c (q * (t + p) + p * v) := congrArg c hw
    _ = c (p * (t + p) + q * v) := e₂.symm
    _ = c (n - (q * q - p * p)) := congrArg c hshift

theorem period_mul {a p n N : Nat} {c : Nat → Bool} (ha : 2 ≤ a) (hp : 1 ≤ p)
    (hc : Avoids a N c) (hlo : L a p ≤ n) (hN : B a p * n ≤ N) :
    c n = c (n - D p) := by
  let q := p + 1
  let M := q * (T a p + p)
  change p * (h a p + p) + (p + 1) * (q + M / p + 1) ≤ n at hlo
  obtain ⟨t, u, htlo, hthi, hU, hn⟩ := representation hlo
  let v := u - q
  have hqU : q ≤ q + M / p + 1 :=
    Nat.le_trans (Nat.le_add_right q (M / p)) (Nat.le_succ _)
  have huv : v + q = u := Nat.sub_add_cancel (Nat.le_trans hqU hU)
  have hv : M / p + 1 ≤ v := by omega
  have h1 : q * (t + p) ≤ M := Nat.mul_le_mul_left q (Nat.add_le_add_right hthi p)
  have h2 := floor_successor (m := M) hp
  have h3 := Nat.mul_le_mul_left p hv
  have hgap : q * (t + p) < p * v := by omega
  have hat := Nat.le_trans (ceil_covers (a := a) hp) (Nat.mul_le_mul_left p htlo)
  exact swap_step ha hc (by dsimp [q]; omega : p ≤ q) hat hthi hgap
    (by rw [huv]; exact hn) hN

/-- The period asserted on the closed interval `[L, floor(N/B)]`. -/
theorem period {a p n N : Nat} {c : Nat → Bool} (ha : 2 ≤ a) (hp : 1 ≤ p)
    (hc : Avoids a N c) (hlo : L a p ≤ n) (hhi : n ≤ N / B a p) :
    c n = c (n - D p) := by
  have hi := Nat.mul_le_mul_left (B a p) hhi
  have hd := Nat.mod_add_div N (B a p)
  exact period_mul ha hp hc hlo (by omega)

private theorem iterate {a p N s : Nat} {c : Nat → Bool} (ha : 2 ≤ a) (hp : 1 ≤ p)
    (hc : Avoids a N c) (hs : L a p ≤ s) (k : Nat)
    (hN : B a p * (s + D p * k) ≤ N) : c (s + D p * k) = c s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at hN ⊢
    have hstep := period_mul ha hp hc (by omega : L a p ≤ s + (D p * k + D p)) hN
    have hsub : s + (D p * k + D p) - D p = s + D p * k := by omega
    rw [hsub] at hstep
    exact hstep.trans (ih (Nat.le_trans (Nat.mul_le_mul_left (B a p) (by omega)) hN))

/-- Any two chosen multiples satisfying the indicated inequalities force a witness
    in the original strict-factor problem by the bound `B(a,p)*x*y`. -/
theorem forces_at_multiples {a p x y : Nat} (c : Nat → Bool) (ha : 2 ≤ a) (hp : 1 ≤ p)
    (hx : a ≤ x) (hxy : x < y) (hs : L a p ≤ x + y) (hdx : D p ∣ x) (hdy : D p ∣ y) :
    Monochromatic a (B a p * (x * y)) c := by
  apply Classical.byContradiction
  intro hn
  have hc : Avoids a (B a p * (x * y)) c := by
    intro i j hi hij hsum hprod heq
    exact hn ⟨i, j, hi, hij, hsum, hprod, heq⟩
  have hd : 0 < D p := by rw [shift_value]; omega
  obtain ⟨r, hr⟩ := hdx
  obtain ⟨s, hsy⟩ := hdy
  have hsum : x + y ≤ x * y := sum_le_product (by omega) (by omega)
  have h1 : x + y = D p * (r + s) := by rw [Nat.mul_add, ← hr, ← hsy]
  have h2 : x * y = D p * (r * y) := by rw [← Nat.mul_assoc, ← hr]
  have horder : r + s ≤ r * y := Nat.le_of_mul_le_mul_left (by simpa only [← h1, ← h2] using hsum) hd
  let k := r * y - (r + s)
  have hk : r + s + k = r * y := by dsimp [k]; omega
  have he : (x + y) + D p * k = x * y := by rw [h1, ← Nat.mul_add, hk, ← h2]
  have hcolour := iterate ha hp hc hs k (by rw [he]; exact Nat.le_refl _)
  rw [he] at hcolour
  have hpN : x * y ≤ B a p * (x * y) := by
    simpa using Nat.mul_le_mul_right (x * y) (envelope_pos (a := a) hp)
  exact hc x y hx hxy (Nat.le_trans hsum hpN) hpN hcolour.symm

/-- Points of the finite interval `[1,N]`, with membership carried in the type. -/
abbrev Point (N : Nat) := { i : Nat // 1 ≤ i ∧ i ≤ N }

def FiniteMonochromatic (a N : Nat) (c : Point N → Bool) : Prop :=
  ∃ x y, a ≤ x ∧ x < y ∧ ∃ s t : Point N,
    s.val = x + y ∧ t.val = x * y ∧ c s = c t

private def extend {N : Nat} (c : Point N → Bool) (n : Nat) : Bool :=
  if hn : 1 ≤ n ∧ n ≤ N then c ⟨n, hn⟩ else false

private theorem restrict_witness {a N : Nat} (ha : 2 ≤ a) {c : Point N → Bool}
    (h : Monochromatic a N (extend c)) : FiniteMonochromatic a N c := by
  obtain ⟨x, y, hx, hxy, hs, ht, he⟩ := h
  have hs' : 1 ≤ x + y ∧ x + y ≤ N := ⟨by omega, hs⟩
  have ht' : 1 ≤ x * y ∧ x * y ≤ N := ⟨Nat.mul_pos (by omega) (by omega), ht⟩
  exact ⟨x, y, hx, hxy, ⟨x + y, hs'⟩, ⟨x * y, ht'⟩, rfl, rfl,
    by simpa only [extend, dif_pos hs', dif_pos ht'] using he⟩

theorem finite_forces_at_multiples {a p x y : Nat} (c : Point (B a p * (x * y)) → Bool)
    (ha : 2 ≤ a) (hp : 1 ≤ p) (hx : a ≤ x) (hxy : x < y)
    (hs : L a p ≤ x + y) (hdx : D p ∣ x) (hdy : D p ∣ y) :
    FiniteMonochromatic a (B a p * (x * y)) c :=
  restrict_witness ha (forces_at_multiples (extend c) ha hp hx hxy hs hdx hdy)

theorem shift_below_threshold {a p : Nat} (hp : 1 ≤ p) : D p < L a p := by
  let q := p + 1
  let k := (q * (T a p + p)) / p
  have ht : 0 < T a p := by unfold T; omega
  have hpt := Nat.mul_pos (by omega : 0 < p) ht
  have hq : q * q ≤ q * (q + k + 1) :=
    Nat.mul_le_mul_left q (Nat.le_trans (Nat.le_add_right q k) (Nat.le_succ _))
  change q * q - p * p < p * T a p + q * (q + k + 1)
  calc
    q * q - p * p ≤ q * q := Nat.sub_le _ _
    _ ≤ q * (q + k + 1) := hq
    _ < p * T a p + q * (q + k + 1) := by omega

/-- The source and target of the closed-interval period are both genuine finite
    points. The finite colouring is used only at its own domain. -/
theorem finite_period {a p n N : Nat} (c : Point N → Bool) (ha : 2 ≤ a) (hp : 1 ≤ p)
    (hc : ¬ FiniteMonochromatic a N c) (hlo : L a p ≤ n) (hhi : n ≤ N / B a p) :
    ∃ s t : Point N, s.val = n ∧ t.val = n - D p ∧ c s = c t := by
  have avoid : Avoids a N (extend c) := by
    intro x y hx hxy hs ht he
    exact hc (restrict_witness ha ⟨x, y, hx, hxy, hs, ht, he⟩)
  have he := period ha hp avoid hlo hhi
  have hBn := Nat.mul_le_mul_left (B a p) hhi
  have hdv := Nat.mod_add_div N (B a p)
  have hsmall : n ≤ B a p * n := by
    simpa using Nat.mul_le_mul_right n (envelope_pos (a := a) hp)
  have hd := shift_below_threshold (a := a) hp
  have hn : 1 ≤ n ∧ n ≤ N := by constructor <;> omega
  have hn' : 1 ≤ n - D p ∧ n - D p ≤ N := by constructor <;> omega
  exact ⟨⟨n, hn⟩, ⟨n - D p, hn'⟩, rfl, rfl,
    by simpa only [extend, dif_pos hn, dif_pos hn'] using he⟩

end SumProduct
