import RouteEquivalence
namespace Routes

def Balanced (b m : Nat) : Prop :=
  ∃ d e, 0<d ∧ d≤e ∧ b*e ≤ (b+1)*d ∧ m=d*e

def Consecutive (b y z : Nat) : Prop :=
  Balanced b y ∧ Balanced b z ∧ y<z ∧ ∀ m, Balanced b m → m<z → m≤y

/-- The maximum COMPLETE consecutive gap below X is at most X^(1/n).
    There is no moving divisor window in this definition. -/
def MaximumGaps (b : Nat) : Prop :=
  ∀ n : Nat, 1≤n → ∃ A : Nat, ∀ X : Nat, A≤X →
    ∀ y z, Consecutive b y z → z≤X → (z-y)^n ≤ X

theorem square_member {d : Nat} (b : Nat) (hd : 0<d) : Balanced b (d*d) :=
  ⟨d,d,hd,Nat.le_refl _,Nat.mul_le_mul_right d (by omega),rfl⟩

theorem neighbours {x : Nat} (b : Nat) (hx : 1≤x) :
    ∃ y z, Consecutive b y z ∧ y≤x ∧ x<z := by
  have pred (k m : Nat) (hd : x-m=k) (hm : m≤x) (h : Balanced b m) :
      ∃ y, Balanced b y ∧ y≤x ∧ ∀ u, Balanced b u → u≤x → u≤y := by
    induction k using Nat.strongRecOn generalizing m with
    | ind k ih =>
      by_cases ex : ∃ u, Balanced b u ∧ u≤x ∧ m<u
      · obtain ⟨u,hu,hux,hm'⟩ := ex
        exact ih (x-u) (by omega) u rfl hux hu
      refine ⟨m,h,hm,?_⟩
      intro u hu hux
      by_cases le : u≤m
      · exact le
      · exact False.elim (ex ⟨u,hu,hux,by omega⟩)
  have succ (m : Nat) (hm : x<m) (h : Balanced b m) :
      ∃ z, Balanced b z ∧ x<z ∧ ∀ u, Balanced b u → u<z → u≤x := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases ex : ∃ u, Balanced b u ∧ u<m ∧ x<u
      · obtain ⟨u,hu,hum,hl⟩ := ex
        exact ih u hum hl hu
      refine ⟨m,h,hm,?_⟩
      intro u hu hum
      by_cases le : u≤x
      · exact le
      · exact False.elim (ex ⟨u,hu,hum,by omega⟩)
  obtain ⟨y,hy,h1,hmax⟩ := pred _ (1*1) rfl hx (square_member b (by decide))
  have bound := Nat.le_mul_of_pos_right (x+1) (by omega : 0<x+1)
  obtain ⟨z,hz,h2,hmin⟩ := succ ((x+1)*(x+1)) (by omega) (square_member b (by omega))
  exact ⟨y,z,⟨hy,hz,by omega,fun u hu hl => hmax u hu (hmin u hu hl)⟩,h1,h2⟩

theorem maximum_iff {b : Nat} : MaximumGaps b ↔ ProductGaps b := by
  constructor
  · intro g n hn
    obtain ⟨A,hA⟩ := g (2*n) (by omega)
    refine ⟨A+1,?_⟩
    intro x hx
    obtain ⟨y,z,adj,l,r⟩ := neighbours b (by omega : 1≤x)
    have bound := hA z (by omega) y z adj (Nat.le_refl _)
    obtain ⟨d,e,hd,order,ratio,eq⟩ := adj.1
    refine ⟨d,e,hd,order,ratio,by omega,?_⟩
    apply Nat.le_trans (Nat.pow_le_pow_left (by omega : x-d*e≤z-y) n)
    by_cases small : z-y≤1
    · have := Nat.pow_le_pow_left small n
      rw [Nat.one_pow] at this
      omega
    have grow : z-y ≤ (z-y)^n := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<z-y) hn
    have hh := Nat.mul_le_mul_right ((z-y)^n) (by omega : 2≤(z-y)^n)
    rw [show 2*n=n+n by omega,Nat.pow_add] at bound
    omega
  · intro g n hn
    obtain ⟨A,hA⟩ := g (2*n) (by omega)
    refine ⟨(A+2)^n,?_⟩
    intro X hx y z adj hz
    by_cases small : z-y≤A+2
    · exact Nat.le_trans (Nat.pow_le_pow_left small _) hx
    obtain ⟨d,e,hd,order,ratio,lo,hi⟩ := hA (z-1) (by omega)
    have h := adj.2.2.2 _ ⟨d,e,hd,order,ratio,rfl⟩ (by omega)
    have k := Nat.mul_le_mul_right (z-1-d*e) (show 2≤z-1-d*e by omega)
    have v : z-y ≤ (z-1-d*e)^2 := by
      rw [Nat.pow_succ,Nat.pow_one]
      omega
    rw [Nat.pow_mul] at hi
    exact Nat.le_trans (Nat.pow_le_pow_left v n) (by omega)

theorem threshold_iff_maximum {b : Nat} (hb : 1≤b) : FiveHalves ↔ MaximumGaps b :=
  (threshold_iff_products hb).trans maximum_iff.symm

end Routes

#print axioms Routes.square_member
#print axioms Routes.neighbours
#print axioms Routes.maximum_iff
#print axioms Routes.threshold_iff_maximum
