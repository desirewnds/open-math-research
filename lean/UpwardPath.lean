import ComponentThreshold

/-! A residue certificate for a strict upward edge and the resulting tail upper bound. -/

namespace SumProduct.UpwardPath

open Component

private theorem same_remainder {s b p : Nat} (hp : 0 < p) (hb : b ≤ s)
    (he : s%p = b%p) : s = b+p*((s-b)/p) := by
  have hs := Nat.mod_add_div s p
  have hb' := Nat.mod_add_div b p
  have hscale : p*(b/p) ≤ p*(s/p) := by omega
  have hq : b/p ≤ s/p := Nat.le_of_mul_le_mul_left hscale hp
  let k := s/p - b/p
  have hk : b/p + k = s/p := by dsimp [k]; omega
  have hdiv := congrArg (fun i : Nat => p*i) hk
  change p*(b/p+k) = p*(s/p) at hdiv
  rw [Nat.mul_add] at hdiv
  have hsub : s-b = p*k := by omega
  rw [hsub,Nat.mul_div_cancel_left k hp]
  omega

/-- At `s=2a+D`, the residue and strict spare room produce the explicit increment
    `v`. Both factorizations have unequal entries, all at least `a`. -/
theorem upward_edge {a D s p t : Nat} (hs : s = 2*a+D) (hp : 1 ≤ p) (ht : 1 ≤ t)
    (hcut : a ≤ p*t) (hroom : 2*(p*t-a)+2*t < D) (hres : t%p = s%p) :
    ∃ v, v=(s-(2*p+1)*t)/p ∧ 0<v ∧ t<p*v ∧ s=(2*p+1)*t+p*v ∧
      Adj a (fun _ => True) s (s+v) := by
  let b := (2*p+1)*t
  have he : b = t+p*(2*t) := by
    simp only [b,Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.one_mul]; omega
  have he' : b = p*t+p*t+t := by
    simp only [b,Nat.two_mul,Nat.add_mul,Nat.one_mul]
  have hbt : b+t < s := by omega
  have hmod : s%p = b%p := by rw [he,Nat.add_mul_mod_self_left]; exact hres.symm
  let v := (s-b)/p
  have hrep : s = b+p*v := same_remainder (by omega) (by omega) hmod
  have hsep : t < p*v := by omega
  have hv : 0 < v := by
    by_cases hz : v=0
    · rw [hz,Nat.mul_zero] at hsep; omega
    · exact Nat.pos_of_ne_zero hz
  have hinner : (p+1)*t < p*(t+v) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega
  have houter : p*t < (p+1)*(t+v) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega
  have hcut' := Nat.le_trans hcut (Nat.mul_le_mul_right t (Nat.le_succ p))
  have hin : s = (p+1)*t + p*(t+v) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega
  have hout : s+v = p*t + (p+1)*(t+v) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega
  have hprod : ((p+1)*t)*(p*(t+v)) = (p*t)*((p+1)*(t+v)) := by ac_rfl
  exact ⟨v,rfl,hv,hsep,hrep, (p*t)*((p+1)*(t+v)),trivial,
    ⟨(p+1)*t,p*(t+v),hcut',hinner,hin,hprod.symm⟩,
    ⟨p*t,(p+1)*(t+v),hcut,houter,hout,rfl⟩⟩

/-- Strict ascent at every point below an integer target produces a finite path
    to that target or above it. Overshoots are allowed. -/
theorem finite_escape {a L top s : Nat} {allow : Nat → Prop} (hs : L ≤ s)
    (step : ∀ x, L ≤ x → x < top → ∃ y, x < y ∧ Adj a allow x y) :
    ∃ y, top ≤ y ∧ Path a allow s y := by
  have go (d x : Nat) (hd : top-x=d) (hx : L ≤ x) : ∃ y, top ≤ y ∧ Path a allow x y := by
    induction d using Nat.strongRecOn generalizing x with
    | ind d ih =>
      by_cases hdone : top ≤ x
      · exact ⟨x,hdone,.refl _⟩
      · obtain ⟨z,hz,e⟩ := step x hx (by omega)
        obtain ⟨y,hy,path⟩ := ih (top-z) (by omega) z rfl (by omega)
        exact ⟨y,hy,.step e path⟩
  exact go _ s rfl hs

theorem ascent_to_component {a L s : Nat} (ha : 32 ≤ a) (hs : L ≤ s)
    (step : ∀ x, L ≤ x → x < H a → ∃ y, x < y ∧ Adj a (fun _ => True) x y) :
    K a s := by
  obtain ⟨y,hy,path⟩ := finite_escape hs step
  exact path.trans (tail_in_K ha hy)

def Certificate (a s : Nat) : Prop :=
  ∃ p t, 1 ≤ p ∧ 1 ≤ t ∧ a ≤ p*t ∧ 2*(p*t-a)+2*t < s-2*a ∧ t%p = s%p

theorem certificates_to_component {a B s : Nat} (ha : 32 ≤ a) (hs : 2*a+B ≤ s)
    (cert : ∀ x, 2*a+B ≤ x → x < H a → Certificate a x) : K a s := by
  apply ascent_to_component ha hs
  intro x hx hxH
  obtain ⟨p,t,hp,ht,hcut,hroom,hres⟩ := cert x hx hxH
  obtain ⟨v,_,hv,_,_,edge⟩ := upward_edge (D := x-2*a) (by omega) hp ht hcut hroom hres
  exact ⟨x+v,by omega,edge⟩

theorem first_upper {a B m : Nat} (ha : 32 ≤ a) (hm : IsFirst a m)
    (cert : ∀ x, 2*a+B ≤ x → x < H a → Certificate a x) : m ≤ 2*a+B :=
  hm.2 _ (certificates_to_component ha (Nat.le_refl _) cert)

theorem forcing_upper {a B N : Nat} (ha : 32 ≤ a)
    (cert : ∀ x, 2*a+B ≤ x → x < H a → Certificate a x)
    (hN : a*a*(a+B-1) ≤ N) : Forces a N := by
  obtain ⟨m,hm⟩ := first_exists a
  have hm' := first_upper ha hm cert
  exact (component_formula ha hm N).mpr (Nat.le_trans
    (Nat.mul_le_mul_left _ (by omega : m-a-1 ≤ a+B-1)) hN)

/-- A positive near-product `db=k+r` produces a strict upward edge on multiples of
    four. The increments of the two sides in the factor rectangle are `2` and `4r`. -/
theorem quadruple_edge {a d b k r p t : Nat} (hdb : d*b = k+r) (hb : b = t+2*r)
    (hp : p+1 = 2*d) (hcut : a ≤ p*t) (_ht : 0<t) (_hr : 0<r) (hsep : 2*t < 4*p*r) :
    Adj a (fun _ => True) (4*k) (4*k+8*r) := by
  have scale (n : Nat) : p*n+n = 2*(d*n) := by
    calc p*n+n = (p+1)*n := by rw [Nat.add_mul,Nat.one_mul]
         _ = (2*d)*n := congrArg (fun i : Nat => i*n) hp
         _ = 2*(d*n) := Nat.mul_assoc _ _ _
  have hpₜ := scale t
  have hpᵣ := scale r
  have hk : d*t+2*(d*r) = k+r := by
    rw [hb,Nat.mul_add] at hdb
    rwa [show d*(2*r) = 2*(d*r) by ac_rfl] at hdb
  have hbase : 4*k = 2*(p*t)+2*t+4*(p*r) := by omega
  have hpr : p*(4*r) = 4*(p*r) := by ac_rfl
  rw [Nat.mul_assoc 4 p r] at hsep
  have hinner : (p+2)*t < p*(t+4*r) := by
    rw [Nat.add_mul p 2 t,Nat.mul_add p t (4*r),hpr]; omega
  have houter : p*t < (p+2)*(t+4*r) := by
    rw [Nat.add_mul p 2 (t+4*r),Nat.mul_add p t (4*r),hpr]; omega
  have hs : 4*k = (p+2)*t+p*(t+4*r) := by
    rw [Nat.add_mul p 2 t,Nat.mul_add p t (4*r),hpr]; omega
  have hS : 4*k+8*r = p*t+(p+2)*(t+4*r) := by
    rw [Nat.add_mul p 2 (t+4*r),Nat.mul_add p t (4*r),hpr]; omega
  have hcut' := Nat.le_trans hcut (Nat.mul_le_mul_right t (by omega : p ≤ p+2))
  exact ⟨(p*t)*((p+2)*(t+4*r)),trivial,
    ⟨(p+2)*t,p*(t+4*r),hcut',hinner,hs,by ac_rfl⟩,
    ⟨p*t,(p+2)*(t+4*r),hcut,houter,hS,rfl⟩⟩

end SumProduct.UpwardPath

#check @SumProduct.UpwardPath.upward_edge
#check @SumProduct.UpwardPath.finite_escape
#check @SumProduct.UpwardPath.ascent_to_component
#check @SumProduct.UpwardPath.first_upper
#check @SumProduct.UpwardPath.forcing_upper
#check @SumProduct.UpwardPath.quadruple_edge
#print axioms SumProduct.UpwardPath.upward_edge
#print axioms SumProduct.UpwardPath.finite_escape
#print axioms SumProduct.UpwardPath.ascent_to_component
#print axioms SumProduct.UpwardPath.certificates_to_component
#print axioms SumProduct.UpwardPath.first_upper
#print axioms SumProduct.UpwardPath.forcing_upper
#print axioms SumProduct.UpwardPath.quadruple_edge
