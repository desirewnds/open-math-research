import RouteMaximum
namespace Routes
open SumProduct Component

def Prefix (b X g : Nat) : Prop :=
  ∀ y z, Consecutive b y z → z≤X → z-y≤g

theorem next_square {x : Nat} (hx : 1≤x) : ∃ r, 1≤r ∧ x<r*r ∧ r*r≤4*x := by
  by_cases tiny : x<4
  · exact ⟨2,by decide,by omega,by omega⟩
  obtain ⟨r,hr,l,u⟩ := lower_root 2 x (by decide) (by omega)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at l u
  have h := Nat.mul_le_mul (show r+1≤2*r by omega) (show r+1≤2*r by omega)
  exact ⟨r+1,by omega,u,by products⟩

theorem prefix_hit {a b g : Nat} (hb : 1≤b) (hg : 2≤g) (h : Prefix b (12*a) g) :
    ∀ x, x≤3*a → Covers x g := by
  intro x bound hx
  obtain ⟨y,z,adj,l,r⟩ := neighbours b hx
  obtain ⟨u,hu,low,high⟩ := next_square hx
  have cap : z≤12*a := by
    by_cases bad : u*u<z
    · have := adj.2.2.2 _ (square_member b hu) bad
      omega
    · omega
  have gap := h y z adj cap
  obtain ⟨d,e,hd,ord,ratio,eq⟩ := adj.1
  have k : e ≤ d*2 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have := Nat.mul_le_mul_right d hb
    products
  exact ⟨d,e,hd,ord,Nat.le_trans k (Nat.mul_le_mul_left _ hg),by omega,by omega⟩

theorem quantitative {a g b C : Nat} (ha : 32≤a) (hg : 4≤g)
    (hb : 8≤b) (hc : 144*b≤C) (hf : fac (2*(16*b)) ≤ C)
    (cover : ∀ x, x≤3*a → Covers x g) :
    ∃ U, U*U ≤ 1024*(cost C*cost C)*g^3 ∧ Escape b a U ∧
      ∃ M, FirstForcing a M ∧ (M-a^3)^4 ≤ (a^5)^2*(1024*(cost C*cost C)*g^3) := by
  obtain ⟨h,hh,low,high⟩ := next_square (show 1≤g by omega)
  have rail := construct_rail hb (by omega : 0<g) hc hf (Nat.le_of_lt low) cover
  have hp : 0<cost C*h^3 := by
    have hC : 0<C := by omega
    unfold cost
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hC hC))
      (Nat.mul_pos hC hC)) (Nat.pow_pos hh)
  have esc := start_bound hp rail
  obtain ⟨U,eq⟩ : ∃ U, U=4*(cost C*h^3) := ⟨_,rfl⟩
  rw [←eq] at esc
  have hu : U*U ≤ 1024*(cost C*cost C)*g^3 := by
    rw [eq]
    generalize cost C = B
    have h1 := Nat.mul_le_mul_left (B*B) (Nat.pow_le_pow_left high 3)
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
    products
  obtain ⟨M,hM,h2⟩ := estimate esc ha
  refine ⟨U,hu,esc,M,hM,?_⟩
  rw [show a^3=a*a*a by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]]
  have h3 := Nat.mul_le_mul h2 h2
  have h4 := Nat.mul_le_mul_left (a^5*a^5) hu
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_succ _ 1,Nat.pow_one,
      Nat.pow_succ _ 1,Nat.pow_one]
  products

theorem from_maximum {a g b C i : Nat} (ha : 32≤a) (hg : 4≤g)
    (hb : 8≤b) (hc : 144*b≤C) (hf : fac (2*(16*b)) ≤ C)
    (hi : 1≤i) (gap : Prefix i (12*a) g) :
    ∃ U, U*U ≤ 1024*(cost C*cost C)*g^3 ∧ Escape b a U ∧
      ∃ M, FirstForcing a M ∧ (M-a^3)^4 ≤ (a^5)^2*(1024*(cost C*cost C)*g^3) :=
  quantitative ha hg hb hc hf (prefix_hit hi (by omega) gap)


theorem gap_bound {i X t : Nat} (hi : 1≤i) (ht : 1≤t)
    (cover : ∀ x, x≤X → Covers x t) :
    Prefix i X ((i+1)*(windowCost (2*i+2)*(t*t))+1) := by
  intro y z adj hz
  obtain ⟨U,eq⟩ : ∃ U, U = windowCost (2*i+2)*(t*t) := ⟨_,rfl⟩
  rw [←eq]
  by_cases sm : z-1 ≤ (i+1)*U
  · omega
  have bound := place (u:=2*i+1) (v:=2*i+2) (w:=2*i+2) (x:=z-1)
    (by omega) (by omega) (by omega) ht (fun x hx => cover x (by omega))
  rw [←eq] at bound
  have big := Nat.le_mul_of_pos_left U (show 0<i+1 by omega)
  rcases bound with h|⟨d,e,hd,he,l,r,lo,near⟩
  · omega
  obtain ⟨le,ge⟩ := close_ratio hi hd l r lo near (by omega)
  have bal : Balanced i (d*e) := by
    by_cases ord : d≤e
    · exact ⟨d,e,hd,ord,le,rfl⟩
    · exact ⟨e,d,he,by omega,ge,Nat.mul_comm d e⟩
  have h := adj.2.2.2 _ bal (by omega)
  omega

theorem gaps_from_threshold {i X T : Nat} (hi : 1≤i) (ht : 1≤T)
    (profile : ∀ a, a≤X → Secondary a T) :
    Prefix i X ((i+1)*(windowCost (2*i+2)*((4096*T)*(4096*T)))+1) :=
  gap_bound hi (by omega : 1≤4096*T) (fun _ hx =>
    cover_of_threshold ht (fun a ha => profile a (Nat.le_trans ha hx)))

end Routes

#print axioms Routes.next_square
#print axioms Routes.prefix_hit
#print axioms Routes.quantitative
#print axioms Routes.from_maximum
#print axioms Routes.gap_bound
#print axioms Routes.gaps_from_threshold
