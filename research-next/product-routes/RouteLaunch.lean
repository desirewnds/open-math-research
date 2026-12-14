import RouteFinite
namespace Routes
open SumProduct Component

/-- An explicit first step is required, with a finite suffix up to the tail. -/
def Launch (b a t : Nat) : Prop :=
  ∃ L k r, 0<L ∧ L*L≤t ∧ 2*a ≤ 4*L*k ∧
    (4*L*k-2*a)*(4*L*k-2*a) ≤ a*t ∧ 4*L*k < H a ∧
    Good a b (4*L*k) (8*L*r) ∧ Run a b L (k+2*r)

/-- At coarse precision the allowance may reach the tail already.
    A final explicit edge makes this case nonempty too. -/
theorem last_step {a b t : Nat} (ha : 32≤a) (ba : b≤a)
    (budget : (H a-2*a)*(H a-2*a)≤a*t) (ht : 1≤t) : Launch b a t := by
  obtain ⟨r,lo,hi⟩ : ∃ r, 4*r<2*a ∧ 2*a≤4*r+4 :=
    ⟨(2*a-1)/4,by omega,by omega⟩
  obtain ⟨δ,hδ⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lo)
  have small : δ*δ≤4*4 := Nat.mul_le_mul (by omega) (by omega)
  have close : b*((2*a+4*r)*(2*a+4*r)) ≤
      b*(4*a*(8*r))+4*((2*a+4*r)*(2*a+4*r)) := by
    have lost : (2*a+4*r)*(2*a+4*r) = 4*a*(8*r)+δ*δ := by
      have h1 := congrArg (fun x => x*x) hδ
      change 2*a*(2*a)=(4*r+δ)*(4*r+δ) at h1
      have h2 := congrArg (fun x => x*r) hδ
      change 2*a*r=(4*r+δ)*r at h2
      products
    have ll := Nat.mul_le_mul ba small
    have l2 := Nat.le_mul_of_pos_right a (show 0<a by omega)
    have l3 := Nat.mul_le_mul (by omega : 2*a≤2*a+4*r) (by omega : 2*a≤2*a+4*r)
    have l4 := congrArg (fun x => b*x) lost
    change b*((2*a+4*r)*(2*a+4*r))=b*(4*a*(8*r)+δ*δ) at l4
    products
  have finish : H a ≤ 4*1*(a+r+2*r) := by unfold H; omega
  have early : 4*1*(a+r)<H a := by unfold H; omega
  have fit : 4*1*(a+r)-2*a ≤ H a-2*a := by omega
  refine ⟨1,a+r,r,by decide,ht,by omega,Nat.le_trans (Nat.mul_le_mul fit fit) budget,
    early,⟨by omega,?_,?_⟩,.done _ finish⟩
  · exact ⟨(a+4*r)*(3*a),trivial,⟨a+4*r,3*a,by omega,by omega,by omega,rfl⟩,
      ⟨a,3*(a+4*r),by omega,by omega,by omega,by products⟩⟩
  · rw [show 4*1*(a+r)-2*a=2*a+4*r by omega]
    exact close

theorem escape_launch {a b t : Nat} (ha : 32≤a) (ba : b≤a)
    (esc : Escape b a t) : Launch b a t := by
  obtain ⟨L,k,hl,modulus,base,err,path⟩ := esc ha
  cases path with
  | done k finish =>
    have h : H a-2*a ≤ 4*L*k-2*a := by omega
    have ht := Nat.mul_pos hl hl
    exact last_step ha ba (Nat.le_trans (Nat.mul_le_mul h h) err) (by omega)
  | next k r before step rest =>
    exact ⟨L,k,r,hl,modulus,base,err,before,step,rest⟩

theorem launch_escape {a b t : Nat} (run : Launch b a t) : Escape b a t := by
  obtain ⟨L,k,r,hl,modulus,base,err,before,step,rest⟩ := run
  exact fun _ => ⟨L,k,hl,modulus,base,err,.next _ _ before step rest⟩

theorem threshold_iff_launch {b : Nat} (hb : 8≤b) : FiveHalves ↔ Pointwise (Launch b) := by
  constructor
  · intro h n hn
    obtain ⟨A,hA⟩ := small_pointwise ((threshold_iff_escape hb).mp h) n hn
    refine ⟨A+32+b,?_⟩
    intro a ha
    obtain ⟨t,ht,esc⟩ := hA a (by omega)
    exact ⟨t,ht,escape_launch (by omega) (by omega) esc⟩
  · intro h
    apply power_iff.mpr
    apply pointwise_small (P:=Secondary) secondary_mono
    · intro a
      obtain ⟨m,hm⟩ := first_exists a
      refine ⟨(a*a*(m-a-1)-a*a*a)*(a*a*(m-a-1)-a*a*a),?_⟩
      intro ha
      exact ⟨_,cutoff ha hm,Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))⟩
    intro n hn
    obtain ⟨A,hA⟩ := h n hn
    refine ⟨A,?_⟩
    intro a ha
    obtain ⟨t,ht,launch⟩ := hA a ha
    exact ⟨t,ht,estimate (launch_escape launch)⟩

/-- No uniformity in the relative precision for a fixed input. -/
theorem precision_limit {a b t : Nat} (ha : 1≤a) (run : Launch b a t) :
    b ≤ 4*((H a-2*a)*(H a-2*a)) := by
  obtain ⟨L,k,r,_,_,_,_,before,move,_⟩ := run
  obtain ⟨hj,adj,hb⟩ := move
  have strict := strict_envelope ha hj adj
  have lower := Nat.mul_le_mul_left b (Nat.succ_le_of_lt strict)
  rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at lower
  have inc : 4*L*k-2*a ≤ H a-2*a := by omega
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_left 4 (Nat.mul_le_mul inc inc))

theorem thin_gap {b r : Nat} (hr : 1≤r) (hb : r+1≤b) :
    Consecutive b (r*r) ((r+1)*(r+1)) := by
  refine ⟨square_member _ hr,square_member _ (by omega),by products,?_⟩
  rintro m ⟨d,e,hd,ord,ratio,eq⟩ hm
  have h := Nat.mul_le_mul_left d ord
  have hlt := lt_sq (by omega : d*d<(r+1)*(r+1))
  have equal : e=d := by
    by_cases hne : d+1≤e
    · have lo := Nat.mul_le_mul_left b hne
      products
    · omega
  rw [eq,equal]
  exact Nat.mul_le_mul (by omega) (by omega)

end Routes

#print axioms Routes.last_step
#print axioms Routes.escape_launch
#print axioms Routes.launch_escape
#print axioms Routes.threshold_iff_launch
#print axioms Routes.precision_limit
#print axioms Routes.thin_gap
