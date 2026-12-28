import Minimum
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem contract {n e q Q t : Int} (ht : 0<t) (l : Q ≤ t*t*t*q)
    (g : Bound (t*n) (t*t*e) Q) : Bound n e q := by
  intro d b k f pos lo hi u v
  obtain ⟨eq,ed⟩ := homogen n e q d b k f t
  have cmp := Int.mul_le_mul_of_nonneg_left hi (show 0≤t by omega)
  have x := g (t*d) (t*b) k (t*t*f) (Int.mul_pos ht pos)
    (Int.mul_nonneg (by omega) lo) cmp
    (by rw [ed,←Int.mul_neg];exact Int.mul_le_mul_of_nonneg_left u (nn t))
    (by rw [ed];exact Int.mul_le_mul_of_nonneg_left v (nn t))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos ht ht) ht)
  rw [Int.mul_zero,←eq]
  unfold gap energy at x ⊢
  omega

theorem blowRow {n e q : Nat} (h : Row n e 3 q) (t : Nat) :
    Row (t*n) (t^2*e) 3 (t^3*q) := by
  obtain ⟨G,sz,e1,q1⟩ := h
  refine ⟨⟨G.rel, blow t G.w⟩,?_,?_,?_⟩
  · exact (blowLen _ _).trans (congrArg (t*·) sz)
  · change c G.rel (blow t G.w) 2=_
    rw [growCount,e1]
  · change c G.rel (blow t G.w) 3=_
    rw [growCount,q1]

theorem multiplyGrid {n t : Nat} (ht : 1≤t) :
    t^2*B n 2 ≤ B (t*n) 2 ∧ B (t*n) 2 ≤ t^2*B n 2 + t^2*n := by
  have f := congrArg (fun z => t^2*z) (tri n)
  dsimp only at f
  rw [Nat.mul_add,show t^2*(2*B n 2)=2*(t^2*B n 2) by ac_rfl,
    show t^2*(n*n)=t*n*(t*n) by rw [Nat.pow_two];ac_rfl] at f
  have := tri (t*n)
  have p := Nat.mul_le_mul_right n (show t≤t^2 by rw [Nat.pow_two];simpa using Nat.mul_le_mul_left t ht)
  omega

theorem minScale {n E t : Nat} (hn : 2≤n) (valid : E≤B n 2) (ht : 1≤t) :
    bottom (t*n) (t^2*E) ≤ t^3*bottom n E ∧
    t^3*bottom n E ≤ bottom (t*n) (t^2*E)+t^3*(3*n) := by
  have nt : 2≤t*n := Nat.le_trans hn (by simpa using Nat.mul_le_mul_right n ht)
  have cap := Nat.le_trans (Nat.mul_le_mul_left (t^2) valid) (multiplyGrid ht).1
  obtain ⟨h,f⟩ := minSpec nt cap
  refine ⟨f _ (blowRow (minSpec hn valid).1 t),?_⟩
  obtain ⟨i,a,b,u,r,p,pa⟩ := findPoint hn valid
  let Q := bottom (t*n) (t^2*E)
  let q := Q/t^3+1
  have div := Nat.mod_add_div Q (t^3)
  have rem := Nat.mod_lt Q (show 0<t^3 from Nat.pow_pos ht)
  have ceil : Q≤t^3*q ∧ t^3*q≤Q+t^3 := by
    unfold q
    rw [Nat.mul_succ]
    generalize Q%t^3=j at div rem
    generalize t^3*(Q/t^3)=s at div ⊢
    omega
  have step (m : Nat) : Bound ((m:Int)*n) ((m:Int)*m*E) ((m:Int)*m*m*q) := by
    have mul : (Q:Int)≤(t:Int)*t*t*q := by
      have z := Int.ofNat_le.mpr ceil.1
      rw [show t^3=t*t*t by rw [Nat.pow_succ,Nat.pow_two],Int.ofNat_mul,Int.ofNat_mul,Int.ofNat_mul] at z
      exact z
    apply contract (t:=t) (Q:=(m:Int)*m*m*Q) (by omega)
    · rw [show (t:Int)*t*t*((m:Int)*m*m*q)=(m:Int)*m*m*((t:Int)*t*t*q) by ac_rfl]
      exact Int.mul_le_mul_of_nonneg_left mul (Int.mul_nonneg (nn m) (by omega))
    have z := scaleRow h m
    rw [Nat.pow_two,Int.ofNat_mul,Int.ofNat_mul,Int.ofNat_mul] at z
    rw [show (t:Int)*((m:Int)*n)=(m:Int)*((t:Int)*n) by ac_rfl,
      show (t:Int)*t*((m:Int)*m*E)=(m:Int)*m*((t:Int)*t*E) by ac_rfl]
    unfold Q;rw [Nat.pow_two];exact z
  have est := pointBound p pa step
  have minimal := (minSpec hn valid).2 _ (pointRow p 0)
  change bottom n E ≤ elem (a::b::u) 3-r*elem u 1 at minimal
  have sub : elem (a::b::u) 3-r*elem u 1 ≤ q+2*n := Nat.sub_le_iff_le_add.mpr (by omega)
  have y := Nat.mul_le_mul_left (t^3) (Nat.le_trans minimal sub)
  rw [Nat.mul_add] at y
  have c := ceil.2
  have := Nat.mul_le_mul_left (t^3) (show 1+2*n≤3*n by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  change _ ≤ Q+_
  omega

end GP.Tri
