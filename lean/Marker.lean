import Ground
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


theorem extendLevel (n E k : Nat) (hn : 10≤n) (hi : E+20*n≤B n 2)
    (start : k*(n*n)<(k+1)*(2*E)) :
    ∃ i, k≤i ∧ i+2 ≤ n ∧ i*(n*n) ≤ (i+1)*(2*E) ∧ (i+2)*(2*E) ≤ (i+1)*(n*n) := by
  have eg := tri n
  have no : ¬top n (n-1) E := by
    unfold top
    rw [Nat.sub_add_cancel (by omega : 1≤n)]
    have h := Nat.mul_lt_mul_of_pos_left (show 2*E<n*n-n by omega) (by omega : 0<n)
    have d : n*(n*n-n)=(n-1)*(n*n) := by
      have m := Nat.mul_le_mul_left n (show 1≤n by omega)
      rw [Nat.mul_one] at m
      rw [Nat.mul_sub_left_distrib,Nat.mul_sub_right_distrib,Nat.one_mul]
    omega
  obtain ⟨i,idx,l,r⟩ := sector no
  refine ⟨i,?_,by omega,l,r⟩
  apply Classical.byContradiction
  intro small
  have le := Nat.mul_le_mul_right (n*n-2*E) (show i+1≤k by omega)
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at le
  have b := Nat.mul_le_mul_left (i+1) (show 2*E≤n*n by omega)
  have g := Nat.mul_le_mul_left k (show 2*E≤n*n by omega)
  rw [Nat.succ_mul (i+1)] at r
  rw [Nat.succ_mul] at start
  omega

theorem vanish (u : Word) (j : Nat) (small : u.length<j) : elem u j=0 := by
  induction u generalizing j with
  | nil => cases j with | zero => omega | succ _ => rfl
  | cons a u ih =>
    rw [List.length_cons] at small
    cases j with
    | zero => omega
    | succ j => rw [elemStep,ih _ (by omega),ih _ (by omega),Nat.mul_zero]

theorem balancedLevel {n k a E : Nat} {u : Word} (s : Stage n k a 0 u)
    (edge : (k+1)*(2*E) ≤ k*(n*n)) : 2*E ≤ 2*level a 0 u+(k+1) := by
  have sz : total id (a::u)=n := by
    change total id u+a=n
    have := s.sz
    omega
  have len : (a::u).length=k+1 := by rw [List.length_cons,s.len]
  have flat : Flat (a::u) := by
    refine ⟨a,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e|e
    · omega
    · exact s.bal x e
  have b := flatCost (E:=E) sz (by omega) flat (by
    rw [len,Nat.succ_mul k (n*n)]
    omega)
  have eq : level a 0 u=elem (a::u) 2 := by
    rw [partCount,elemStep,show 1+1=2 by rfl,Nat.add_zero,Nat.mul_zero,Nat.add_zero,
      Nat.mul_comm a]
  rw [eq,←len]
  exact b


/-- A numerical lower reference built without minimisation over graphs.
In the last few integer positions of an analytic sector one may stop
at its balanced endpoint M ≤ E. -/
inductive Marker (n k E : Nat) : Nat → Prop
 | zero (low : (k+1)*(2*E) ≤ k*(n*n)) : Marker n k E 0
 | positive {i M a b r : Nat} {u : Word}
     (above : k*(n*n)<(k+1)*(2*E)) (ki : k≤i) (idx : i+2 ≤ n)
     (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n))
     (pt : Point n i M a b u r) (le : M≤E) (gap : E≤M+(i+1)) :
     Marker n k E (elem (a::b::u) (k+2)-r*elem u k)

theorem markerExists {n k E : Nat} (hn : 10≤n) (hi : E+20*n≤B n 2) :
    ∃ z, Marker n k E z := by
  by_cases low : (k+1)*(2*E) ≤ k*(n*n)
  · exact ⟨_,.zero low⟩
  have above := Nat.lt_of_not_ge low
  obtain ⟨i,ki,idx,l,r⟩ := extendLevel n E k hn hi above
  obtain ⟨a,b,u,M,f,p,lo,cut,_⟩ := pointExists n i E l r
  exact ⟨_,.positive above ki idx l r p lo cut⟩

theorem compareMarker {n E k z q : Nat} (m : Marker n k E z)
    (ext : Canonical n (k+2)) (h : Row n E (k+2) q) : z ≤ q := by
  cases m with
  | zero _ => exact Nat.zero_le _
  | positive _ _ idx _ _ p le _ =>
    obtain ⟨v,hv,vl⟩ := rowDown h le
    have e := ext _ _ _ _ _ _ p (pointPositive p.stage idx) v hv
    rw [Nat.add_sub_cancel] at e
    omega

theorem elemUpper {n : Nat} {u : Word} (sz : total id u ≤ n) (j : Nat) :
    elem u j ≤ n^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (elemRatio u j) (Nat.mul_le_mul sz ih)

/-- A canonical count really occurs. No lower bound is used. -/
theorem pointRow {n i E a b r : Nat} {u : Word} (pt : Point n i E a b u r)
    (p : Nat) : Row n E (p+3) (elem (a::b::u) (p+3)-r*elem u (p+1)) := by
  let e := a*b-r
  have ab : r≤a*b := by
    by_cases zero : b=0
    · rw [pt.zero zero];omega
    have h := Nat.mul_le_mul_left a (show 1≤b by omega)
    rw [Nat.mul_one] at h
    have := pt.reserve
    omega
  have sum : a*b=e+r := (Nat.sub_add_cancel ab).symm
  have ed : elem u 2+elem u 1*(a+b)+e=E := by
    have eq := pt.edges
    rw [partCount] at eq
    omega
  have delta := offset14 u a b e p r 0 (by omega)
  rw [Nat.zero_mul,Nat.add_zero] at delta
  let G : Graph := ⟨edges (rectangle a e),desc (a+b)⟩
  obtain ⟨cnt,zero⟩ := rectangleCount a b e
  have ct : c G.rel G.w 2=e := by rw [Nat.mul_comm b, Nat.min_eq_left (show e≤a*b by unfold e;omega)] at cnt;exact cnt
  have conv0 (j z : Nat) : conv (elem u) (fun t => c G.rel G.w (t+z+3)) j=0 := by
    induction j generalizing z with
    | zero =>
      rw [conv]
      have h : c G.rel G.w (0+z+3)=0 := zero _ (by omega)
      rw [h,Nat.mul_zero]
    | succ j ih =>
      rw [convStep]
      have h : c G.rel G.w (0+z+3)=0 := zero _ (by omega)
      have f : (fun i : Nat => c G.rel G.w (i+1+z+3)) =
          (fun i => c G.rel G.w (i+(z+1)+3)) := by
        funext i;rw [show i+1+z+3=i+(z+1)+3 by omega]
      rw [h,Nat.mul_zero,f,ih]
  have z : conv (elem u) (fun i => c G.rel G.w (i+3)) p=0 := conv0 p 0
  have actual := join21 G u p
  rw [show G.size=a+b from descLen _,ct,z,Nat.add_zero,ed,pt.stage.sz] at actual
  rw [delta,Nat.add_sub_cancel]
  exact actual

end GP.Digits.Next
