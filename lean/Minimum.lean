import Triangles
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem smallest {P : Nat → Prop} (yes : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n≤m := by
  obtain ⟨n,h⟩ := yes
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases found : ∃ m, m<n ∧ P m
    · obtain ⟨m,l,r⟩ := found;exact ih m l r
    exact ⟨n,h,fun m r => Nat.le_of_not_gt (fun l => found ⟨m,l,r⟩)⟩

theorem ones (n : Nat) : total id (List.replicate n 1)=n ∧
    elem (List.replicate n 1) 2=B n 2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,total,elemStep 1 _ 1,GP.Digits.first,ih.1,Nat.one_mul,show 1+1=2 by rfl,ih.2,pas2]
    exact ⟨rfl,rfl⟩

theorem findPoint {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    ∃ i a b u r, Point n i E a b u r ∧ 1≤a := by
  let P := fun i => ∃ v : Word, v.length=i+2 ∧ total id v=n ∧ E≤elem v 2
  have good : P (n-2) :=
    ⟨List.replicate n 1,by rw [List.length_replicate];omega,(ones n).1,by rw [(ones n).2];exact valid⟩
  obtain ⟨i,⟨v,l,sz,up⟩,minimal⟩ := smallest (P:=P) ⟨_,good⟩
  have idx : i+2 ≤ n := by have := minimal _ good;omega
  obtain ⟨a,u,s⟩ := initialStage n i
  have start : level a 0 u ≤ E := by
    have eq : level a 0 u=elem (a::u) 2 := by
      rw [partCount,elemStep,show 1+1=2 by rfl,Nat.add_zero,Nat.mul_zero,Nat.add_zero,Nat.mul_comm a]
    rw [eq]
    by_cases small : i=0
    · have h : u=[] := List.eq_nil_of_length_eq_zero (s.len.trans small)
      rw [h];exact Nat.zero_le _
    have size : total id (a::u)=n := by change total id u+a=n;have := s.sz;omega
    apply Nat.le_of_not_gt
    intro g
    have := minimal (i-1) ⟨a::u,by rw [List.length_cons,s.len];omega,size,Nat.le_of_lt g⟩
    omega
  obtain ⟨x,y,w,m,r,pt,le,stop⟩ := reachLevel n s start (by omega)
  have exactE : m=E := by
    rcases stop with same|⟨flat,rfl⟩
    · exact same
    have z := balancedMax (v:=v) flat (by simp [pt.stage.len,l]) (sz.trans pt.stage.mass.symm)
    have h : elem (x::y::w) 2=m := pt.edges
    omega
  subst m
  exact ⟨i,x,y,w,r,pt,pointPositive pt.stage idx⟩

open Classical in
noncomputable def bottom (n E : Nat) :=
  if h : ∃ q, Row n E 3 q then Classical.choose (smallest h) else 0

theorem minSpec {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    Row n E 3 (bottom n E) ∧ ∀ q, Row n E 3 q → bottom n E ≤ q := by
  obtain ⟨i,a,b,u,r,p,_⟩ := findPoint hn valid
  have g : ∃ q, Row n E 3 q := ⟨_,pointRow p 0⟩
  unfold bottom
  rw [dif_pos g]
  exact Classical.choose_spec (smallest g)

theorem minMono {n E e : Nat} (hn : 2≤n) (valid : E≤B n 2) (le : e≤E) :
    bottom n e ≤ bottom n E := by
  obtain ⟨q,h,l⟩ := rowDown (k:=1) (minSpec hn valid).1 le
  exact Nat.le_trans ((minSpec hn (Nat.le_trans le valid)).2 q h) l

end GP.Tri
