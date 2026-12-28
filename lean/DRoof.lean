import Roof
import Short

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable (p : Nat)
open Classical in
noncomputable def bottom (n E : Nat) :=
  if h : ∃ q, Row n E (p+3) q then Classical.choose (GP.Tri.smallest h) else 0

theorem minSpec {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    Row n E (p+3) (bottom p n E) ∧ ∀ q, Row n E (p+3) q → bottom p n E ≤ q := by
  obtain ⟨i,a,b,u,r,pt,_⟩ := GP.Tri.findPoint hn valid
  have g : ∃ q, Row n E (p+3) q := ⟨_,pointRow pt p⟩
  unfold bottom
  rw [dif_pos g]
  exact Classical.choose_spec (GP.Tri.smallest g)

noncomputable def roof (E : Nat) :=
  let a := Classical.choose (splitEdges E)
  B a (p+3)+B (E-B a 2) (p+2)

theorem roofAt {a r : Nat} (l : r<a) : roof p (B a 2+r)=B a (p+3)+B r (p+2) := by
  obtain ⟨s,h,g⟩ := Classical.choose_spec (splitEdges (B a 2+r))
  have e := (GP.Tri.uniqueBlock l h g).1
  unfold roof
  dsimp only
  rw [←e,Nat.add_sub_cancel_left]

theorem roofG {n a r : Nat} (hn : 2≤n) (ha : r<a) (ok : B a 2+r≤B n 2) :
    Row n (B a 2+r) (p+3) (B a (p+3)+B r (p+2)) := by
  let pr := profile a r 0
  have up : a≤n := by
    apply Nat.le_of_not_gt;intro h
    have z := mono (show n+1≤a by omega) 2
    rw [pas2] at z
    omega
  have fullPart (i k : Nat) (le : i≤a) : c (edges pr) (desc i) k=B i k := by
    apply GP.Rows.complete
    intro j hj
    simp [pr,profile,show j<a by omega,show j≤a by omega]
  have z (k : Nat) (kp : 0<k) : c (edges pr) (desc n) (k+1)=B a (k+1)+B r k := by
    by_cases small : n=a
    · subst n
      have r0 : r=0 := by omega
      rw [fullPart _ _ (by omega),r0,GP.Rows.small kp];omega
    by_cases next : n=a+1
    · subst n
      rw [addNext,show pr a=r by simp [pr,profile],Nat.min_eq_right (by omega),
        fullPart a _ (by omega), fullPart r _ (by omega)]
    have g := witnessCount (a:=a) (b:=r) (z:=0) (n:=n) (by omega) (by omega) (by omega) k kp
    rw [GP.Rows.small kp,Nat.add_zero] at g;exact g
  refine ⟨⟨edges pr,desc n⟩,descLen _,?_,z (p+2) (by omega)⟩
  have e := z 1 (by decide)
  rw [b1] at e;exact e

theorem roofSpec {n E : Nat} (hn : 2≤n) (le : E≤B n 2) :
    Row n E (p+3) (roof p E) ∧ ∀ q, Row n E (p+3) q → q≤roof p E := by
  obtain ⟨a,r,lt,rfl⟩ := splitEdges E
  rw [roofAt p lt]
  exact ⟨roofG p hn lt le, fun _ h => upperRow (k:=p+1) lt rfl h⟩

theorem roofSum (n : Nat) : sum (roof p) (B n 2)=(p+4)*B (n+1) (p+5) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pas2,sumSpan,ih]
    have block (x : Nat) (le : x≤n) :
        sum (fun i => roof p (B n 2+i)) x = x*B n (p+3)+B x (p+3) := by
      induction x with
      | zero => simp [sum,zeroB]
      | succ x h =>
        rw [sum,h (by omega),roofAt p le,Nat.succ_mul,pascal x (p+2),show (p+2)+1=(p+3) by rfl]
        omega
    rw [block _ (by omega),pascal (n+1) (p+4),Nat.mul_add,←Nat.succ_mul,←point n (p+3)]

noncomputable def widthAt (n E : Nat) :=
  sum (fun q => flag (Hull n (p+3) E q)) (B n (p+3)+1)

theorem lengthAt {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    widthAt p n E+bottom p n E=roof p E+1 := by
  obtain ⟨hl,lower⟩ := minSpec p hn valid
  obtain ⟨hh,upper⟩ := roofSpec p hn valid
  have cmp := lower _ hh
  have cap := rowCap hh
  have aux (i : Nat) :
      sum (fun q => flag (Hull n (p+3) E q)) i = min i (roof p E+1)-bottom p n E := by
    induction i with
    | zero => simp [sum]
    | succ i ih =>
      rw [sum,ih]
      by_cases good : bottom p n E≤ i ∧ i≤roof p E
      · rw [yes (show Hull n (p+3) E i from ⟨_,_,hl,hh,good⟩)]
        omega
      have noHull : ¬Hull n (p+3) E i := by
        rintro ⟨l,u,g,h,lo,hi⟩
        exact good ⟨Nat.le_trans (lower _ g) lo,Nat.le_trans hi (upper _ h)⟩
      rw [no noHull]
      omega
  unfold widthAt
  rw [aux];omega

theorem finalLength {n : Nat} (hn : 2≤n) : widthAt p n (B n 2)=1 := by
  have rigid (q : Nat) (h : Row n (B n 2) (p+3) q) : q=B n (p+3) := by
    obtain ⟨G,sz,e,t⟩ := h
    have len : G.w.length=n := sz
    have eq : c G.rel G.w 2=B G.w.length 2 := by rw [len,e]
    have g := GP.Rows.full G.rel G.w eq (fun _ => true) (p+3)
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),len,t] at g
    exact g
  have g := lengthAt p hn (Nat.le_refl (B n 2))
  rw [rigid _ (minSpec p hn (Nat.le_refl (B n 2))).1,rigid _ (roofSpec p hn (Nat.le_refl (B n 2))).1] at g
  omega


theorem widths {n : Nat} (hn : 2≤n) :
    F n (p+3)+sum (bottom p n) (B n 2)=(p+4)*B (n+1) (p+5)+B n 2+1 := by
  have aux (t : Nat) (le : t≤B n 2) :
      sum (widthAt p n) t + sum (bottom p n) t = sum (roof p) t+t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have := lengthAt p hn (show t≤B n 2 by omega)
      have := ih (by omega)
      rw [sum,sum,sum]
      omega
  have g := aux _ (Nat.le_refl _)
  rw [roofSum p] at g
  change sum (widthAt p n) (B n 2+1)+_=_
  rw [sum,finalLength p hn]
  omega

end GP.All
