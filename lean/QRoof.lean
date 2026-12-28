import QLift

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open Classical in
noncomputable def bottom (n E : Nat) :=
  if h : ∃ q, Row n E 4 q then Classical.choose (GP.Tri.smallest h) else 0

theorem minSpec {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    Row n E 4 (bottom n E) ∧ ∀ q, Row n E 4 q → bottom n E ≤ q := by
  obtain ⟨i,a,b,u,r,p,_⟩ := GP.Tri.findPoint hn valid
  have g : ∃ q, Row n E 4 q := ⟨_,pointRow p 1⟩
  unfold bottom
  rw [dif_pos g]
  exact Classical.choose_spec (GP.Tri.smallest g)

noncomputable def roof (E : Nat) :=
  let a := Classical.choose (splitEdges E)
  B a 4+B (E-B a 2) 3

theorem roofAt {a r : Nat} (l : r<a) : roof (B a 2+r)=B a 4+B r 3 := by
  obtain ⟨s,h,g⟩ := Classical.choose_spec (splitEdges (B a 2+r))
  have e := (GP.Tri.uniqueBlock l h g).1
  unfold roof
  dsimp only
  rw [←e,Nat.add_sub_cancel_left]

theorem roofG {n a r : Nat} (hn : 2≤n) (ha : r<a) (ok : B a 2+r≤B n 2) :
    Row n (B a 2+r) 4 (B a 4+B r 3) := by
  let p := profile a r 0
  have up : a≤n := by
    apply Nat.le_of_not_gt;intro h
    have z := mono (show n+1≤a by omega) 2
    rw [pas2] at z
    omega
  have fullPart (i k : Nat) (le : i≤a) : c (edges p) (desc i) k=B i k := by
    apply GP.Rows.complete
    intro j hj
    simp [p,profile,show j<a by omega,show j≤a by omega]
  have z (k : Nat) (kp : 0<k) : c (edges p) (desc n) (k+1)=B a (k+1)+B r k := by
    by_cases small : n=a
    · subst n
      have r0 : r=0 := by omega
      rw [fullPart _ _ (by omega),r0,GP.Rows.small kp];omega
    by_cases next : n=a+1
    · subst n
      rw [addNext,show p a=r by simp [p,profile],Nat.min_eq_right (by omega),
        fullPart a _ (by omega), fullPart r _ (by omega)]
    have g := witnessCount (a:=a) (b:=r) (z:=0) (n:=n) (by omega) (by omega) (by omega) k kp
    rw [GP.Rows.small kp,Nat.add_zero] at g;exact g
  refine ⟨⟨edges p,desc n⟩,descLen _,?_,z 3 (by decide)⟩
  have e := z 1 (by decide)
  rw [b1] at e;exact e

theorem roofSpec {n E : Nat} (hn : 2≤n) (le : E≤B n 2) :
    Row n E 4 (roof E) ∧ ∀ q, Row n E 4 q → q≤roof E := by
  obtain ⟨a,r,lt,rfl⟩ := splitEdges E
  rw [roofAt lt]
  exact ⟨roofG hn lt le, fun _ h => upperRow (k:=2) lt rfl h⟩

theorem roofSum (n : Nat) : sum roof (B n 2)=5*B (n+1) 6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pas2,sumSpan,ih]
    have block (x : Nat) (le : x≤n) :
        sum (fun i => roof (B n 2+i)) x = x*B n 4+B x 4 := by
      induction x with
      | zero => simp [sum,zeroB]
      | succ x h =>
        rw [sum,h (by omega),roofAt le,Nat.succ_mul,pascal x 3,show 3+1=4 by rfl]
        omega
    rw [block _ (by omega),pascal (n+1) 5,Nat.mul_add,←Nat.succ_mul,←point n 4]

noncomputable def widthAt (n E : Nat) :=
  sum (fun q => flag (Hull n 4 E q)) (B n 4+1)

theorem lengthAt {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    widthAt n E+bottom n E=roof E+1 := by
  obtain ⟨hl,lower⟩ := minSpec hn valid
  obtain ⟨hh,upper⟩ := roofSpec hn valid
  have cmp := lower _ hh
  have cap := rowCap hh
  have aux (i : Nat) :
      sum (fun q => flag (Hull n 4 E q)) i = min i (roof E+1)-bottom n E := by
    induction i with
    | zero => simp [sum]
    | succ i ih =>
      rw [sum,ih]
      by_cases good : bottom n E≤ i ∧ i≤roof E
      · rw [yes (show Hull n 4 E i from ⟨_,_,hl,hh,good⟩)]
        omega
      have noHull : ¬Hull n 4 E i := by
        rintro ⟨l,u,g,h,lo,hi⟩
        exact good ⟨Nat.le_trans (lower _ g) lo,Nat.le_trans hi (upper _ h)⟩
      rw [no noHull]
      omega
  unfold widthAt
  rw [aux];omega

theorem finalLength {n : Nat} (hn : 2≤n) : widthAt n (B n 2)=1 := by
  have rigid (q : Nat) (h : Row n (B n 2) 4 q) : q=B n 4 := by
    obtain ⟨G,sz,e,t⟩ := h
    have len : G.w.length=n := sz
    have eq : c G.rel G.w 2=B G.w.length 2 := by rw [len,e]
    have g := GP.Rows.full G.rel G.w eq (fun _ => true) 4
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),len,t] at g
    exact g
  have g := lengthAt hn (Nat.le_refl (B n 2))
  rw [rigid _ (minSpec hn (Nat.le_refl (B n 2))).1,rigid _ (roofSpec hn (Nat.le_refl (B n 2))).1] at g
  omega


theorem widths {n : ℕ} (hn : 2≤n) :
    F n 4+sum (bottom n) (B n 2)=5*B (n+1) 6+B n 2+1 := by
  have aux (t : ℕ) (le : t≤B n 2) :
      sum (widthAt n) t + sum (bottom n) t = sum roof t+t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have := lengthAt hn (show t≤B n 2 by omega)
      have := ih (by omega)
      rw [sum,sum,sum]
      omega
  have g := aux _ (Nat.le_refl _)
  rw [roofSum] at g
  change sum (widthAt n) (B n 2+1)+_=_
  rw [sum,finalLength hn]
  omega

end GP.Q
