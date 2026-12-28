import Density
import Roof
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


noncomputable def widthAt (n E : Nat) :=
  sum (fun q => flag (Hull n 3 E q)) (B n 3+1)

theorem lengthAt {n E : Nat} (hn : 2≤n) (valid : E≤B n 2) :
    widthAt n E+bottom n E=roof E+1 := by
  obtain ⟨hl,lower⟩ := minSpec hn valid
  obtain ⟨hh,upper⟩ := roofSpec hn valid
  have cmp := lower _ hh
  have cap := rowCap hh
  have aux (i : Nat) :
      sum (fun q => flag (Hull n 3 E q)) i = min i (roof E+1)-bottom n E := by
    induction i with
    | zero => simp [sum]
    | succ i ih =>
      rw [sum,ih]
      by_cases good : bottom n E≤i ∧ i≤roof E
      · rw [yes (show Hull n 3 E i from ⟨_,_,hl,hh,good⟩)]
        omega
      have noHull : ¬Hull n 3 E i := by
        rintro ⟨l,u,g,h,lo,hi⟩
        exact good ⟨Nat.le_trans (lower _ g) lo,Nat.le_trans hi (upper _ h)⟩
      rw [no noHull]
      omega
  unfold widthAt
  rw [aux];omega

theorem finalLength {n : Nat} (hn : 2≤n) : widthAt n (B n 2)=1 := by
  have rigid (q : Nat) (h : Row n (B n 2) 3 q) : q=B n 3 := by
    obtain ⟨G,sz,e,t⟩ := h
    have len : G.w.length=n := sz
    have eq : c G.rel G.w 2=B G.w.length 2 := by rw [len,e]
    have g := full G.rel G.w eq (fun _ => true) 3
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),len,t] at g
    exact g
  have g := lengthAt hn (Nat.le_refl (B n 2))
  rw [rigid _ (minSpec hn (Nat.le_refl (B n 2))).1,rigid _ (roofSpec hn (Nat.le_refl (B n 2))).1] at g
  omega

theorem areaIdentity {n : Nat} (hn : 2≤n) :
    6*F n 3+B n 2*n^3 = area n+24*B (n+1) 5+6*(B n 2+1) := by
  have aux (t : Nat) (le : t≤B n 2) :
      6*sum (widthAt n) t + t*n^3 = sum (slack n) t + 6*sum roof t+6*t := by
    induction t with
    | zero => simp [sum]
    | succ t ih =>
      have := lengthAt hn (show t≤B n 2 by omega)
      have := slackEq hn (show t≤B n 2 by omega)
      have := ih (by omega)
      rw [sum,sum,sum,Nat.succ_mul t]
      omega
  have g := aux _ (Nat.le_refl _)
  rw [roofSum] at g
  change 6*sum (widthAt n) (B n 2+1)+_=_
  rw [sum,finalLength hn]
  unfold area
  omega

end GP.Tri
