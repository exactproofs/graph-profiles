import Marker
namespace GP.Digits.Next
open GP.Rows GP.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Layout
variable {n k W : Nat} {D : Layout n k W} {R S T : Relation} {x y : Nat}


def NearZero (n k E : Nat) : Prop :=
  (k+1)*(2*E+20*n) ≤ k*(n*n)

theorem origin {E z : Nat} (h : D.Concrete)
    (marker : Marker n k E z) :
    ∃ S, D.Cross S ∧ E≤c S D.w 2+8*n ∧
      c S D.w (k+2) ≤ z+n^(k+1) ∧
      (NearZero n k E → D.base S=0 ∧ E+n ≤ c S D.w 2) := by
  have ord := D.order
  have t := sidePos D.large
  have xs := h.balance.small
  have nbig : 10 ≤ n := by omega
  cases marker with
  | zero low =>
    obtain ⟨a,u,s⟩ := initialStage n k
    obtain ⟨S,cr,le,cnt⟩ := plant h s (Nat.le_refl k)
    have eq : elem (a::0::u) (k+2) = 0 := by
      rw [elemStep,elemStep,elemStep,Nat.zero_mul,Nat.zero_mul,
        vanish u (k+2) (by rw [s.len];omega),vanish u (k+1) (by rw [s.len];omega),
        Nat.mul_zero]
    have cost := balancedLevel s low
    have base := noBase cr (by omega)
    refine ⟨S,cr,by omega,by omega,fun z => ⟨base,?_⟩⟩
    have j := balancedLevel (E:=E+10*n) s (by
      unfold NearZero at z
      rw [show 2*(E+10*n)=2*E+20*n by omega];exact z)
    omega
  | @positive i M a b f u above ki idx l r p lo cut =>
    obtain ⟨S,cr,le,cnt⟩ := plant h p.stage ki
    have eq := p.edges
    refine ⟨S,cr,by omega,?_,?_⟩
    · have upper := elemUpper (n:=n) (u:=u) (by have := p.stage.sz;omega) k
      have bound := Nat.mul_le_mul (show f≤n by have := p.reserve;have := p.stage.sz;omega) upper
      rw [Nat.mul_comm n,←Nat.pow_succ] at bound
      simp only [Nat.succ_eq_add_one] at bound
      omega
    · intro z
      unfold NearZero at z
      have := Nat.mul_le_mul_left (k+1) (show 2*E ≤ 2*E+20*n by omega)
      omega

theorem minimum {E z : Nat} (h : D.Concrete)
    (lo : 21*(side W*side W) ≤ E) (hi : E+20*n ≤ B n 2)
    (marker : Marker n k E z) :
    ∃ S, D.Accept S ∧ c S D.w 2+D.pay=E ∧
      D.base S ≤ z+C34*n^(k+1) ∧
      (NearZero n k E → D.base S=0) := by
  obtain ⟨R,cr,ed,b,z⟩ := origin h marker
  obtain ⟨S,ok,count,low,_⟩ := tune (space h lo hi) cr
  have fix := D.fixCost R
  have small := h.balance.small
  refine ⟨S,ok,count,?_,?_⟩
  · have := (D.initialBound R).2
    have a := Nat.mul_le_mul_right (7*n^k)
      (show E+c R D.fix 2-(c R D.w 2+D.pay)≤9*n by omega)
    rw [show 9*n*(7*n^k)=63*n^(k+1) by
         rw [Nat.pow_succ];change _=9*7*(n^k*n);ac_rfl] at a
    unfold C34
    omega
  · intro empty
    obtain ⟨zero,exactE⟩ := z empty
    rw [Nat.sub_eq_zero_of_le (by omega : E+c R D.fix 2 ≤ c R D.w 2+D.pay),Nat.zero_mul] at low
    omega

theorem regular {p E : Nat} {D : Layout n (p+1) W} (h : D.Concrete)
    (lo : 21*(side W*side W) ≤ E) (hi : E+20*n ≤ B n 2)
    (ext : Canonical n (p+3)) : RowCores n p E C34 := by
  have := h.balance.small
  have := sidePos D.large
  obtain ⟨v,m⟩ := markerExists (k:=p+1) (by omega) hi
  obtain ⟨R,ok,ed,low,z⟩ := minimum h lo hi m
  obtain ⟨T,tar,cnt,up⟩ := maximum h lo hi
  obtain ⟨t,f,first,last,cores,j⟩ := pathOf ok tar ed cnt h.balance.jump
  refine ⟨_,_,f,cores,j,?_,?_⟩
  · intro q hq
    rw [first,last]
    have cmp := compareMarker m ext hq
    exact ⟨Nat.le_trans low (Nat.add_le_add_right cmp _),up q hq⟩
  · intro i idx small
    rw [first]
    apply z
    unfold NearZero
    have po : p=0 ∨ p=1 := by have := D.order;omega
    unfold C34 at small
    rcases po with rfl|rfl
    · have e : i=0 := by omega
      subst i;omega
    · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega

end Layout
end GP.Digits.Next
