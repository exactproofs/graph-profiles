import DHull
import TLow
import TSize

noncomputable section
namespace GP.All
open GP GP.Rows GP.Digits GP.Digits.Next GP.Affine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


open GP.Digits.Tall

theorem pointLower (j : ℕ) {n i E a b r q : ℕ} {v : Word} (p : Point n i E a b v r)
    (pa : 1≤a) (hn : 2≤n) (row : Row n E (j+3) q) :
    elem (a::b::v) (j+3) ≤ q+r*elem v (j+1)+errC (j+1)*n^(j+1)*(i+1) := by
  have valid : E≤B n 2 := by
    obtain ⟨G,sz,e,_⟩ := row
    exact rowCap (show Row n E 2 E from ⟨G,sz,e,e⟩)
  obtain ⟨x,xe⟩ := gridExists hn valid
  have low := graphLow (k:=j+1) (by omega) (by exact_mod_cast (show 0<n by omega)) row x xe
  have fit := (pointFit j p pa x xe).2
  have one : (1:ℝ)≤fact (j+1) := by
    unfold fact
    exact_mod_cast Nat.factorial_pos (j+1+2)
  have f := fp (j+1)
  have t := mul_le_mul_of_nonneg_right one
    (show (0:ℝ)≤errC (j+1)*(n:ℝ)^(j+1)*((i:ℝ)+1) by positivity)
  have eq : (elem (a::b::v) (j+3):ℝ)≤q+(r:ℝ)*elem v (j+1)+
      errC (j+1)*(n:ℝ)^(j+1)*((i:ℝ)+1) := by
    apply le_of_mul_le_mul_left _ f
    linarith only [fit,low,t]
  exact_mod_cast eq

theorem nearMarker {n E z q j : ℕ} (m : Marker n (j+1) E z) (h : Row n E (j+3) q) :
    z ≤ q+errC (j+1)*n^(j+2) := by
  cases m with
  | zero _ => omega
  | @positive i _ _ _ _ _ _ _ idx _ _ pt le _ =>
    obtain ⟨v,hv,vl⟩ := rowDown (k:=j+1) h le
    have := pointLower j pt (pointPositive pt.stage idx) (by omega) hv
    have bd := Nat.mul_le_mul_left (errC (j+1)*n^(j+1)) (show i+1≤n by omega)
    rw [Nat.mul_assoc _ _ n,←Nat.pow_succ,show (j+1).succ=j+2 by rfl] at bd
    rw [show j+1+2=j+3 by rfl]
    omega

def budgetC (k : ℕ) := errC k+1+Tower.lowerC k+Tower.upperC k+sparseC k+2*(aux k+20)+1

theorem rounding (j : ℕ) {n i E : Nat} (big : 6*(i+2) ≤ n)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n)) :
    RowRounding n j E (budgetC (j+1)) i := by
  obtain ⟨a,b,u,M,r,pt,l,close,_⟩ := pointExists n i E left right
  have s := pt.stage
  have pos := pointPositive s (by omega)
  have x := s.last
  refine ⟨u,a,b,r,E-M,s.len,s.sz,by omega,?_,by omega,?_,?_⟩
  · intro j hj
    have := s.bal j hj
    omega
  · have eq := pt.edges
    rw [partCount] at eq
    omega
  · intro q hq
    obtain ⟨y,hy,yl⟩ := rowDown (k:=j+1) hq l
    have lower := pointLower j pt pos (by omega) hy
    have bd := elemUpper (n:=n) (u:=u) (by have := s.sz;omega) (j+1)
    have md := Nat.mul_le_mul (show E-M≤ i+1 by omega) bd
    rw [Nat.mul_comm (i+1)] at md
    have c := Nat.mul_le_mul_right (n^(j+1)*(i+1))
      (show errC (j+1)+1≤budgetC (j+1) by unfold budgetC;omega)
    rw [Nat.succ_mul] at c
    rw [Nat.mul_assoc (budgetC _)]
    rw [Nat.mul_assoc (errC _)] at lower
    omega

theorem widenRatio {i k a b : ℕ} (l : i≤k) (e : (i+1)*a≤ i*b) : (k+1)*a≤k*b := by
  have h : a≤b := by
    by_contra g
    have := Nat.mul_le_mul_left i (Nat.le_of_lt (Nat.lt_of_not_ge g))
    rw [Nat.succ_mul] at e
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have := Nat.mul_le_mul_left u h
  rw [Nat.succ_mul] at e
  rw [Nat.succ_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem allCores (j : ℕ) {n E : Nat} (big : threshold (j+1)≤n)
    (hi : E+(aux (j+1)+20)*n≤B n 2) :
    RowCores n j E (budgetC (j+1)) := by
  let k := j+1
  obtain ⟨W,m⟩ := measureAll (k:=j+1) (by omega) big
  by_cases cost : 2*(bar (j+1) W*bar (j+1) W) ≤ E
  · obtain ⟨D,h⟩ := Tower.concreteExists m
    have len := m.small
    have hi0 := hi
    rw [Nat.add_mul] at hi0
    obtain ⟨v,mk⟩ := markerExists (k:=j+1) (by omega) (by omega : E+20*n≤ B n 2)
    obtain ⟨R,ok,ed,low,z⟩ := Tower.minimum h cost hi mk
    obtain ⟨T,tar,cnt,up⟩ := Tower.maximum h cost hi
    obtain ⟨t,f,first,last,cores,adj⟩ := Tower.pathOf ok tar ed cnt m.jump
    refine ⟨_,_,f,cores,adj,?_,?_⟩
    · intro q hq
      rw [first,last]
      have cmp := nearMarker mk hq
      rw [show j+1+1=j+2 by rfl] at low
      have l := Nat.mul_le_mul_right (n^(j+2))
        (show errC (j+1)+Tower.lowerC (j+1)≤budgetC (j+1) by unfold budgetC;omega)
      rw [Nat.add_mul] at l
      have u := Nat.mul_le_mul_right ((root n (j+2))^(j+1)) (Nat.mul_le_mul_right (n^(j+1))
        (show Tower.upperC (j+1)≤budgetC (j+1) by unfold budgetC;omega))
      exact ⟨by omega,Nat.le_trans (up q hq) (Nat.add_le_add_left u _)⟩
    intro i idx cond
    rw [first]
    apply z
    apply widenRatio (show i+1≤j+1 by omega)
    apply Nat.le_trans _ cond
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (by unfold budgetC;omega)
  obtain ⟨span,t,f,a,g,ends,z⟩ := Tall.short (E:=E) (p:=j) m (by omega)
  have c : sparseC (j+1)≤budgetC (j+1) := by unfold budgetC;omega
  refine ⟨span,t,f,a,g,?_,?_⟩
  · intro q hq
    exact ⟨Nat.le_trans (ends q hq).1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _),
      Nat.le_trans (ends q hq).2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)) _)⟩
  intro i idx l
  exact z i idx (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _)) l)

theorem rowInputs (j : ℕ) : RowInputs j := by
  refine ⟨budgetC (j+1),threshold (j+1),by unfold budgetC;omega,?_⟩
  intro n hn E _ _ high
  have t := tri n
  have u := Nat.mul_le_mul_right n (show 2*(aux (j+1)+20)+1≤budgetC (j+1) by unfold budgetC;omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at u
  have he : E+(aux (j+1)+20)*n ≤ B n 2 := by omega
  exact ⟨allCores j hn he,fun _ _ big l r => rounding j big l r⟩

theorem allHoles (j : ℕ) : AtMost (fun n => H n (j+3)) (rate j) := missingFromRows (rowInputs j)
end GP.All
