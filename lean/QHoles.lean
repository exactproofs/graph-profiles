import QFit

noncomputable section
namespace GP.Q
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem pointLower4 {n i E a b r q : ℕ} {v : Word} (p : Point n i E a b v r)
    (pa : 1≤a) (hn : 2≤n) (row : Row n E 4 q) :
    elem (a::b::v) 4 ≤ q+r*elem v 2+10*n^2*(i+1) := by
  have valid : E≤B n 2 := by
    obtain ⟨G,sz,e,_⟩ := row
    exact rowCap (show Row n E 2 E from ⟨G,sz,e,e⟩)
  obtain ⟨x,xe⟩ := gridExists hn valid
  have low := graphLow (by exact_mod_cast (show 0<n by omega)) row x xe
  have fit := (abs_le.mp (pointFit p pa x xe).2.2).1
  have pos : 0≤(n:ℝ)^2*((i:ℝ)+1) := by positivity
  exact_mod_cast (show (elem (a::b::v) 4:ℝ) ≤ q+(r:ℝ)*elem v 2+10*(n:ℝ)^2*((i:ℝ)+1) by
    linarith only [pos,low,fit])

theorem nearMarker4 {n E z q : ℕ} (m : Marker n 2 E z) (h : Row n E 4 q) :
    z ≤ q+10*n^3 := by
  cases m with
  | zero _ => omega
  | @positive i _ _ _ _ _ _ _ idx _ _ pt le _ =>
    obtain ⟨v,hv,vl⟩ := rowDown (k:=2) h le
    have := pointLower4 pt (pointPositive pt.stage idx) (by omega) hv
    have bd := Nat.mul_le_mul_left (10*n^2) (show i+1≤n by omega)
    rw [Nat.mul_assoc 10 _ n,←Nat.pow_succ,show Nat.succ 2=3 by rfl] at bd
    simp only [show 2+2=4 by rfl]
    omega

def C4 := C34+11

theorem rounding4 {n i E : Nat} (big : 6*(i+2) ≤ n)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n)) :
    RowRounding n 1 E C4 i := by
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
    obtain ⟨y,hy,yl⟩ := rowDown (k:=2) hq l
    have lower := pointLower4 pt pos (by omega) hy
    have bd := elemUpper (n:=n) (u:=u) (by have := s.sz;omega) 2
    have md := Nat.mul_le_mul (show E-M≤ i+1 by omega) bd
    rw [Nat.mul_comm (i+1)] at md
    have c := Nat.mul_le_mul_right (n^2*(i+1)) (show 11≤C4 by decide)
    change elem (a::b::u) 4+(E-M)*elem u 2 ≤ q+C4*n^2*(i+1)+r*elem u 2
    rw [Nat.mul_assoc C4]
    rw [Nat.mul_assoc 10] at lower
    omega

theorem cores4 {n E : Nat} (big : cutoff34≤n) (hi : E+20*n≤B n 2) :
    RowCores n 1 E C4 := by
  have c : C34≤C4 := by decide
  have small : C34*n ≤ C4*n := Nat.mul_le_mul_right _ c
  have c2 := Nat.mul_le_mul_right (n^(1+2)) c
  have c1 := Nat.mul_le_mul_right ((root n (1+2))^(1+1)) (Nat.mul_le_mul_right (n^(1+1)) c)
  obtain ⟨W,m⟩ := measure n (1+1) big (by omega)
  by_cases cost : 21*(GP.Digits.Next.side W*GP.Digits.Next.side W) ≤ E
  · obtain ⟨D,h⟩ := Layout.concreteExists m
    have hn : 10≤n := Nat.le_trans (by decide : 10≤cutoff34) big
    obtain ⟨v,mk⟩ := markerExists (k:=1+1) hn hi
    obtain ⟨R,ok,ed,low,z⟩ := Layout.minimum h cost hi mk
    obtain ⟨T,tar,cnt,up⟩ := Layout.maximum h cost hi
    obtain ⟨t,f,first,last,cores,j⟩ := Layout.pathOf ok tar ed cnt h.balance.jump
    refine ⟨_,_,f,cores,j,?_,?_⟩
    · intro q hq
      rw [first,last]
      have cmp : v≤q+10*n^(1+2) := nearMarker4 mk hq
      have c2' : C4*n^(1+2)=C34*n^(1+2)+11*n^(1+2) := Nat.add_mul _ _ _
      change D.base R≤ v+C34*n^(1+2) at low
      exact ⟨by omega,Nat.le_trans (up q hq) (Nat.add_le_add (Nat.le_refl _) c1)⟩
    · intro i idx cond
      rw [first]
      apply z
      unfold Layout.NearZero
      unfold C4 C34 at cond
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  obtain ⟨span,t,f,a,g,ends,z⟩ := shortPath (E:=E) (p:=1) m (by omega)
  refine ⟨span,t,f,a,g,?_,?_⟩
  · intro q hq
    exact ⟨Nat.le_trans (ends q hq).1 (Nat.add_le_add (Nat.le_refl _) c2),
      Nat.le_trans (ends q hq).2 (Nat.add_le_add (Nat.le_refl _) c1)⟩
  intro i idx l
  exact z i idx (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) small)) l)

theorem fourCliqueInputs : RowInputs 1 := by
  refine ⟨C4,cutoff34,by decide,?_⟩
  intro n hn E _ _ high
  have t := tri n
  have he : E+20*n ≤ B n 2 := by unfold C4 C34 at high;omega
  exact ⟨cores4 hn he,fun _ _ big l r => rounding4 big l r⟩

theorem allFours :
    AtMost (fun n => H n 4) (fun n => n^4*(root n 3*root n 3)) :=
  lowOrders (p:=1) (by decide) (missingFromRows fourCliqueInputs)


end GP.Q
