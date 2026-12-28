import Near
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


def C3 := C34+2

theorem rounding3 {n i E : Nat} (big : 6*(i+2) ≤ n)
    (left : i*(n*n) ≤ (i+1)*(2*E)) (right : (i+2)*(2*E) ≤ (i+1)*(n*n)) :
    RowRounding n 0 E C3 i := by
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
    obtain ⟨y,hy,yl⟩ := rowDown (k:=1) hq l
    have lower := pointLower pt pos hy
    have bd : elem u 1 ≤ n := by rw [GP.Digits.first];have := s.sz;omega
    have md := Nat.mul_le_mul (show E-M≤i+1 by omega) bd
    rw [Nat.mul_comm (i+1)] at md
    have sn := Nat.mul_le_mul_left n (show 1≤i+1 by omega)
    rw [Nat.mul_one] at sn
    have c := Nat.mul_le_mul_right (n*(i+1)) (show 3≤C3 by decide)
    change elem (a::b::u) 3+(E-M)*elem u 1 ≤ q+C3*n^1*(i+1)+r*elem u 1
    rw [Nat.pow_one,Nat.mul_assoc C3]
    omega

theorem cores3 {n E : Nat} (big : cutoff34≤n) (hi : E+20*n≤B n 2) :
    RowCores n 0 E C3 := by
  have c : C34≤C3 := by decide
  have small : C34*n ≤ C3*n := Nat.mul_le_mul_right _ c
  have c2 := Nat.mul_le_mul_right (n^(0+2)) c
  have c1 := Nat.mul_le_mul_right ((root n (0+2))^(0+1)) (Nat.mul_le_mul_right (n^(0+1)) c)
  obtain ⟨W,m⟩ := measure n (0+1) big (by omega)
  by_cases cost : 21*(side W*side W) ≤ E
  · obtain ⟨D,h⟩ := Layout.concreteExists m
    have hn : 10≤n := Nat.le_trans (by decide : 10≤cutoff34) big
    obtain ⟨v,mk⟩ := markerExists (k:=0+1) hn hi
    obtain ⟨R,ok,ed,low,z⟩ := Layout.minimum h cost hi mk
    obtain ⟨T,tar,cnt,up⟩ := Layout.maximum h cost hi
    obtain ⟨t,f,first,last,cores,j⟩ := Layout.pathOf ok tar ed cnt h.balance.jump
    refine ⟨_,_,f,cores,j,?_,?_⟩
    · intro q hq
      rw [first,last]
      have cmp := nearMarker mk hq
      have pn : n≤n^(0+2) := by
        change n≤n^2
        rw [Nat.pow_two]
        simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
      have c2' : C3*n^(0+2)=C34*n^(0+2)+2*n^(0+2) := Nat.add_mul _ _ _
      change D.base R≤ v+C34*n^(0+2) at low
      exact ⟨by omega,Nat.le_trans (up q hq) (Nat.add_le_add (Nat.le_refl _) c1)⟩
    · intro i idx cond
      rw [first]
      apply z
      have e : i=0 := by omega
      subst i
      unfold Layout.NearZero
      unfold C3 C34 at cond
      omega
  obtain ⟨span,t,f,a,g,ends,z⟩ := shortPath (E:=E) (p:=0) m (by omega)
  refine ⟨span,t,f,a,g,?_,?_⟩
  · intro q hq
    exact ⟨Nat.le_trans (ends q hq).1 (Nat.add_le_add (Nat.le_refl _) c2),
      Nat.le_trans (ends q hq).2 (Nat.add_le_add (Nat.le_refl _) c1)⟩
  intro i idx l
  exact z i idx (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) small)) l)

theorem triangleInputs : RowInputs 0 := by
  refine ⟨C3,cutoff34,by decide,?_⟩
  intro n hn E _ _ high
  have t := tri n
  have he : E+20*n ≤ B n 2 := by unfold C3 C34 at high;omega
  exact ⟨cores3 hn he,fun _ _ big l r => rounding3 big l r⟩

theorem allTriangles :
    AtMost (fun n => H n 3) (fun n => n^3*(root n 3*root n 3)) :=
  lowOrders (p:=0) (by decide) (missingFromRows triangleInputs)

theorem triangleCount {v : Nat → Nat} (f : Formula26 0 v) :
    AtMost (fun n => dist (mainTerm 0 v n) (scaled 0 (M n 3) n)) (smallRate 0) :=
  (A34 (p:=0) (by decide) triangleInputs f).2

end GP.Tri
