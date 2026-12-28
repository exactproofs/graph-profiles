import Blow
import Shift
import Multipart
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem onePow (m : Int) : m^1=m := by rw [Int.pow_succ];exact Int.one_mul m

theorem natPow (m k : Nat) : ((m^k:Nat):Int)=(m:Int)^k := by
  induction k with
  | zero => rfl
  | succ k h => rw [Nat.pow_succ,Int.ofNat_mul,h,Int.pow_succ]

def sat (R : Relation) (w : Word) := Bound w.length (c R w 2) (c R w 3)

theorem atScale (R : Relation) {x y : Nat} (off : R.edge x y=false)
    (a b m : Nat) (w : Word) (k : Nat) :
    (c R (List.replicate a x ++ (List.replicate b y ++ blow m w)) (k+1) : Int) =
      (m:Int)^(k+1)*c R w (k+1) +
      (m:Int)^k*((c R (w.filter (R.edge x)) k : Int)*a +
        (c R (w.filter (R.edge y)) k : Int)*b) := by
  have empty : (List.replicate b y).filter (R.edge x) = [] :=
    List.filter_eq_nil_iff.mpr (fun z hz => by rw [List.eq_of_mem_replicate hz,off];decide)
  rw [addCopies,addCopies,List.filter_append,empty,List.nil_append,growFilter,growFilter,
    growCount,growCount,growCount]
  simp only [Int.ofNat_add,Int.ofNat_mul,natPow]
  rw [Int.mul_add,←Int.add_assoc]
  ac_rfl

theorem plainScale (R : Relation) {x y : Nat} (off : R.edge x y=false)
    (a b : Nat) (w : Word) (k : Nat) :
    (c R (List.replicate a x ++ (List.replicate b y ++ w)) (k+1) : Int) =
      (c R w (k+1) : Int) +
      ((c R (w.filter (R.edge x)) k : Int)*a + (c R (w.filter (R.edge y)) k : Int)*b) := by
  have empty : (List.replicate b y).filter (R.edge x) = [] :=
    List.filter_eq_nil_iff.mpr (fun z hz => by rw [List.eq_of_mem_replicate hz,off];decide)
  rw [addCopies,addCopies,List.filter_append,empty,List.nil_append]
  simp only [Int.ofNat_add,Int.ofNat_mul]
  ac_rfl

theorem rescaleForm (u v X Y x y m a : Int) :
    m*m*a + m*(u*X+v*Y) = m*m*(a+(u*x+v*y))+m*(u*(X-m*x)+v*(Y-m*y)) ∧
    m*m*m*a + m*m*(u*X+v*Y) = m*m*m*(a+(u*x+v*y))+m*m*(u*(X-m*x)+v*(Y-m*y)) := by
  constructor <;> ipoly

theorem pairReduce (R : Relation) {x y : Nat} (off : R.edge x y=false)
    (a b : Nat) (s : Stock)
    (ih : ∀ t : Stock, t.length ≤ s.length+1 → sat R (expand t)) :
    sat R (expand ((x,a)::(y,b)::s)) := by
  by_cases az : a=0
  · subst a
    simpa only [expand,List.replicate_zero,List.nil_append] using ih ((y,b)::s) (by simp)
  by_cases bz : b=0
  · subst b
    simpa only [expand,List.replicate_zero,List.nil_append] using ih ((x,a)::s) (by simp)
  let w := expand s
  let W := expand ((x,a)::(y,b)::s)
  intro d l k f dp lo hi p q
  by_cases bd : l=0 ∨ l=d
  · exact onBorder (positive R W) dp (by omega) bd
  let u := c R (w.filter (R.edge x))
  let v := c R (w.filter (R.edge y))
  apply move (x:=a) (y:=b) (u:=u 1) (v:=v 1) (s:=u 2) (r:=v 2)
    (by omega) (by omega) (by omega) (by omega) p q
  intro m X Y hm hx hy
  let A := X.toNat
  let B' := Y.toNat
  let M := m.toNat
  let T := stretchBy M s
  let P := expand ((x,A)::(y,B')::T)
  have short : T.length=s.length := by simp [T,stretchBy]
  have sub : X=0 ∨ Y=0 → sat R P := by
    rintro (zero|zero)
    · have h : A=0 := by simp [A,zero]
      simpa only [P,h,expand,List.replicate_zero,List.nil_append] using ih ((y,B')::T) (by simp [short])
    · have h : B'=0 := by simp [B',zero]
      simpa only [P,h,expand,List.replicate_zero,List.nil_append] using ih ((x,A)::T) (by simp [short])
  have im : (M : Int)=m := Int.toNat_of_nonneg (by omega)
  have ix : (A : Int)=X := Int.toNat_of_nonneg hx
  have iy : (B' : Int)=Y := Int.toNat_of_nonneg hy
  have L : (P.length:Int)=m*W.length+(X-m*a)+(Y-m*b) := by
    simp only [P,W,T,expand,grow,List.length_append,blowLen,List.length_replicate,
      Int.ofNat_add,Int.ofNat_mul,im,ix,iy]
    ipoly
  have E : (c R P 2:Int)=m*m*c R W 2 + m*((u 1:Int)*(X-m*a)+(v 1:Int)*(Y-m*b)) := by
    unfold P W T
    rw [expand,expand,expand,expand,grow,atScale R off A B' M w 1,plainScale R off a b w 1,im,ix,iy]
    rw [show (m:Int)^(1+1)=m*m by rw [Int.pow_succ,onePow],onePow]
    exact (rescaleForm _ _ _ _ _ _ _ _).1
  have Q : (c R P 3:Int)=m*m*m*c R W 3 + m*m*((u 2:Int)*(X-m*a)+(v 2:Int)*(Y-m*b)) := by
    unfold P W T
    rw [expand,expand,expand,expand,grow,atScale R off A B' M w 2,plainScale R off a b w 2,im,ix,iy]
    rw [Int.pow_succ m 2,show (m:Int)^2=m*m by rw [Int.pow_succ,onePow]]
    exact (rescaleForm _ _ _ _ _ _ _ _).2
  dsimp only
  rw [←L,←E,←Q]
  exact ⟨positive R P,sub⟩

end GP.Tri
