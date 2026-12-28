import Remainder
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem compareCost {n e a b r w z q p : Int}
    (len : a+b+w=n) (wp : 0≤w) (bp : 0≤b) (zp : 0≤z) (small : (a+1)*z≤w)
    (src : energy n e p a = b*(a-b)*(a-b)+(a+1)*z+(3*n-4*a)*r)
    (low : b*(a-b)*(a-b)+(3*b-a)*r ≤ energy n e q a+(a*(z+1)+3*a)) :
    3*(p-r*w-q) ≤ 4*n := by
  have delta : energy n e p a-energy n e q a = 3*(p-q) := by unfold energy;ipoly
  have h : (3*n-4*a)*r = (3*b-a)*r + 3*(r*w) := by rw [←len];ipoly
  rw [h] at src
  rw [Int.mul_add a,Int.mul_one] at low
  rw [Int.add_mul,Int.one_mul] at small src
  omega

/-- All edge levels, with no density restriction. -/
theorem pointBound {n i E a b r q : Nat} {u : Word} (p : Point n i E a b u r)
    (pa : 1≤a) (row : ∀ m : Nat, Bound ((m:Int)*n) ((m:Int)*m*E) ((m:Int)*m*m*q)) :
    elem (a::b::u) 3 ≤ q+r*elem u 1+2*n := by
  obtain ⟨z,hz,sz,cost,eq⟩ := pointCost p
  let m := max 1 (a-b)
  have bd := p.stage.last
  have size := p.stage.sz
  have res := p.reserve
  have mp : 0<(m:Int) := by unfold m;omega
  have rm : (r:Int)≤m := by unfold m;omega
  have mr : (m:Int)*r=((a:Int)-b)*r := by
    by_cases zero : r=0
    · simp [zero]
    rw [show (m:Int)=((a:Int)-b) by unfold m;omega]
  have small : 0≤(m:Int)*b-r := by
    by_cases e : b=0
    · have h := p.zero e
      simp [e,h]
    have h := Int.mul_le_mul_of_nonneg_left (show 1≤(b:Int) by omega) (show 0≤(m:Int) by omega)
    rw [Int.mul_one] at h;omega
  have g := correct (by omega) (by omega) (by omega) mp (by omega) rm mr small
    hz cost (row m)
  have x := compareCost (w:=total id u) (by omega) (by omega) (by omega) hz sz eq g
  rw [GP.Digits.first]
  rw [←Int.ofNat_mul] at x
  omega

theorem pointLower {n i E a b r q : Nat} {u : Word} (p : Point n i E a b u r)
    (pa : 1≤a) (row : Row n E 3 q) :
    elem (a::b::u) 3 ≤ q+r*elem u 1+2*n := pointBound p pa (scaleRow row)

theorem nearMarker {n E z q : Nat} (m : Marker n 1 E z) (h : Row n E 3 q) :
    z ≤ q+2*n := by
  cases m with
  | zero _ => omega
  | positive _ _ idx _ _ pt le _ =>
    obtain ⟨v,hv,vl⟩ := rowDown (k:=1) h le
    have := pointLower pt (pointPositive pt.stage idx) hv
    simp only [show 1+2=3 by rfl]
    omega

end GP.Tri
