import Anchor
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem scaleRow {n e q : Nat} (h : Row n e 3 q) (m : Nat) :
    Bound ((m:Int)*n) ((m:Int)*m*e) ((m:Int)*m*m*q) := by
  obtain ⟨G,sz,e1,q1⟩ := h
  have g := envelope G.rel (blow m G.w)
  rw [blowLen,growCount,growCount,e1,q1] at g
  have len : G.w.length=n := sz
  rw [len] at g
  simpa only [Int.ofNat_mul,show m^3=m*m*m by rw [Nat.pow_succ,Nat.pow_two], Nat.pow_two] using g

theorem errorTerms {a b m r : Int} (ap : 0<a) (bp : 0≤b) (mp : 0<m)
    (rp : 0≤r) (rm : r≤m) :
    0 ≤ m*m-r*r ∧ 0 ≤ (m*(3*b-2*a)-r)*(r*r)+m*m*m*(3*a) := by
  have mr : 0≤m*m-r*r := by
    rw [show m*m-r*r=(m-r)*(m+r) by ipoly]
    exact Int.mul_nonneg (by omega) (by omega)
  have f := Int.mul_nonneg (show 0≤m by omega) (show 0≤3*b+a-1 by omega)
  have g : 0≤m*(3*b+a)-r := by rw [Int.mul_sub,Int.mul_one] at f;omega
  have h := Int.mul_nonneg (show 0≤m by omega) (show 0≤3*a by omega)
  refine ⟨mr,?_⟩
  apply Int.le_trans (Int.add_nonneg (Int.mul_nonneg g (nn r)) (Int.mul_nonneg h mr))
  ipoly

theorem correct {n e q a b m r z k : Int} (ap : 0<a) (bp : 0≤b) (ba : b≤a)
    (mp : 0<m) (rp : 0≤r) (rm : r≤m) (mr : m*r=(a-b)*r)
    (small : 0≤m*b-r) (zp : 0≤z)
    (eq : mass n e a k=(a-b)*(a-b)+z+2*r)
    (graph : Bound (m*n) (m*m*e) (m*m*m*q)) :
    b*(a-b)*(a-b)+(3*b-a)*r ≤ energy n e q a + (a*(z+1)+3*a) := by
  have h := Int.mul_nonneg (nn m) zp
  obtain ⟨nn1,rem⟩ := errorTerms ap bp mp rp rm
  have inc : m*b-r ≤ m*a := by
    have := Int.mul_le_mul_of_nonneg_left ba (show 0≤m by omega)
    omega
  have d0 : debt (m*n) (m*m*e) (m*a) (m*b-r) k=m*m*z-r*r := by
    have u : m*r-(a-b)*r=0 := by omega
    calc
      _ = m*m*(mass n e a k-((a-b)*(a-b)+z+2*r))+
        (m*m*z-r*r)+2*m*(m*r-(a-b)*r) := by unfold debt mass; ipoly
      _ = _ := by rw [eq,u,Int.sub_self,Int.mul_zero,Int.mul_zero];omega
  have dc : -(m*m*(z+1)) ≤ debt (m*n) (m*m*e) (m*a) (m*b-r) k ∧
      debt (m*n) (m*m*e) (m*a) (m*b-r) k ≤ m*m*(z+1) := by
    have := nn r
    rw [d0,Int.mul_add,Int.mul_one]
    omega
  have le := graph _ _ k _ (Int.mul_pos mp ap) small inc dc.1 dc.2
  have factor : (m*b-r)*(m*a-(m*b-r))*(m*a-(m*b-r)) =
      m*m*m*(b*(a-b)*(a-b)+(3*b-a)*r)+(m*(3*b-2*a)-r)*(r*r) := by
    calc
      _ = m*m*m*(b*(a-b)*(a-b)+(3*b-a)*r)+(m*(3*b-2*a)-r)*(r*r)
        - m*m*(3*b-a)*(m*r-(a-b)*r) := by ipoly
      _ = _ := by rw [mr,Int.sub_self,Int.mul_zero];omega
  unfold gap at le
  have sc : energy (m*n) (m*m*e) (m*m*m*q) (m*a)=m*m*m*energy n e q a := by
    unfold energy;ipoly
  rw [sc,factor,show m*a*(m*m*(z+1))=m*m*m*(a*(z+1)) by ac_rfl] at le
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos mp mp) mp)
  rw [Int.mul_add (m*m*m) (energy _ _ _ _),Int.mul_add (m*m*m) (a*(z+1))]
  omega

end GP.Tri
