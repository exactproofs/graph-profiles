import Positive
namespace GP.Tri
open GP GP.Rows GP.Digits GP.Digits.Next
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


theorem plusPos {z : Int} (hz : 0≤z) {y : Int} : y ≤ y+z := by omega

def mass (n e d j : Int) := n*n-2*e-2*d*n+j*d*d

theorem block (n e q d w j l : Int) :
    energy (n+w) (e+w*n) (q+w*e) d =
      energy n e q d+w*(d-w)*(d-w) ∧
    mass (n+w) (e+w*n) d (j+l) =
      mass n e d j+(w*w-2*d*w+l*d*d) := by
  unfold energy mass
  constructor <;> ipoly

theorem oneBlock {w d b : Int} (hw : 0≤w) (lo : 0≤b) (hi : b≤d) :
    ∃ l : Int, b*(w*w-2*d*w+l*d*d) ≤ w*(d-w)*(d-w) ∧
    -(d-b)*(d-b)*(w*w-2*d*w+l*d*d) ≤ (2*d-b)*(w*(d-w)*(d-w)) := by
  by_cases big : b≤w
  · have a := Int.mul_nonneg (show 0≤w-b by omega) (nn (d-w))
    have z := Int.mul_nonneg (Int.add_nonneg (nn (d-b))
      (Int.mul_nonneg (show 0≤2*d-b by omega) hw)) (nn (d-w))
    refine ⟨1,?_,?_⟩
    · apply Int.le_trans (plusPos a)
      ipoly
    · apply Int.le_trans (plusPos z)
      ipoly
  have a := Int.mul_nonneg lo (Int.mul_nonneg hw (show 0≤2*d-w by omega))
  have g := Int.mul_nonneg hw (nn (d-w))
  have z := Int.mul_nonneg (Int.mul_nonneg hw (show 0≤b-w by omega))
    (Int.add_nonneg (Int.mul_nonneg (show 0≤d by omega) (show 0≤d-b+(d-w) by omega))
      (Int.mul_nonneg (show 0≤d-w by omega) (show 0≤d-b by omega)))
  refine ⟨0,Int.le_trans ?_ (show 0≤w*(d-w)*(d-w) by rw [Int.mul_assoc];exact g),?_⟩
  · apply Int.le_trans (plusPos a)
    ipoly
  · apply Int.le_trans (plusPos z)
    ipoly

theorem inventory (u : Word) {d b : Int} (lo : 0≤b) (hi : b≤d) :
    ∃ j : Int, b*mass (total id u) (elem u 2) d j ≤
        energy (total id u) (elem u 2) (elem u 3) d ∧
      -(d-b)*(d-b)*mass (total id u) (elem u 2) d j ≤
        (2*d-b)*energy (total id u) (elem u 2) (elem u 3) d := by
  induction u with
  | nil =>
    refine ⟨0,?_⟩
    change b*mass 0 0 d 0 ≤ energy 0 0 0 d ∧
      -(d-b)*(d-b)*mass 0 0 d 0 ≤ (2*d-b)*energy 0 0 0 d
    simp [mass,energy]
  | cons w u ih =>
    obtain ⟨j,a,z⟩ := ih
    obtain ⟨l,c,h⟩ := oneBlock (w:=w) (by omega) lo hi
    have r := block (total id u) (elem u 2) (elem u 3) d w j l
    refine ⟨j+l,?_⟩
    rw [total,elemStep w u 1,elemStep w u 2,GP.Digits.first,show 1+1=2 by rfl,show 2+1=3 by rfl]
    simp only [id_eq, Int.ofNat_add, Int.ofNat_mul,r.1,r.2]
    rw [Int.mul_add b,Int.mul_add (-(d-b)*(d-b)),Int.mul_add (2*d-b)]
    exact ⟨Int.add_le_add a c, Int.add_le_add z h⟩

theorem closeMass {d b k f n e q j : Int} (pos : 0<d)
    (lo : 0≤b) (hi : b≤d) (ok : -f ≤ debt n e d b k) (ok' : debt n e d b k ≤ f)
    (a : b*mass n e d j ≤ energy n e q d)
    (z : -(d-b)*(d-b)*mass n e d j ≤ (2*d-b)*energy n e q d) :
    0 ≤ gap n e q d b f := by
  have fp : 0≤f := by omega
  by_cases cmp : k≤j
  · have r := Int.mul_nonneg (show 0≤j-k by omega) (nn d)
    have v : (d-b)*(d-b)-f ≤ mass n e d j := by
      have eq : mass n e d j = debt n e d b k + (d-b)*(d-b)+(j-k)*(d*d) := by unfold debt mass;ipoly
      omega
    have := Int.mul_le_mul_of_nonneg_left v lo
    have h := Int.mul_nonneg (show 0≤d-b by omega) fp
    unfold gap
    rw [Int.mul_sub,← Int.mul_assoc] at this
    rw [Int.sub_mul] at h
    omega
  have r := Int.mul_nonneg (show 0≤k-j-1 by omega) (nn d)
  have v : mass n e d j ≤ (d-b)*(d-b)-d*d+f := by
    have eq : mass n e d j + (k-j-1)*(d*d) =
        (d-b)*(d-b)-d*d+debt n e d b k := by unfold debt mass;ipoly
    omega
  have h := Int.mul_nonneg (show 0≤(2*d-b)*d-(d-b)*(d-b) by
    have r : (2*d-b)*d-(d-b)*(d-b)=d*d+b*(d-b) := by ipoly
    rw [r];exact Int.add_nonneg (nn d) (Int.mul_nonneg lo (by omega))) fp
  apply Int.le_of_mul_le_mul_left _ (show 0<2*d-b by omega)
  rw [Int.mul_zero]
  have u := Int.mul_le_mul_of_nonneg_left v (nn (d-b))
  have e1 : 0≤ (2*d-b)*energy n e q d + (d-b)*(d-b)*mass n e d j := by
    rw [Int.neg_mul,Int.neg_mul] at z;omega
  apply Int.le_trans (Int.add_nonneg (Int.add_nonneg e1 h)
    (show 0 ≤ (d-b)*(d-b)*((d-b)*(d-b)-d*d+f) - (d-b)*(d-b)*mass n e d j by omega))
  unfold gap
  generalize energy n e q d=t, mass n e d j=s
  ipoly

end GP.Tri
