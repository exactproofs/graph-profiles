import Init
namespace GP.Tri
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

macro "ipoly" : tactic => `(tactic| (
  try simp only [Int.sub_eq_add_neg, Int.mul_add,Int.add_mul,Int.neg_mul, Int.mul_neg,Int.neg_neg, Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero, Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  try simp only [←Int.mul_assoc]
  all_goals omega))

theorem nn (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  have k := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
  rw [Int.neg_mul, Int.mul_neg,Int.neg_neg] at k
  exact k

def energy (n e q d : Int) := 3*q+n*n*n-3*n*e-2*d*n*n+4*d*e+d*d*n
def debt (n e d b k : Int) := n*n-2*e-2*d*n+k*d*d-(d-b)*(d-b)
def gap (n e q d b f : Int) := energy n e q d-b*(d-b)*(d-b)+d*f

theorem affine (n e q d b f v z : Int) :
    gap (n+v) (e+(n-b)*v) (q+z) d (b+v) f =
    gap n e q d b f + 3*(z+(n*b-e-b*b)*v) := by
  unfold gap energy
  ipoly

theorem constant (n e d b k v : Int) :
    debt (n+v) (e+(n-b)*v) d (b+v) k = debt n e d b k := by
  unfold debt
  ipoly

theorem homogen (n e q d b k f m : Int) :
    gap (m*n) (m*m*e) (m*m*m*q) (m*d) (m*b) (m*m*f) = m*m*m*gap n e q d b f ∧
    debt (m*n) (m*m*e) (m*d) (m*b) k = m*m*debt n e d b k := by
  unfold gap energy debt
  constructor <;> ipoly

end GP.Tri
