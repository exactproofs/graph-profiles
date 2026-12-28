import Statements
import ProfileRegion

namespace Audit
open GP.Affine.Boundary
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem allOrders : Paper.AllOrders := by
  intro d hd
  exact GP.Profiles.all_sizes d hd

theorem stirEq (a j : ℕ) : Paper.signedStirling a j = stir a j := by
  induction a generalizing j with
  | zero => cases j <;> rfl
  | succ a ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [Paper.signedStirling, stir, ih]

theorem zeta : Paper.AreaZeta := by
  intro d hd
  simp only [stirEq]
  exact GP.Profiles.profile_zeta d hd

end Audit
