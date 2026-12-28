import Statements
import AreaCounts
namespace Audit
set_option autoImplicit false
set_option maxHeartbeats 2400000
theorem count : Paper.TwoTerms := by
  intro d hd
  exact GP.Joint.area_count d hd
theorem leading : Paper.MainLimit := by
  intro d hd
  exact GP.Joint.leading_limit d hd
theorem second : Paper.SecondLimit := by
  intro d hd
  exact GP.Joint.second_limit d hd
end Audit
