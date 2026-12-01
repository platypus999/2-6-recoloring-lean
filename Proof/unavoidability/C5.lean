import unavoidability.Checker

namespace Recolor.Discharging

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem verify_degree_5 : verify 5 [] 5 = true := by rfl

end Recolor.Discharging
