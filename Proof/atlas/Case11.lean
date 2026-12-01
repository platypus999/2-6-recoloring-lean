import atlas.Catalog
namespace Recolor.Catalog
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem atlas11 : (atlas (5, [6,6,6,6,7])).Valid := by
  constructor <;> decide +kernel
end Recolor.Catalog
