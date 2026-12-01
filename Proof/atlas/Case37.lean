import atlas.Catalog
namespace Recolor.Catalog
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem atlas37 : (atlas (8, [6,5,5,6,6,5])).Valid := by
  constructor <;> decide +kernel
end Recolor.Catalog
