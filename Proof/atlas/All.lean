import atlas.Case00
import atlas.Case01
import atlas.Case02
import atlas.Case03
import atlas.Case04
import atlas.Case05
import atlas.Case06
import atlas.Case07
import atlas.Case08
import atlas.Case09
import atlas.Case10
import atlas.Case11
import atlas.Case12
import atlas.Case13
import atlas.Case14
import atlas.Case15
import atlas.Case16
import atlas.Case17
import atlas.Case18
import atlas.Case19
import atlas.Case20
import atlas.Case21
import atlas.Case22
import atlas.Case23
import atlas.Case24
import atlas.Case25
import atlas.Case26
import atlas.Case27
import atlas.Case28
import atlas.Case29
import atlas.Case30
import atlas.Case31
import atlas.Case32
import atlas.Case33
import atlas.Case34
import atlas.Case35
import atlas.Case36
import atlas.Case37
import atlas.Case38
import atlas.Case39
import atlas.Case40
import atlas.Case41
import atlas.Case42

namespace Recolor.Catalog
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem allAtlases (s : Nat × List Nat) (h : s ∈ Discharging.catalog) : (atlas s).Valid := by
  simp only [Discharging.catalog, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact atlas00
  · exact atlas01
  · exact atlas02
  · exact atlas03
  · exact atlas04
  · exact atlas05
  · exact atlas06
  · exact atlas07
  · exact atlas08
  · exact atlas09
  · exact atlas10
  · exact atlas11
  · exact atlas12
  · exact atlas13
  · exact atlas14
  · exact atlas15
  · exact atlas16
  · exact atlas17
  · exact atlas18
  · exact atlas19
  · exact atlas20
  · exact atlas21
  · exact atlas22
  · exact atlas23
  · exact atlas24
  · exact atlas25
  · exact atlas26
  · exact atlas27
  · exact atlas28
  · exact atlas29
  · exact atlas30
  · exact atlas31
  · exact atlas32
  · exact atlas33
  · exact atlas34
  · exact atlas35
  · exact atlas36
  · exact atlas37
  · exact atlas38
  · exact atlas39
  · exact atlas40
  · exact atlas41
  · exact atlas42
end Recolor.Catalog
