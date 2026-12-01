import ambient.Rotation

namespace Recolor.Separation
open FourColor

/-- A finite connected simple triangulation of the sphere. The triangular
faces are the nodes of this dual hypermap, and primal vertices are its faces. -/
structure Host where
  D : Type
  finite : Finite D
  G : Hypermap D
  spherical : G.PlanarPlainCubicConnected
  loopless : G.Bridgeless
  simple : SimpleEdges G

attribute [instance] Host.finite

abbrev Host.V (H : Host) := Vertex H.G
abbrev Host.adj (H : Host) := Adjacent H.G

end Recolor.Separation
