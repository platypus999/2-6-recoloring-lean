import reducibility.FromPlan

namespace Recolor.Peel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case01Plan : Plan := (.step [0, 1, 2] [(0,1), (0,2), (1,2)] .done)
theorem case01_reducible : (Catalog.build (5,[5,5])).patch.Reducible :=
  reducible_of_plan (5,[5,5]) (by decide +kernel) case01Plan (by decide +kernel) (by decide +kernel)

def case02Plan : Plan := (.step [0, 1, 3] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [2] [] .done))
theorem case02_reducible : (Catalog.build (5,[5,6,5])).patch.Reducible :=
  reducible_of_plan (5,[5,6,5]) (by decide +kernel) case02Plan (by decide +kernel) (by decide +kernel)

def case03Plan : Plan := (.step [0, 1] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [2, 3] [(2,3)] .done))
theorem case03_reducible : (Catalog.build (5,[5,6,6])).patch.Reducible :=
  reducible_of_plan (5,[5,6,6]) (by decide +kernel) case03Plan (by decide +kernel) (by decide +kernel)

def case04Plan : Plan := (.step [0, 1, 4] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [2, 3] [(2,3)] .done))
theorem case04_reducible : (Catalog.build (5,[5,6,7,5])).patch.Reducible :=
  reducible_of_plan (5,[5,6,7,5]) (by decide +kernel) case04Plan (by decide +kernel) (by decide +kernel)

def case05Plan : Plan := (.step [0, 1] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (2,3), (3,4), (4,5)] (.step [4, 5] [(2,3), (3,4), (4,5)] (.step [2, 3] [(2,3)] .done)))
theorem case05_reducible : (Catalog.build (5,[5,6,7,6,7])).patch.Reducible :=
  reducible_of_plan (5,[5,6,7,6,7]) (by decide +kernel) case05Plan (by decide +kernel) (by decide +kernel)

def case06Plan : Plan := (.step [1, 2, 3] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [0] [] .done))
theorem case06_reducible : (Catalog.build (6,[5,5,5])).patch.Reducible :=
  reducible_of_plan (6,[5,5,5]) (by decide +kernel) case06Plan (by decide +kernel) (by decide +kernel)

def case07Plan : Plan := (.step [1, 2] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [0, 3] [(0,3)] .done))
theorem case07_reducible : (Catalog.build (6,[5,5,6])).patch.Reducible :=
  reducible_of_plan (6,[5,5,6]) (by decide +kernel) case07Plan (by decide +kernel) (by decide +kernel)

def case08Plan : Plan := (.step [0, 2] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [3] [] (.step [1] [] .done)))
theorem case08_reducible : (Catalog.build (5,[6,5,6])).patch.Reducible :=
  reducible_of_plan (5,[6,5,6]) (by decide +kernel) case08Plan (by decide +kernel) (by decide +kernel)

def case09Plan : Plan := (.step [0, 1, 3] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [2] [] .done))
theorem case09_reducible : (Catalog.build (5,[5,7,5])).patch.Reducible :=
  reducible_of_plan (5,[5,7,5]) (by decide +kernel) case09Plan (by decide +kernel) (by decide +kernel)

def case10Plan : Plan := (.step [0, 1] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [2, 3, 4] [(2,3), (3,4)] .done))
theorem case10_reducible : (Catalog.build (5,[5,7,6,6])).patch.Reducible :=
  reducible_of_plan (5,[5,7,6,6]) (by decide +kernel) case10Plan (by decide +kernel) (by decide +kernel)

def case11Plan : Plan := (.step [0] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (2,3), (3,4), (4,5)] (.step [1, 2, 3, 4, 5] [(1,2), (1,5), (2,3), (3,4), (4,5)] .done))
theorem case11_reducible : (Catalog.build (5,[6,6,6,6,6])).patch.Reducible :=
  reducible_of_plan (5,[6,6,6,6,6]) (by decide +kernel) case11Plan (by decide +kernel) (by decide +kernel)

def case12Plan : Plan := (.step [0] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (2,3), (3,4), (4,5)] (.step [1, 2, 3, 4] [(1,2), (1,5), (2,3), (3,4), (4,5)] (.step [5] [] .done)))
theorem case12_reducible : (Catalog.build (5,[6,6,6,6,7])).patch.Reducible :=
  reducible_of_plan (5,[6,6,6,6,7]) (by decide +kernel) case12Plan (by decide +kernel) (by decide +kernel)

def case13Plan : Plan := (.step [1, 2] [(0,1), (0,2), (0,3), (1,2)] (.step [0] [] (.step [3] [] .done)))
theorem case13_reducible : (Catalog.build (6,[5,5,0,5])).patch.Reducible :=
  reducible_of_plan (6,[5,5,0,5]) (by decide +kernel) case13Plan (by decide +kernel) (by decide +kernel)

def case14Plan : Plan := (.step [3] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [0, 2, 4] [(0,2), (0,4)] (.step [1] [] .done)))
theorem case14_reducible : (Catalog.build (6,[5,6,5,6])).patch.Reducible :=
  reducible_of_plan (6,[5,6,5,6]) (by decide +kernel) case14Plan (by decide +kernel) (by decide +kernel)

def case17Plan : Plan := (.step [2] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [0, 1, 3] [(0,1), (0,3)] (.step [4] [] .done)))
theorem case17_reducible : (Catalog.build (6,[6,5,6,6])).patch.Reducible :=
  reducible_of_plan (6,[6,5,6,6]) (by decide +kernel) case17Plan (by decide +kernel) (by decide +kernel)

def case18Plan : Plan := (.step [1, 2, 3] [(0,1), (0,2), (0,3), (1,2), (2,3)] (.step [0] [] .done))
theorem case18_reducible : (Catalog.build (7,[5,5,5])).patch.Reducible :=
  reducible_of_plan (7,[5,5,5]) (by decide +kernel) case18Plan (by decide +kernel) (by decide +kernel)

def case19Plan : Plan := (.step [1, 2] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [3, 4] [(0,3), (3,4)] (.step [0] [] .done)))
theorem case19_reducible : (Catalog.build (7,[5,5,6,5])).patch.Reducible :=
  reducible_of_plan (7,[5,5,6,5]) (by decide +kernel) case19Plan (by decide +kernel) (by decide +kernel)

def case20Plan : Plan := (.step [1, 2] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [0, 3] [(0,3), (3,4)] (.step [4] [] .done)))
theorem case20_reducible : (Catalog.build (7,[5,5,6,6])).patch.Reducible :=
  reducible_of_plan (7,[5,5,6,6]) (by decide +kernel) case20Plan (by decide +kernel) (by decide +kernel)

def case21Plan : Plan := (.step [1, 2] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (2,3), (3,4), (4,5)] (.step [0, 3] [(0,3), (3,4), (4,5)] (.step [4, 5] [(4,5)] .done)))
theorem case21_reducible : (Catalog.build (7,[5,5,6,7,5])).patch.Reducible :=
  reducible_of_plan (7,[5,5,6,7,5]) (by decide +kernel) case21Plan (by decide +kernel) (by decide +kernel)

def case22Plan : Plan := (.step [2, 3] [(0,1), (0,2), (0,3), (0,4), (2,3), (3,4)] (.step [0, 4] [(0,4)] (.step [1] [] .done)))
theorem case22_reducible : (Catalog.build (7,[5,0,5,5,6])).patch.Reducible :=
  reducible_of_plan (7,[5,0,5,5,6]) (by decide +kernel) case22Plan (by decide +kernel) (by decide +kernel)

def case32Plan : Plan := (.step [1, 2, 3, 4] [(0,1), (0,2), (0,3), (0,4), (1,2), (2,3), (3,4)] (.step [0] [] .done))
theorem case32_reducible : (Catalog.build (8,[5,5,5,5])).patch.Reducible :=
  reducible_of_plan (8,[5,5,5,5]) (by decide +kernel) case32Plan (by decide +kernel) (by decide +kernel)

def case33Plan : Plan := (.step [1, 2, 3] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (2,3), (3,4), (4,5)] (.step [0, 4] [(0,4), (4,5)] (.step [5] [] .done)))
theorem case33_reducible : (Catalog.build (8,[5,5,5,6,6])).patch.Reducible :=
  reducible_of_plan (8,[5,5,5,6,6]) (by decide +kernel) case33Plan (by decide +kernel) (by decide +kernel)

def case34Plan : Plan := (.step [2, 3, 4] [(0,1), (0,2), (0,3), (0,4), (0,5), (2,3), (3,4), (4,5)] (.step [0, 5] [(0,5)] (.step [1] [] .done)))
theorem case34_reducible : (Catalog.build (8,[5,0,5,5,5,6])).patch.Reducible :=
  reducible_of_plan (8,[5,0,5,5,5,6]) (by decide +kernel) case34Plan (by decide +kernel) (by decide +kernel)

def case36Plan : Plan := (.step [4, 5] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (2,3), (3,4), (4,5)] (.step [1, 2, 3] [(0,3), (1,2), (2,3)] (.step [0] [] .done)))
theorem case36_reducible : (Catalog.build (8,[5,5,6,5,5])).patch.Reducible :=
  reducible_of_plan (8,[5,5,6,5,5]) (by decide +kernel) case36Plan (by decide +kernel) (by decide +kernel)

def case37Plan : Plan := (.step [1, 2] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (2,3), (3,4), (4,5)] (.step [3, 4] [(0,3), (3,4), (4,5)] (.step [0] [] (.step [5] [] .done))))
theorem case37_reducible : (Catalog.build (8,[5,5,6,5,6])).patch.Reducible :=
  reducible_of_plan (8,[5,5,6,5,6]) (by decide +kernel) case37Plan (by decide +kernel) (by decide +kernel)

def case41Plan : Plan := (.step [1, 2, 3, 4, 5] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (2,3), (3,4), (4,5)] (.step [0] [] .done))
theorem case41_reducible : (Catalog.build (9,[5,5,5,5,5])).patch.Reducible :=
  reducible_of_plan (9,[5,5,5,5,5]) (by decide +kernel) case41Plan (by decide +kernel) (by decide +kernel)

def case42Plan : Plan := (.step [4, 5] [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (2,3), (3,4), (4,5)] (.step [1, 2, 3] [(0,3), (1,2), (2,3)] (.step [0] [] .done)))
theorem case42_reducible : (Catalog.build (9,[5,5,6,5,5])).patch.Reducible :=
  reducible_of_plan (9,[5,5,6,5,5]) (by decide +kernel) case42Plan (by decide +kernel) (by decide +kernel)

def case43Plan : Plan := (.step [1, 2, 3, 4, 5, 6] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (2,3), (3,4), (4,5), (5,6)] (.step [0] [] .done))
theorem case43_reducible : (Catalog.build (10,[5,5,5,5,5,5])).patch.Reducible :=
  reducible_of_plan (10,[5,5,5,5,5,5]) (by decide +kernel) case43Plan (by decide +kernel) (by decide +kernel)

#print axioms case43_reducible

end Recolor.Peel
