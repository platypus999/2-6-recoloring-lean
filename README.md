# Six-color reconfiguration of planar graphs

This repository contains the Lean 4 proof of Theorem 3 of *Finding Paths Between Graph Colorings under Extended Adjacency*. For every finite simple planar graph and every integer $k \ge 2$, the graph of proper six-colorings is connected when a move may recolor up to $k$ vertices simultaneously. [Theorem 3 in Lean](Proof/PaperTheorem.lean#L44)

## Check the proof

With Git and elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The project pins Lean 4.34.0-rc2. The build reports the axioms of `Recolor.Paper.theorem3` as `propext`, `Classical.choice`, and `Quot.sound`.
