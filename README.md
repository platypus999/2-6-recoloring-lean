# Six-color reconfiguration of planar graphs

This repository contains the Lean 4 proof of the planar $(2,6)$-mixing theorem: For every finite simple planar graph $G$, the configuration graph $\mathcal{C}_{2,6}(G)$, the graph of proper $6$-colorings connecting colorings that differ at at most $2$ vertices, is connected. 
[Lean proof](Proof/PaperTheorem.lean#L44)

## Check the proof

With `git` and `elan`, run the following:

```sh
lake exe cache get
lake build
```

The project pins Lean 4.34.0-rc2. 
The build reports the axioms of `Recolor.Paper.theorem3` as `propext`, `Classical.choice`, and `Quot.sound`.
