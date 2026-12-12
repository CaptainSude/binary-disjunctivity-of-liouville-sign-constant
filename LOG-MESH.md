# From an initial graph to the obstruction or the twist

[Initial.realize](Liouville/NilCatalogInitial.lean) proves the remaining conversion after the [local tower](LOCAL-TOWER.md) and [coefficient removal](COEFFICIENTS.md). Its only analytic input is the prime-counting statement used to get nonempty prime bands. The proof is in the core library.

## What the initial graph must supply

In addition to a sequence of local graphs and a rational bilinear law, the graph must satisfy [alignment](Liouville/TileBlock.lean). At scale $i$ there is a real $Y$ between half the integer graph scale and that scale. The positions lie in $[Y,2Y]$, with at most $Y$ positions. For an edge $(x,y,p,q)$ the indices $\lfloor100Px/q\rfloor$ and $\lfloor100Py/p\rfloor$ agree. This retains the grouping used in the original sieve. The narrow-edge condition alone does not imply this identity.

The two alternatives are explicit in [Initial](Liouville/NilCatalogInitial.lean).

* A nonzero alternating integral commutator matrix $J$ occurs in one central coordinate, with product term $[a,b]_J/2$. The input excludes a bounded polynomial plus an integer-valued polynomial for each nonzero horizontal character on the original windows.
* A single continuous observable on a torus, with bounded periodic weights, has the stated correlations on the original separated windows. [Sampled](Liouville/TileTorus.lean) ties every real position to an integer starting point, with $Lx=\lfloor Lx\rfloor$, and controls the ratio of the ambient length to the number of window lengths.

## Building the mesh

The sequence [Run](Liouville/TileRun.lean) keeps the vertex and edge labels of the input graph. The polynomial at position $x$ is evaluated at $W x\exp(t/Y)$ for local time $|t|\le1/5$ and $W=mL$, with $m$ the multiplier of the lift. The time shift between vertices is $Y\log(p/q)$. [The shift identity](Liouville/TileLog.lean) puts the two polynomial evaluations at the exact arguments of the lifted relation.

[TileSpeed](Liouville/TileSpeed.lean) and [TileProfileGrowth](Liouville/TileProfileGrowth.lean) bound the path and the variation of its logarithmic derivatives by a fixed power of $Y$. [TileLocal](Liouville/TileLocal.lean) uses interpolation to bound the first derivative of the original left error independently of $Y$. [TileRelated](Liouville/TileRelated.lean) differentiates the exact edge relation. [TileUniformGrid](Liouville/TileUniformGrid.lean) provides a polynomial number of closed cells with disjoint interiors and a uniform lower bound on their widths.

For each cell use the negative integer floor of the horizontal position at the left endpoint as the translation $\ell$. If $a$ is the horizontal path, $d$ its derivative and $z$ the derivative in the chosen central coordinate, use as color the integer floors of $d$ and
$$
 z-[a,d]_J/2-[\ell,d]_J.
$$
[TileUniform](Liouville/TileUniform.lean) proves a constant bound throughout the cell after normalization. On an overlap the rational edge correction $g$ combines with the two translations into $c=g+\ell_x-\ell_y$. The normalized positions and the left error bound $c$. It ranges over a fixed finite grid. [TileAdjoint](Liouville/TileAdjoint.lean) proves that the two colors match under the corresponding finite family of linear maps, in both directions. Only one central component is needed, and the abelian case uses zero.

[TilePalette](Liouville/TilePalette.lean) enumerates exactly the colors in use. [TileMesh](Liouville/TileMesh.lean) specifies their occupied lengths, symmetric relations and actual overlap averages. [Scene.construct](Liouville/TileConstruct.lean) assembles the data after removal of a finite prefix. The earlier density, mixing and interpolation arguments now apply to this mesh.

## Returning to the original coordinates

[TileOriginal](Liouville/TileOriginal.lean) expresses the horizontal discrepancy on the original parameter as a polynomial which is integer-valued after multiplication by a common denominator. [TileNonabelian](Liouville/TileNonabelian.lean) transfers the obstruction back to the original graph and uses the given exclusion.

In the other case [TileRemainder](Liouville/TileRemainder.lean) explicitly constructs integer polynomials describing the periodic correction. [TileAngles](Liouville/TileAngles.lean) converts to radians and gives the exact physical clock for every integer sample. [TileRealize](Liouville/TileRealize.lean) combines these identities with the original correlations and produces the real torus data required by the earlier Fourier and twist argument.

The initial graphs used here are supplied by the [construction from correlated windows](INITIAL-GRAPH.md).
