# The Liouville-Sign Constant Is Binary Disjunctive

[Read the paper](liouville.pdf) · [Edit the LaTeX](liouville.tex) · [Open the proof guide](../README.md)

Every finite binary word occurs arbitrarily far out in the expansion built from the parity of the number of prime factors, counted with multiplicity. The paper presents the central calculations. The accompanying Lean development proves the deduction from eleven external statements, including Dirichlet GRH. The [external inputs](../LITERATURE.md) describe the mathematical translations that still require independent review.

## From the paper to Lean

Each page footer lists a selection of Lean modules. The table links directly to those files. The paper numbers the first digit by 1. In Lean the index of that digit is 0.

| Page | Topic | Lean files |
| --- | --- | --- |
| 1 | Statement and digits | [Digits](../Liouville/Digits.lean) · [LaunchFinish](../Liouville/LaunchFinish.lean) · [TowerLiterature](../Liouville/TowerLiterature.lean) |
| 2 | Two predictions from one missing word | [PrimeSelection](../Liouville/PrimeSelection.lean) · [Replacement](../Liouville/Replacement.lean) · [TilePartition](../Liouville/TilePartition.lean) · [ExactTiles](../Liouville/ExactTiles.lean) · [LabelRate](../Liouville/LabelRate.lean) |
| 3 | Looking at integers with many prime divisors | [CountFrequency](../Liouville/CountFrequency.lean) · [LogSeed](../Liouville/LogSeed.lean) · [CommonMoment](../Liouville/CommonMoment.lean) · [MixedDivision](../Liouville/MixedDivision.lean) · [Counts](../Liouville/Counts.lean) |
| 4 | One operator for every count | [ProjectedGroups](../Liouville/ProjectedGroups.lean) · [ReturnComparison](../Liouville/ReturnComparison.lean) · [Counts](../Liouville/Counts.lean) · [Fixed](../Liouville/Fixed.lean) · [Return](../Liouville/Return.lean) |
| 5 | Bringing the test back to a fixed scale | [ShortIntervals](../Liouville/ShortIntervals.lean) · [ReturnFit](../Liouville/ReturnFit.lean) · [ReturnStop](../Liouville/ReturnStop.lean) · [ReturnBottom](../Liouville/ReturnBottom.lean) · [Return](../Liouville/Return.lean) |
| 6 | From correlated windows to a graph | [NilCatalogFinish](../Liouville/NilCatalogFinish.lean) · [LaunchMake](../Liouville/LaunchMake.lean) · [LaunchRare](../Liouville/LaunchRare.lean) · [LaunchEdges](../Liouville/LaunchEdges.lean) · [LaunchAssemble](../Liouville/LaunchAssemble.lean) |
| 7 | Refining the lattice while keeping the error | [TowerCRT](../Liouville/TowerCRT.lean) · [TowerSimultaneous](../Liouville/TowerSimultaneous.lean) · [TowerEdge](../Liouville/TowerEdge.lean) · [TowerPotential](../Liouville/TowerPotential.lean) · [LocalTower](../Liouville/LocalTower.lean) |
| 8 | Removing the rational coefficients | [CoeffWalk](../Liouville/CoeffWalk.lean) · [CoeffRootsAll](../Liouville/CoeffRootsAll.lean) · [CoeffRatio](../Liouville/CoeffRatio.lean) · [CoeffTransport](../Liouville/CoeffTransport.lean) · [CoeffNormalize](../Liouville/CoeffNormalize.lean) |
| 9 | Why many paths share a velocity | [TileLog](../Liouville/TileLog.lean) · [TileAdjoint](../Liouville/TileAdjoint.lean) · [SpectrumMix](../Liouville/SpectrumMix.lean) · [ColorMass](../Liouville/ColorMass.lean) · [CollisionMesh](../Liouville/CollisionMesh.lean) |
| 10 | The obstruction in the central coordinate | [CollisionInterpolation](../Liouville/CollisionInterpolation.lean) · [CentralForm](../Liouville/CentralForm.lean) · [DriftLabels](../Liouville/DriftLabels.lean) · [TileOriginal](../Liouville/TileOriginal.lean) · [TileRealize](../Liouville/TileRealize.lean) |
| 11 | Cancellation for a shared twist | [PrefixBridge](../Liouville/PrefixBridge.lean) · [MellinBridge](../Liouville/MellinBridge.lean) · [RelativeEnergy](../Liouville/RelativeEnergy.lean) · [DyadicMean](../Liouville/DyadicMean.lean) · [TwistMean](../Liouville/TwistMean.lean) |
| 12 | External inputs and the formal statement | [Literature](../Liouville/Literature.lean) · [GeometryLiterature](../Liouville/GeometryLiterature.lean) · [TowerLiterature](../Liouville/TowerLiterature.lean) · [AuditLiterature](../AuditLiterature.lean) |

The [final theorem](../Liouville/TowerLiterature.lean) is `Liouville.Literature.disjunctive`. The [audit log](../literature-audit.txt) records the exact dependencies. The longer technical guides cover [the initial graph](../INITIAL-GRAPH.md), [lattice refinement](../LOCAL-TOWER.md), [coefficient removal](../COEFFICIENTS.md) and [the logarithmic change of variable](../LOG-MESH.md).

## Build the paper

Use a current TeX Live installation with pdfLaTeX, the recommended fonts, Latin Modern, microtype, titlesec and hyperref. The vector figures are included.

~~~sh
cd paper
pdflatex -halt-on-error liouville.tex
pdflatex -halt-on-error liouville.tex
~~~

To regenerate the figures, run `python3 illustrations.py` from the paper directory before building. This optional step requires ReportLab. The script computes the digits and checks the three highlighted positions.

## Verify the deduction

From the repository root with Elan installed, run

~~~sh
bash scripts/cache.sh
bash verify.sh
~~~

The project pins Lean and Mathlib v4.24.0. The [recorded verification](../verification.txt) includes the build and both axiom audits. Build caches are omitted from this repository.
