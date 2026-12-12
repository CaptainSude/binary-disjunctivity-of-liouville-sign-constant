import Liouville.MertensPNT
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_pnt_catalogs (odd : OddInput) (pnt : Mertens.PNT)
    (hp : Spectrum.PrimeTwists) (ht : DyadicMean)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_lattice_catalogs odd pnt.inputs Mertens.mertens hp ht inputs

end Liouville
