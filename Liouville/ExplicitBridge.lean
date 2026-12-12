import Liouville.TwistSaving
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_explicit_catalogs (odd : OddInput) (hψ : Explicit.PsiEstimate)
    (ht : DyadicMean)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_pnt_catalogs odd hψ.formula.pnt hψ.formula.twists ht inputs

end Liouville
