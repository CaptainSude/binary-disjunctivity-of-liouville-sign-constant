import Liouville.CharacterBands
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_character_catalogs (odd : OddInput) (hψ : Explicit.PsiEstimate)
    (ht : Characters.CharacterMean)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_explicit_catalogs odd hψ ht.units.dyadic inputs

theorem disjunctive_of_bilinear_catalogs (odd : OddInput) (hψ : Explicit.PsiEstimate)
    (ht : Characters.BandMean)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_character_catalogs odd hψ ht.characters inputs

end Liouville
