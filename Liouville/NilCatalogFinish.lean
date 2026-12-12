import Liouville.NilCatalogMaximum
import Liouville.NilCatalogTransfer
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Fit Sliding Collision
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

theorem Transfer.masked (h : Transfer) (hp : Spectrum.PrimeTwists) : MaskedGraph := by
  intro B m K hk f hf hm q hq ih
  apply h.graph_step hp B m K hk f hf hm q hq
  intro T A
  have hs := few_masked_lower ih T.A T.m T.lower T.K T.pos T.q T.period
  apply hs.maximal _ (fun _ hg => maskedFamily_translate hg) A T.small
  rintro g ⟨F,hF,hg⟩
  exact masked_bound hF hg

theorem disjunctive_of_transfer (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (hc : LiteratureInput) (hl : LeibmanInput) (geometry : Transfer) :
    Disjunctive number :=
  disjunctive_of_masked_graph odd h dense inverse hc hl
    (geometry.masked h.trivial.formula.twists)
end
end Liouville.NilCatalog
