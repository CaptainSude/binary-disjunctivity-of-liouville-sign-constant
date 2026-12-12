import Liouville.PieceBridge
import Liouville.ReturnComparison
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval
noncomputable section

def CatalogTheorems (admit : OrbitClass → Prop) : Prop :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ShortIntervals (D.O c)

theorem CatalogTheorems.pieces {admit : OrbitClass → Prop} (h : CatalogTheorems admit) :
    PieceInput admit := by
  intro O ho j b hb
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  obtain ⟨a,ha,hu,hab,hr⟩ := reindex_choice d hb
  exact ⟨⟨D,d,a,ha,hu,hab,hc,hr,hg⟩,hs,hg.pieces hc.positive ha hr hc.products h0⟩

theorem disjunctive_of_catalog_theorems (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ CatalogTheorems (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_pieces odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.pieces⟩

end
end Liouville
