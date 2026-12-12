import Liouville.ModeInduction
import Liouville.DyadicMean
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval
noncomputable section

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

def ChartCover (level : ℕ → Set Fit.Row → Prop) (O : OrbitClass) :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∃ (A : Fin L → OrbitCharts) (K : Fin L → ℝ),
    (∀ j, 0 ≤ K j) ∧ (∀ j, ∀ f : (A j).Y → ℝ, Observable (K j) f →
      ∃ d, level d (fixedRows (A j) f)) ∧
    ∀ f ∈ O.family, ∃ j, ∃ g ∈ (A j).family (K j), ∀ i, |f i-g i| ≤ ε

theorem ChartCover.short {level : ℕ → Set Fit.Row → Prop} {O : OrbitClass}
    (h : ChartCover level O) (ht : TwistMean) (hi : Sliding.Tower level) : ShortIntervals O := by
  apply Few.short
  apply Few.cover
  intro ε he
  obtain ⟨L,hL,A,K,hK,hf,hg⟩ := h ε he
  refine ⟨L,hL,fun j => (A j).family (K j),fun j => ?_,hg⟩
  apply few_observables _ (hK j)
  intro f ho
  obtain ⟨d,hd⟩ := hf j f ho
  exact hi.few ht d _ hd

def ModeCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, Sliding.Tower level ∧ ChartCover level (D.O c)

theorem ModeCatalogs.catalogs {admit : OrbitClass → Prop} (h : ModeCatalogs admit)
    (ht : TwistMean) : CatalogTheorems admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨_,hi,ha⟩ := hs c
  exact ha.short ht hi

theorem disjunctive_of_mode_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ ModeCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_catalog_theorems odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.catalogs ht.twist⟩

end
end Liouville
