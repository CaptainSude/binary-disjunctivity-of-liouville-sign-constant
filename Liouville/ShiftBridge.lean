import Liouville.ShiftSupply
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

def GraphStep (F : Set Fit.Row) :=
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      ∃ G : ℕ → Mesh, Collision.Graph.Supplied G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          Abelian.Realization D A φ)

theorem GraphStep.coordinateStep {F : Set Fit.Row} (h : GraphStep F) : CoordinateStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs
  exact ⟨G,hl.system.sequence,hc⟩

def GraphInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → GraphStep F

theorem GraphInduction.coordinateInduction {level : ℕ → Set Fit.Row → Prop} (h : GraphInduction level) :
    CoordinateInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).coordinateStep⟩

def GraphCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, GraphInduction level ∧ ChartCover level (D.O c)

theorem GraphCatalogs.coordinate {admit : OrbitClass → Prop} (h : GraphCatalogs admit) :
    CoordinateCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.coordinateInduction,ha⟩

theorem disjunctive_of_graph_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ GraphCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_coordinate_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.coordinate⟩

end
end Liouville
