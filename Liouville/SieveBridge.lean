import Liouville.SieveSeeds
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

def SieveStep (F : Set Fit.Row) :=
  (∀ f ∈ F, ∀ i, |f i| ≤ 1) ∧
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      Sieve.Seeded F A φ S η →
      ∃ G : ℕ → Mesh, Sieve.Construction G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          Abelian.Realization D A φ)

theorem SieveStep.graphStep {F : Set Fit.Row} (h : SieveStep F) (hmert : MertensInput) : GraphStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h.2 A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs (Sieve.make_seeds hmert h.1 he hd ht hm)
  exact ⟨G,hl.supplied,hc⟩

def SieveInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → SieveStep F

theorem SieveInduction.graphInduction {level : ℕ → Set Fit.Row → Prop} (h : SieveInduction level)
    (hm : MertensInput) : GraphInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).graphStep hm⟩

def SieveCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, SieveInduction level ∧ ChartCover level (D.O c)

theorem SieveCatalogs.graph {admit : OrbitClass → Prop} (h : SieveCatalogs admit)
    (hm : MertensInput) : GraphCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.graphInduction hm,ha⟩

theorem disjunctive_of_sieve_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ SieveCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_graph_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.graph hm⟩

end
end Liouville
