import Liouville.SpectrumPackets
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

def RangeStep (F : Set Fit.Row) :=
  (∀ f ∈ F, ∀ i, |f i| ≤ 1) ∧
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      Sieve.WholeSeeded F A φ S η → Spectrum.Ready F A φ S η →
      ∃ G : ℕ → Mesh, Spectrum.Ranges G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          Abelian.Realization D A φ)

theorem RangeStep.graphStep {F : Set Fit.Row} (h : RangeStep F) (hp : Spectrum.PrimeTwists) (hmert : MertensInput) : GraphStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h.2 A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  have hseed := Sieve.make_whole_seeds hmert h.1 he hd ht hm
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs hseed (Spectrum.ready ht hseed)
  exact ⟨G,(hl.construction hp).sieve.supplied,hc⟩

def RangeInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → RangeStep F

theorem RangeInduction.graphInduction {level : ℕ → Set Fit.Row → Prop} (h : RangeInduction level)
    (hp : Spectrum.PrimeTwists) (hm : MertensInput) : GraphInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).graphStep hp hm⟩

def RangeCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, RangeInduction level ∧ ChartCover level (D.O c)

theorem RangeCatalogs.graph {admit : OrbitClass → Prop} (h : RangeCatalogs admit)
    (hp : Spectrum.PrimeTwists) (hm : MertensInput) : GraphCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.graphInduction hp hm,ha⟩

theorem disjunctive_of_range_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (hp : Spectrum.PrimeTwists) (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ RangeCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_graph_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.graph hp hm⟩

end
end Liouville
