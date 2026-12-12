import Liouville.LocalGeometry
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

namespace LocalSieve
open Sieve Spectrum Topology

def Geometric (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C k m : ℕ) (η δ : ℝ) (P : ℕ → ℝ) (Q : ℕ → Finset ℕ), 0 < D ∧
    0 < η ∧ 0 < δ ∧ 0 < k ∧ 0 < m ∧ Spectrum.Bands (fun i => (M i).Y) P Q ∧ ∀ᶠ i in atTop,
      Graph.Fine (M i) B ∧ Graph.Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ GeoCells G η δ k m ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ G.band = Q i ∧ G.P = P i

theorem Geometric.network {M : ℕ → Mesh} (h : Geometric M) : Network M := by
  obtain ⟨hy,hm,B,b,D,C,k,m,η,δ,P,Q,hd,he,hδ,hk,hc,hl,hu⟩ := h
  refine ⟨hy,hm,B,b,D,C,k,m,η,δ,P,Q,hd,he,hδ,hk,hc,hl,?_⟩
  filter_upwards [hu] with i hi
  obtain ⟨ha,hd',hw,G,hg,hs,ho,hq,hp'⟩ := hi
  exact ⟨ha,hd',hw,G,hg,hs.cells hc,ho,hq,hp'⟩

end LocalSieve

def GeometricStep (F : Set Fit.Row) :=
  (∀ f ∈ F, ∀ i, |f i| ≤ 1) ∧
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      Sieve.WholeSeeded F A φ S η → Spectrum.Ready F A φ S η →
      ∃ G : ℕ → Mesh, LocalSieve.Geometric G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          Abelian.Realization D A φ)

theorem GeometricStep.graphStep {F : Set Fit.Row} (h : GeometricStep F) (hp : Spectrum.PrimeTwists) (hmert : MertensInput) : GraphStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h.2 A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  have hseed := Sieve.make_whole_seeds hmert h.1 he hd ht hm
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs hseed (Spectrum.ready ht hseed)
  exact ⟨G,(hl.network.ranges.construction hp).sieve.supplied,hc⟩

def GeometricInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → GeometricStep F

theorem GeometricInduction.graphInduction {level : ℕ → Set Fit.Row → Prop} (h : GeometricInduction level)
    (hp : Spectrum.PrimeTwists) (hm : MertensInput) : GraphInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).graphStep hp hm⟩

def GeometricCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, GeometricInduction level ∧ ChartCover level (D.O c)

theorem GeometricCatalogs.graph {admit : OrbitClass → Prop} (h : GeometricCatalogs admit)
    (hp : Spectrum.PrimeTwists) (hm : MertensInput) : GraphCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.graphInduction hp hm,ha⟩

theorem disjunctive_of_geometric_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (hp : Spectrum.PrimeTwists) (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ GeometricCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_graph_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.graph hp hm⟩

end
end Liouville
