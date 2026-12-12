import Liouville.SpectrumSeeds
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

namespace Spectrum
open Sieve Topology

def Construction (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C : ℕ) (K η δ κ : ℝ) (ε : ℕ → ℝ), 0 < D ∧ 0 < K ∧ 0 < η ∧ 0 < δ ∧
    0 < κ ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ ε i ∧
      Graph.Fine (M i) B ∧ Graph.Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ LocalOutput G η δ κ ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ PrimeBound G (B+1) K (ε i)

theorem Construction.sieve {M : ℕ → Mesh} (h : Construction M) : Sieve.Construction M := by
  obtain ⟨hy,hm,B,b,D,C,K,η,δ,κ,ε,hd,hk,he,hδ,hc,hl,hu⟩ := h
  refine ⟨hy,hm,B,b,D,C,K^2/4,η,δ,κ,(fun i => 2*(ε i)^2),hd,by positivity,he,hδ,hc,?_,?_⟩
  · simpa using (hl.pow 2).const_mul (2:ℝ)
  filter_upwards [hu] with i hi
  obtain ⟨_,hf,ha,hw,G,hg,hs,ho,hb⟩ := hi
  exact ⟨by positivity,hf,ha,hw,G,hg,hs,ho,hb.mix⟩

end Spectrum

def SpectrumStep (F : Set Fit.Row) :=
  (∀ f ∈ F, ∀ i, |f i| ≤ 1) ∧
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      Sieve.WholeSeeded F A φ S η →
      ∃ G : ℕ → Mesh, Spectrum.Construction G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          Abelian.Realization D A φ)

theorem SpectrumStep.graphStep {F : Set Fit.Row} (h : SpectrumStep F) (hmert : MertensInput) : GraphStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h.2 A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs (Sieve.make_whole_seeds hmert h.1 he hd ht hm)
  exact ⟨G,hl.sieve.supplied,hc⟩

def SpectrumInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → SpectrumStep F

theorem SpectrumInduction.graphInduction {level : ℕ → Set Fit.Row → Prop} (h : SpectrumInduction level)
    (hm : MertensInput) : GraphInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).graphStep hm⟩

def SpectrumCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, SpectrumInduction level ∧ ChartCover level (D.O c)

theorem SpectrumCatalogs.graph {admit : OrbitClass → Prop} (h : SpectrumCatalogs admit)
    (hm : MertensInput) : GraphCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.graphInduction hm,ha⟩

theorem disjunctive_of_spectrum_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ SpectrumCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_graph_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.graph hm⟩

end
end Liouville
