import Liouville.LatticeCharts
namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

namespace LocalSieve
open Sieve Spectrum Topology

open Finset
variable {A : Mesh} {G : Graph A} {η δ : ℝ} {k m : ℕ}

def GridCells (G : Graph A) (η δ : ℝ) (k m : ℕ) :=
  ∃ D : Packet A.S η, G.band = D.chosen ∧ δ*A.Y ≤ A.S.card ∧
    (k:ℝ) < (η/16*δ)/804*G.band.card ∧
    ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ (η/16*δ)*A.Y/4 ∧
      ∀ j ∈ Graph.bins A, j ∉ bad → (η/16*δ)/804*G.band.card ≤ G.hits (retained G D) j →
        ∃ (H : Type) (_ : Group H), Grid.Inputs G D k m j H

theorem GridCells.geo (h : GridCells G η δ k m) : GeoCells G η δ k m := by
  obtain ⟨D,hg,hs,hl,bad,hb,ht⟩ := h
  refine ⟨D,hg,hs,hl,bad,hb,?_⟩
  intro j hj hn hu
  obtain ⟨H,I,hc⟩ := ht j hj hn hu
  exact ⟨H,I,hc.geometry⟩

def LatticeSieve (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C k m : ℕ) (η δ : ℝ) (P : ℕ → ℝ) (Q : ℕ → Finset ℕ), 0 < D ∧
    0 < η ∧ 0 < δ ∧ 0 < k ∧ 0 < m ∧ Spectrum.Bands (fun i => (M i).Y) P Q ∧ ∀ᶠ i in atTop,
      Graph.Fine (M i) B ∧ Graph.Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ GridCells G η δ k m ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ G.band = Q i ∧ G.P = P i

theorem LatticeSieve.geometric {M : ℕ → Mesh} (h : LatticeSieve M) : Geometric M := by
  obtain ⟨hy,hm,B,b,D,C,k,m,η,δ,P,Q,hd,he,hδ,hk,hc,hl,hu⟩ := h
  refine ⟨hy,hm,B,b,D,C,k,m,η,δ,P,Q,hd,he,hδ,hk,hc,hl,?_⟩
  filter_upwards [hu] with i hi
  obtain ⟨ha,hd',hw,G,hg,hs,ho,hq,hp'⟩ := hi
  exact ⟨ha,hd',hw,G,hg,hs.geo,ho,hq,hp'⟩

end LocalSieve

def LatticeSieveStep (F : Set Fit.Row) :=
  (∀ f ∈ F, ∀ i, |f i| ≤ 1) ∧
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      Sieve.WholeSeeded F A φ S η → Spectrum.Ready F A φ S η →
      ∃ G : ℕ → Mesh, LocalSieve.LatticeSieve G ∧
        (Nonabelian G ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields G b n K),
          Abelian.Realization D A φ)

theorem LatticeSieveStep.graphStep {F : Set Fit.Row} (h : LatticeSieveStep F) (hp : Spectrum.PrimeTwists) (hmert : MertensInput) : GraphStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h.2 A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hs
  have hseed := Sieve.make_whole_seeds hmert h.1 he hd ht hm
  obtain ⟨G,hl,hc⟩ := hg φ S ht hm hs hseed (Spectrum.ready ht hseed)
  exact ⟨G,(hl.geometric.network.ranges.construction hp).sieve.supplied,hc⟩

def LatticeSieveInduction (level : ℕ → Set Fit.Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → LatticeSieveStep F

theorem LatticeSieveInduction.graphInduction {level : ℕ → Set Fit.Row → Prop} (h : LatticeSieveInduction level)
    (hp : Spectrum.PrimeTwists) (hm : MertensInput) : GraphInduction level :=
  ⟨h.1,fun d ih F hf => (h.2 d ih F hf).graphStep hp hm⟩

def LatticeSieveCatalogs (admit : OrbitClass → Prop) :=
  ∀ O, admit O → ∀ j : ℕ, ∃ (D : Catalog) (d : ℕ),
    Compatible D (O.tables j) d ∧ AmbientLaw D d ∧ AmbientLaw D 0 ∧
    ∀ c, ∃ level : ℕ → Set Fit.Row → Prop, LatticeSieveInduction level ∧ ChartCover level (D.O c)

theorem LatticeSieveCatalogs.graph {admit : OrbitClass → Prop} (h : LatticeSieveCatalogs admit)
    (hp : Spectrum.PrimeTwists) (hm : MertensInput) : GraphCatalogs admit := by
  intro O ho j
  obtain ⟨D,d,hc,hg,h0,hs⟩ := h O ho j
  refine ⟨D,d,hc,hg,h0,fun c => ?_⟩
  obtain ⟨level,hi,ha⟩ := hs c
  exact ⟨level,hi.graphInduction hp hm,ha⟩

theorem disjunctive_of_lattice_catalogs (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (hp : Spectrum.PrimeTwists) (ht : DyadicMean) (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_graph_catalogs odd pnt hm ht
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.graph hp hm⟩

end
end Liouville
