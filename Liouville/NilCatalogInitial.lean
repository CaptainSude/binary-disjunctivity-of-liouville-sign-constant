import Liouville.NilCatalogNormalized
import Liouville.TileRealize
import Liouville.TileNonabelian
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Fit Sliding Collision
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY


/-- A dense graph of the original polynomial paths in a class-two chart.
The last alternative records either a nonzero integral commutator and
horizontal exclusion, or the torus correlations on the original windows. -/
def Initial (U : Scales) (φ : ℕ → ℕ) :=
  ∃ (G I : Type) (_ : Group G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G)
    (M : Tower.Model P Γ) (A : M.Sequence I) (C : Coeff.Chart M),
    Tile.Aligned A ∧
    ((Tile.Excluded A ∧ ∃ (v : Fin M.z) (J : Fin M.h → Fin M.h → ℤ),
      Tile.Skew J ∧ (∃ i, J i ≠ 0) ∧ ∀ i j, C.J v i j = (J i j:ℝ)/2) ∨
      Tile.TorusData A U φ)

/-- The initial graph is sufficient. No mesh or post-lift data are inputs. -/
theorem Initial.realize {U : Scales} {φ : ℕ → ℕ} (h : Initial U φ)
    (ht : Tendsto φ atTop atTop) (pnt : PrimeAsymptotics) : AfterReduction U φ := by
  obtain ⟨G,I,g,P,Γ,M,A,C,ha,hs⟩ := h
  refine ⟨G,I,g,P,Γ,M,A,C,?_⟩
  intro D
  rcases hs with ⟨he,v,J,hJ,hn,hh⟩|hu
  · obtain ⟨F⟩ := (Tile.scene D v J hJ hh).construct ha pnt
    exact ⟨F.ψ,F.mesh,F.grows,F.paint,Or.inl (Tile.nonabelian D v J hn he F)⟩
  obtain ⟨F⟩ := (Tile.flat_scene D).construct ha pnt
  exact ⟨F.ψ,F.mesh,F.grows,F.paint,Or.inr ⟨_,_,_,F.angular,hu.realize ht D F⟩⟩

def InitialGeometry :=
  ∀ (B : OrbitCharts) (m : MalcevModel B) (K : ℝ), 0 ≤ K →
    ∀ f : B.Y → ℝ, Observable K f → 0 < m.dim → ∀ q : ℕ, 0 < q → Lower m.dim →
    ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ T : ℕ → Test m.dim,
      ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
        (∀ n, Many A (masked B f q) η δ (φ n) (S n)) → Clean T A φ S →
        Spectrum.Ready (masked B f q) A φ S η → Initial A φ

theorem InitialGeometry.reduce (h : InitialGeometry) (pnt : PrimeAsymptotics) :
    ReducedGeometry := by
  intro B m K hk f hf hm q hq hl A η δ he hd
  obtain ⟨T,hT⟩ := h B m K hk f hf hm q hq hl A η δ he hd
  exact ⟨T,fun φ S ht hs hc hr => (hT φ S ht hs hc hr).realize ht pnt⟩

theorem disjunctive_of_initial_geometry (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (hc : LiteratureInput) (hl : LeibmanInput) (hp : Coeff.LinearInput)
    (geometry : InitialGeometry) : Disjunctive number :=
  disjunctive_of_reduced_geometry odd h dense inverse hc hl hp
    (geometry.reduce h.trivial.formula.pnt.inputs)
end
end Liouville.NilCatalog
