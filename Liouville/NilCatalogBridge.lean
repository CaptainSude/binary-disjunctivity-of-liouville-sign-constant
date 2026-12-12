import Liouville.NilCatalogCore
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

/-- The nilsequence complexity hierarchy. The filtered degree may increase
to accommodate the seed chart. At a given degree every integer complexity
gets its own compact model. -/
def ComplexityInput :=
  ∀ A : OrbitCharts, Malcev A → ∀ K : ℝ, 0 ≤ K →
    ∃ (D : Family) (k c : ℕ), 2 ≤ k ∧ A.family K ⊆ D.rows c ∧
      D.Clocks ∧ D.Shifts ∧ D.DirectInput k ∧ D.InverseInput k

theorem catalogs (h : ComplexityInput) (hl : LeibmanInput) (hs : PositiveStep) :
    LatticeSieveCatalogs (ChartClass Malcev) := by
  intro O ho n
  obtain ⟨A,ha,K,hk,rfl⟩ := ho
  obtain ⟨D,k,c,hu,hf,h₁,h₂,h₃,h₄⟩ := h A ha K hk
  exact ⟨D.catalog,k,D.compatible (by omega) hf h₁ h₂ h₃ h₄ n,
    D.ambient hl k,D.ambient hl 0,fun d => ⟨level,hs.induction,D.covers d⟩⟩
end
end Liouville.NilCatalog
