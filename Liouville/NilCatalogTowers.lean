import Liouville.LocalTower
import Liouville.NilCatalogFinish
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Fit Sliding Collision
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

/-- A family of original paths and a geometric conversion after lifting.
The conversion may use a subsequence of the lifted family. -/
def Configurations (U : Scales) (φ : ℕ → ℕ) :=
  ∃ (G I : Type) (_ : Group G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G)
    (M : Tower.Model P Γ) (A : M.Sequence I),
    ∀ S : Tower.Series I P Γ, A.Aligned S →
      ∀ Z : S.Result, S.Fine Z → S.Realized Z U φ

def Geometry :=
  ∀ (B : OrbitCharts) (m : MalcevModel B) (K : ℝ), 0 ≤ K →
    ∀ f : B.Y → ℝ, Observable K f → 0 < m.dim → ∀ q : ℕ, 0 < q → Lower m.dim →
    ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ T : ℕ → Test m.dim,
      ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
        (∀ n, Many A (masked B f q) η δ (φ n) (S n)) → Clean T A φ S →
        Spectrum.Ready (masked B f q) A φ S η → Configurations A φ

theorem Geometry.transfer (h : Geometry) (pnt : PrimeAsymptotics)
    (expansion : Tower.ExpansionInput) : Transfer := by
  intro B m K hk f hf hd q hq hl A η δ he hδ
  obtain ⟨T,ht⟩ := h B m K hk f hf hd q hq hl A η δ he hδ
  refine ⟨T,?_⟩
  intro φ S hp hs hc hr
  obtain ⟨G,I,g,P,Γ,M,U,hu⟩ := ht φ S hp hs hc hr
  obtain ⟨D,hD⟩ := U.series pnt expansion
  exact ⟨G,I,g,P,Γ,D,hu D hD⟩

theorem disjunctive_of_configurations (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (hc : LiteratureInput) (hl : LeibmanInput)
    (expansion : Tower.ExpansionInput) (geometry : Geometry) :
    Disjunctive number :=
  disjunctive_of_transfer odd h dense inverse hc hl
    (geometry.transfer h.trivial.formula.pnt.inputs expansion)
end
end Liouville.NilCatalog
