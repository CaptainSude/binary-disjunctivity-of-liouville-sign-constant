import Liouville.NilCatalogMasked
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY


def MaskedGraph :=
  ∀ (A : OrbitCharts) (m : MalcevModel A) (K : ℝ), 0 ≤ K →
    ∀ f : A.Y → ℝ, Observable K f → 0 < m.dim → ∀ q : ℕ, 0 < q →
    (∀ (B : OrbitCharts) (n : MalcevModel B), n.dim < m.dim →
      ∀ C : ℝ, 0 ≤ C → ∀ g : B.Y → ℝ, Observable C g →
        ∀ r : ℕ, 0 < r → Few (masked B g r)) →
    GraphStep (masked A f q)

theorem restrict_graph {F G : Set Row} (h : GraphStep G) (hs : F ⊆ G) :
    GraphStep F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hb
  apply hg φ S ht _ hb
  intro n
  obtain ⟨hp,hc,hh⟩ := hm n
  refine ⟨hp,hc,?_⟩
  intro x hx
  obtain ⟨f,hf,hu⟩ := hh x hx
  exact ⟨f,hs hf,hu⟩

theorem MaskedGraph.induction (h : MaskedGraph) : GraphInduction maskedLevel := by
  refine ⟨fun _ hf => masked_base hf,?_⟩
  rintro d ih _ ⟨A,m,K,f,q,hd,hk,hf,hq,hs⟩
  apply restrict_graph _ hs
  apply h A m K hk f hf (by omega) q hq
  intro B n hn C hc g hg r hr
  exact ih n.dim (by omega) _ ⟨B,n,C,g,r,rfl,hc,hg,hr,Set.Subset.rfl⟩

theorem graph_catalogs (h : ComplexityInput) (hl : LeibmanInput) (hs : MaskedGraph) :
    GraphCatalogs (ChartClass Malcev) := by
  intro O ho n
  obtain ⟨A,ha,K,hk,rfl⟩ := ho
  obtain ⟨D,k,c,hu,hf,h₁,h₂,h₃,h₄⟩ := h A ha K hk
  exact ⟨D.catalog,k,D.compatible (by omega) hf h₁ h₂ h₃ h₄ n,
    D.ambient hl k,D.ambient hl 0,fun d =>
      ⟨maskedLevel,hs.induction,masked_cover (D.M d) (D.pos d)⟩⟩

theorem dyadic_of_formula (h : Prefix.FormulaInput) : DyadicMean :=
  (Mellin.reduction (h.all.primes h.trivial)
    h.cancellation.long).spectral.energy.relative.bands.characters.units.dyadic

theorem disjunctive_of_masked_graph (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (hc : LiteratureInput) (hl : LeibmanInput) (hg : MaskedGraph) :
    Disjunctive number :=
  disjunctive_of_graph_catalogs odd h.trivial.formula.pnt.inputs Mertens.mertens
    (dyadic_of_formula h) fun k hk =>
      ⟨dense k hk,Malcev,(inverse k hk).charts,graph_catalogs hc.complexity hl hg⟩
end
end Liouville.NilCatalog
