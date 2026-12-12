import Liouville.NilCatalogTowers
import Liouville.CoeffPaint
import Liouville.CoeffNormalize
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Fit Sliding Collision
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY


/-- The mesh is taken on a subsequence, after both rational corrections.
Its graph must represent every surviving edge. -/
def AfterReduction (U : Scales) (φ : ℕ → ℕ) :=
  ∃ (G I : Type) (_ : Group G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G)
    (M : Tower.Model P Γ) (A : M.Sequence I) (C : Coeff.Chart M),
    ∀ Z : Coeff.Normalized A C,
      ∃ (ψ : ℕ → ℕ) (W : ℕ → Mesh), Tendsto ψ atTop atTop ∧ Coeff.Paint A Z.U ψ W ∧
        (Nonabelian W ∨ ∃ (b n : ℕ) (K : ℝ) (D : FlatFields W b n K),
          Abelian.Realization D U φ)

def ReducedGeometry :=
  ∀ (B : OrbitCharts) (m : MalcevModel B) (K : ℝ), 0 ≤ K →
    ∀ f : B.Y → ℝ, Observable K f → 0 < m.dim → ∀ q : ℕ, 0 < q → Lower m.dim →
    ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ T : ℕ → Test m.dim,
      ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
        (∀ n, Many A (masked B f q) η δ (φ n) (S n)) → Clean T A φ S →
        Spectrum.Ready (masked B f q) A φ S η → AfterReduction A φ

theorem ReducedGeometry.masked (h : ReducedGeometry) (pnt : PrimeAsymptotics)
    (hp : Coeff.LinearInput) (ht : Spectrum.PrimeTwists) : MaskedGraph := by
  intro B m K hk f hf hm q hq ih A η δ he hd
  have hl : Lower m.dim := by
    intro T A
    have hs := few_masked_lower ih T.A T.m T.lower T.K T.pos T.q T.period
    apply hs.maximal _ (fun _ hg => maskedFamily_translate hg) A T.small
    rintro g ⟨F,hF,hg⟩
    exact masked_bound hF hg
  obtain ⟨T,hT⟩ := h B m K hk f hf hm q hq hl A η δ he hd
  refine ⟨fun j => (T j).bad A,fun j => hl _ A,?_⟩
  intro φ S hv hs hc
  have clean : Clean T A φ S := by
    intro n x hx j hj g hg a b ha hb
    exact le_of_not_gt (fun hh => hc n x hx j hj ⟨g,hg,a,b,ha,hb,hh⟩)
  have hw := Sieve.make_whole_seeds Mertens.mertens
    (fun _ hg => masked_bound hf hg) he hd hv hs
  obtain ⟨G,I,g,P,Γ,M,U,C,hu⟩ := hT φ S hv hs clean (Spectrum.ready hv hw)
  obtain ⟨Z⟩ := Coeff.normalize pnt hp U C
  obtain ⟨ψ,W,hψ,hm,hz⟩ := hu Z
  exact ⟨W,(hm.massive Z.many hψ).supplied ht,hz⟩

theorem disjunctive_of_reduced_geometry (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (hc : LiteratureInput) (hl : LeibmanInput) (hp : Coeff.LinearInput)
    (geometry : ReducedGeometry) : Disjunctive number :=
  disjunctive_of_masked_graph odd h dense inverse hc hl
    (geometry.masked h.trivial.formula.pnt.inputs hp h.trivial.formula.twists)
end
end Liouville.NilCatalog
