import Liouville.NilCatalogSmooth
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

namespace Family
variable (D : Family)

theorem zero (d : ℕ) : 0 ∈ D.rows d := by
  obtain ⟨p,hp⟩ := D.live d
  refine ⟨p,hp,fun _ => 0,⟨by simp,?_⟩,rfl⟩
  intro x y
  rw [sub_self,abs_zero]
  exact mul_nonneg (D.pos d) dist_nonneg

theorem neg (d : ℕ) : ∀ f ∈ D.rows d, -f ∈ D.rows d := by
  rintro _ ⟨p,hp,f,hf,rfl⟩
  refine ⟨p,hp,-f,⟨fun x => by simpa using hf.1 x,?_⟩,rfl⟩
  intro x y
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact hf.2 x y

def catalog : Catalog where
  O := D.system
  zero := D.zero
  neg := D.neg
  combine := D.combine

def InverseInput (k : ℕ) :=
  ∀ R ζ : ℝ, 0 < R → 0 < ζ → ∃ c ρ, 0 < ρ ∧ ∀ᶠ L : ℕ in atTop,
    ∀ f : Fin L → ℝ, (∀ t, |f t| ≤ R) → ζ < gauge k f ^ (2^k) →
    ∃ g ∈ D.rows c, ρ ≤ |Interval.corr f g|

theorem compatible {O : OrbitClass} {k c : ℕ} (hk : 0 < k) (h : O.family ⊆ D.rows c)
    (h₁ : D.Clocks) (h₂ : D.Shifts) (h₃ : D.DirectInput k) (h₄ : D.InverseInput k) (n : ℕ) :
    Compatible D.catalog (O.tables n) k :=
  ⟨D.product,D.tables h n,hk,h₄,D.smooth h₁ h₂ h₃⟩

theorem covers (c : ℕ) : ChartCover level (D.catalog.O c) :=
  cover (D.M c) (D.pos c)
end Family

/-- One filtered polynomial path representation on a fixed compact target,
with rational layers and the equal-box quantitative Leibman theorem on
horizontal kernels in the cube product. -/
def LeibmanModel (A : OrbitCharts) (K : ℝ) (d : ℕ) :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : ContinuousMul G)
    (S : System (d+1) G) (P : Layers S), A.family K ⊆ P.rows ∧
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
      (logCoord : (Vertex d → G) → E),
      BaseLayers (P.power (Vertex d)) logCoord ∧ LocalLeibman (P.power (Vertex d)) logCoord

def LeibmanInput :=
  ∀ A, Malcev A → ∀ K : ℝ, 0 ≤ K → ∀ d : ℕ, LeibmanModel A K d

theorem Family.ambient (D : Family) (h : LeibmanInput) (d : ℕ) : AmbientLaw D.catalog d := by
  intro c e
  let u := max c e
  obtain ⟨G,I,J,R,S,P,ht,H⟩ := h (D.A u) ⟨D.M u⟩ _ (D.pos u) d
  exact ⟨G,I,J,R,S,P,(D.nested c u (le_max_left _ _)).trans ht,
    (D.nested e u (le_max_right _ _)).trans ht,H⟩
end
end Liouville.NilCatalog
