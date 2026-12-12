import Liouville.TowerSubsequence
import Liouville.NilCatalogGraph
import Liouville.NilCatalogTranslate
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Fit Sliding Collision
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

/-- A lower-dimensional test can use a periodic weight, a variable
observable, a polynomial path and a subinterval, separately on each window. -/
structure Test (d : ℕ) where
  A : OrbitCharts
  m : MalcevModel A
  lower : m.dim < d
  K : ℝ
  pos : 0 ≤ K
  q : ℕ
  period : 0 < q
  ε : ℝ
  small : 0 < ε

def Test.bad {d : ℕ} (T : Test d) (A : Scales) (n x : ℕ) :=
  ∃ f ∈ maskedFamily T.A T.K T.q, ∃ a b : ℕ, a ≤ b ∧ b ≤ A.H n ∧
    T.ε*A.H n < |∑ i ∈ Ico a b, sign (x+1+i)*f i|

def Lower (d : ℕ) :=
  ∀ T : Test d, ∀ A : Scales, Rare A (T.bad A)

def Clean {d : ℕ} (T : ℕ → Test d) (A : Scales) (φ : ℕ → ℕ) (S : ℕ → Finset ℕ) :=
  ∀ n, ∀ x ∈ S n, ∀ j ≤ n, ∀ f ∈ maskedFamily (T j).A (T j).K (T j).q,
    ∀ a b : ℕ, a ≤ b → b ≤ A.H (φ n) →
    |∑ i ∈ Ico a b, sign (x+1+i)*f i| ≤ (T j).ε*A.H (φ n)

def Passage (U : Scales) (φ : ℕ → ℕ) :=
  ∃ (G I : Type) (_ : Group G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G)
    (A : Tower.Series I P Γ),
    ∀ Z : A.Result, A.Fine Z → A.Realized Z U φ

/-- The outstanding geometric construction. Its two ends meet at a sequence
of finite input graphs. No tower outputs need to be supplied. -/
def Transfer :=
  ∀ (B : OrbitCharts) (m : MalcevModel B) (K : ℝ), 0 ≤ K →
    ∀ f : B.Y → ℝ, Observable K f → 0 < m.dim → ∀ q : ℕ, 0 < q → Lower m.dim →
    ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ T : ℕ → Test m.dim,
      ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
        (∀ n, Many A (masked B f q) η δ (φ n) (S n)) → Clean T A φ S →
        Spectrum.Ready (masked B f q) A φ S η → Passage A φ

theorem Transfer.graph_step (h : Transfer) (ht : Spectrum.PrimeTwists)
    (B : OrbitCharts) (m : MalcevModel B) (K : ℝ) (hk : 0 ≤ K)
    (f : B.Y → ℝ) (hf : Observable K f) (hm : 0 < m.dim) (q : ℕ)
    (hq : 0 < q) (hl : Lower m.dim) : GraphStep (masked B f q) := by
  intro A η δ he hd
  obtain ⟨T,hT⟩ := h B m K hk f hf hm q hq hl A η δ he hd
  refine ⟨fun j => (T j).bad A,fun j => hl _ A,?_⟩
  intro φ S hp hs hc
  have clean : Clean T A φ S := by
    intro n x hx j hj g hg a b ha hb
    exact le_of_not_gt (fun hh => hc n x hx j hj ⟨g,hg,a,b,ha,hb,hh⟩)
  have hw := Sieve.make_whole_seeds Mertens.mertens
    (fun _ hg => masked_bound hf hg) he hd hp hs
  obtain ⟨G,I,g,P,Γ,U,hu⟩ := hT φ S hp hs clean (Spectrum.ready hp hw)
  exact U.graph hu ht
end
end Liouville.NilCatalog
