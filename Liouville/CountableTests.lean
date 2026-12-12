import Liouville.RationalLayers
namespace Liouville
open Filter Topology Windows Residues
open scoped RealInnerProductSpace
noncomputable section

theorem ScalarData.embed_iso {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V)
    (hm : MertensInput) (x : (D.slices hm).S.H) : ‖D.embed hm x‖ = ‖x‖ := by
  refine (D.slices hm).S.dense.induction_on x
    (isClosed_eq (D.embed hm).continuous.norm continuous_norm) ?_
  intro y
  rw [D.ordinary_inc,D.plain_iso]

namespace Generated.Basis
variable (P : Basis) (hm : MertensInput) (depth : ℕ → ℕ)

def projectTo (i : ℕ) : HilbertCut (P.data.slices hm).S.H P.data.W.space.H :=
  ⟨P.closedLayer hm (P.levels depth) i,Submodule.isClosed_topologicalClosure _,
    P.data.embed hm,P.data.embed_iso hm⟩

def part (i m : ℕ) {K : ℕ} (hk : 0 < K) (j : Fin K) :=
  P.data.groupRow hm hk (P.generator_mem depth i m) j

def target (i : ℕ) (u : P.data.W.rows) :=
  P.data.embed hm ((P.projectTo hm depth (i+1)).proj (P.data.W.space.inc u))

def CountableTests : Prop :=
  ∀ i m K : ℕ, ∀ hk : 0 < K, ∀ j l : Fin K, j ≠ l →
    let u := P.part hm depth i m hk j
    P.data.W.RowTest u (P.target hm depth i u) (P.part hm depth i m hk l)

theorem fixed (h : P.CountableTests hm depth) (i m : ℕ) :
    P.data.FixedTests hm (P.generator_mem depth i m) (P.closedLayer hm (P.levels depth) (i+1)) := by
  intro K hk j l hj y hy ho
  let u := P.part hm depth i m hk j
  have he : (P.projectTo hm depth (i+1)).proj (P.data.W.space.inc u) = y :=
    (P.projectTo hm depth (i+1)).unique hy ho
  have ht := h i m K hk j l hj
  change P.data.W.RowTest u (P.target hm depth i u) _ at ht
  unfold target at ht
  rw [he] at ht
  exact ht

def sampleTiles (h : P.CountableTests hm depth) : P.data.Tiles hm where
  space := P.closedLayer hm (P.levels depth)
  closed _ := Submodule.isClosed_topologicalClosure _
  base := P.zero_layer hm _
  source := P.samples hm depth
  bounded i := (P.samples_sub hm depth i).trans (P.source_bounded hm _ i)
  dense := P.sample_scaled hm depth
  groups := by
    rintro i _ ⟨m,rfl⟩
    exact P.data.fixed_projected hm _ (P.fixed hm depth h i m)

def SampleReturns (h : P.CountableTests hm depth) :=
  ∀ v ∈ P.data.K hm, (P.data.A hm).U v = v →
    (∀ i, v ∈ P.closedLayer hm (P.levels depth) i) →
    ∀ c : ℕ → (P.data.slices hm).S.H, (∀ a, c a ∈ P.samples hm depth (4*(a+1)+2)) →
    (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : ((P.data.extension hm (P.sampleTiles hm depth h)).generators hm
      (P.data.readings hm)).Comparisons v c, ReturnData R

def sampleReturnModel (h : P.CountableTests hm depth) (r : P.SampleReturns hm depth h) :
    P.data.ReturnModel hm :=
  ⟨P.sampleTiles hm depth h,P.samples hm depth,
    fun i => (P.samples_sub hm depth i).trans (P.source_bounded hm _ i),
    P.sample_dense hm depth,r⟩

end Generated.Basis
end
end Liouville
