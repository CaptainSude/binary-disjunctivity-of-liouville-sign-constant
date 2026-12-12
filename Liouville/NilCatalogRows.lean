import Liouville.MalcevBridge
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

def level (d : ℕ) (F : Set Row) :=
  ∃ (A : OrbitCharts) (m : MalcevModel A) (K : ℝ) (f : A.Y → ℝ),
    m.dim = d ∧ 0 ≤ K ∧ Observable K f ∧ F = fixedRows A f

def PositiveStep :=
  ∀ (A : OrbitCharts) (m : MalcevModel A) (K : ℝ), 0 ≤ K →
    ∀ f : A.Y → ℝ, Observable K f → 0 < m.dim →
    (∀ (B : OrbitCharts) (n : MalcevModel B), n.dim < m.dim →
      ∀ C : ℝ, 0 ≤ C → ∀ g : B.Y → ℝ, Observable C g → Few (fixedRows B g)) →
    LatticeSieveStep (fixedRows A f)

theorem base {F : Set Row} (h : level 0 F) : PeriodicRows 1 F := by
  obtain ⟨A,m,K,f,hd,_,hf,rfl⟩ := h
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨fun i => hf.1 _,fun i j _ => ?_⟩
  obtain ⟨u,hu,_⟩ := m.paths p hp
  have he : u i = u j := by
    apply m.coord.injective
    funext k
    have := k.isLt
    omega
  simp only [hu,Function.comp_apply,he]

theorem PositiveStep.induction (h : PositiveStep) : LatticeSieveInduction level := by
  refine ⟨fun _ hf => ⟨1,one_pos,base hf⟩,?_⟩
  rintro d ih _ ⟨A,m,K,f,hd,hk,hf,rfl⟩
  apply h A m K hk f hf (by omega)
  intro B n hn C hc g hg
  exact ih n.dim (by omega) _ ⟨B,n,C,g,rfl,hc,hg,rfl⟩

theorem cover {A : OrbitCharts} (m : MalcevModel A) {K : ℝ} (hk : 0 ≤ K) :
    ChartCover level (A.sequences hk) := by
  intro ε he
  exact ⟨1,one_pos,fun _ => A,fun _ => K,fun _ => hk,
    fun _ f hf => ⟨m.dim,A,m,K,f,rfl,hk,hf,rfl⟩,fun f hf =>
      ⟨0,f,hf,fun i => by simpa using he.le⟩⟩
end
end Liouville.NilCatalog
