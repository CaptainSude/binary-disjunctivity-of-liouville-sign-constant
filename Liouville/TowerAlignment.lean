import Liouville.TowerEventual
import Liouville.TowerSubsequence
namespace Liouville.Tower
open Closure
open Finset Replicate ClusterPack
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {p L ρ K β τ : ℝ} {J Y k l H N w d u n a B : ℕ}
  {coord : G → Fin w → ℝ}
variable {h z e b T c : ℕ} {ξ ε y : ℝ}
open Filter Topology Residues.Cyclic

namespace Model.Sequence
variable {M : Model P Γ} (A : M.Sequence I)

def Aligned (S : Series I P Γ) :=
  ∃ j : ℕ, ∀ i, ∃ bad : ℝ → Finset ℕ, S.D i = screen (A.D (i+j)) bad ∧
    (S.input i).Y = A.Y (i+j) ∧ (S.input i).Pr = A.Q (i+j) ∧ (S.input i).p = A.p (i+j)

theorem series (pnt : PrimeAsymptotics) (hp : ExpansionInput) :
    ∃ S : Series I P Γ, A.Aligned S := by
  obtain ⟨K,τ,hk,ht,h⟩ := A.scenarios pnt hp
  obtain ⟨j,hj⟩ := eventually_atTop.1 h
  have h' (i : ℕ) := hj (i+j) (Nat.le_add_left _ _)
  unfold Instance at h'
  choose bad B hB using h'
  have hy : (fun i => ((B i).Y:ℝ)) = fun i => (A.Y (i+j):ℝ) := by
    funext i; rw [(hB i).2.2.1]
  have hq : (fun i => (B i).Pr) = fun i => A.Q (i+j) := funext fun i => (hB i).1
  have hP : (fun i => (B i).p) = fun i => A.p (i+j) := funext fun i => (hB i).2.1
  have hg : Tendsto (fun i => i+j) atTop atTop := tendsto_add_atTop_nat _
  refine ⟨⟨fun i => screen (A.D (i+j)) (bad i),B,?_,?_,?_,?_,?_⟩,
    j,fun i => ⟨bad i,rfl,(hB i).2.2.1,(hB i).1,(hB i).2.1⟩⟩
  · intro i e he f hf
    exact (A.sites (i+j)).distinct e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  · refine ⟨τ^2/(2*K),by positivity,Eventually.of_forall fun i => ?_⟩
    rw [(hB i).2.2.2.2.2.1,(hB i).2.2.2.2.2.2]
  · rw [hy]
    exact A.grows.comp hg
  · rw [hy,hq,hP]
    exact ⟨A.bands.1.comp hg,fun d => hg.eventually (A.bands.2.1 d),hg.eventually A.bands.2.2⟩
  intro s
  filter_upwards [hg.eventually (height_power A.grows s)] with i hi
  rw [(hB i).2.2.1,(hB i).2.2.2.1,(hB i).2.2.2.2.1]
  exact hi
end Model.Sequence
end
end Liouville.Tower
