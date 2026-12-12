import Liouville.TowerAlignment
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

/-- The conclusion of the local tower theorem on the original data. The
same sequence of lattice spacings works for all powers of Y. The left
errors are exactly the errors attached to the input edges. -/
def Lifted (M₀ : ℕ → ℕ) (η : ℕ → ℝ → ℝ → G) (E : ℕ → Finset I) :=
  (∀ s : ℕ, ∀ᶠ i in atTop, (A.Y i)^s ≤ M₀ i) ∧
  (∀ i x, η i x ∈ valid P Γ 1) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    E i ⊆ (A.D i).edges ∧ δ*A.Y i*((A.Q i).card:ℝ)^2 ≤ (E i).card ∧
    ∀ e ∈ E i, Edge P Γ (M₀ i) ((A.D i).p e) ((A.D i).q e) ((A.D i).left e)
      ((A.D i).path ((A.D i).src e)*η i ((A.D i).src e))
      ((A.D i).path ((A.D i).dst e)*η i ((A.D i).dst e))

theorem local_tower (pnt : PrimeAsymptotics) (hp : ExpansionInput) :
    ∃ M₀ η E, A.Lifted M₀ η E := by
  obtain ⟨S,j,hs⟩ := A.series pnt hp
  obtain ⟨Z⟩ := S.lift
  obtain ⟨δ,hδ,hd⟩ := S.density
  have ht : Tendsto (fun i => i-j) atTop atTop := tendsto_sub_atTop_nat j
  refine ⟨fun i => (Z (i-j)).M,fun i => (Z (i-j)).η,fun i => (Z (i-j)).retained,
    ?_,fun i => (Z (i-j)).integral,δ,hδ,?_⟩
  · intro s
    filter_upwards [ht.eventually (S.fine Z s),eventually_ge_atTop j] with i hi hj
    obtain ⟨_,_,hy,_⟩ := hs (i-j)
    rw [Nat.sub_add_cancel hj] at hy
    rw [← hy]
    exact hi
  filter_upwards [ht.eventually hd,eventually_ge_atTop j] with i hi hj
  obtain ⟨bad,he,hy,hq,_⟩ := hs (i-j)
  rw [Nat.sub_add_cancel hj] at he hy hq
  have hv := (Z (i-j)).original
  have hm := (Z (i-j)).count
  have hE := (Z (i-j)).edges
  rw [congrArg Network.edges he] at hv
  rw [congrArg Network.p he,congrArg Network.q he,congrArg Network.left he,
    congrArg Network.src he,congrArg Network.dst he,congrArg Network.path he] at hE
  refine ⟨hv.trans (Priming.clean (A.D i) bad).esub,?_,hE⟩
  rw [← hy,← hq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _))
    (sq_nonneg _)).trans hm
end Model.Sequence
end
end Liouville.Tower
