import Liouville.TowerModel
import Liouville.StrongClosurePackThreshold
import Liouville.RigidCornerRadii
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
namespace Model
variable {M : Model P Γ} {T c : ℕ} {δ μ : ℝ}

theorem constants (M : Model P Γ) (he : 0 ≤ ε) (hk : 0 < K) (ht : 0 < τ) :
    Nonempty (M.Constants ε K τ) := by
  obtain ⟨J,d,hj,hd,hf,hs⟩ := choose_frontier hk ht
  obtain ⟨H,hH⟩ := exists_nat_gt ((48:ℝ)*6^(cutoff J))
  obtain ⟨F⟩ := M.growth.ladder M.N J H ε
  obtain ⟨l,_,ht'⟩ := M.step.supplies M.inj M.positive F.top
  obtain ⟨b,hb⟩ := M.growth.corner (enlarged F.top (2*(2+H)) M.N)
  exact ⟨J,H,l,l*(2*H+1)+1,b,d,F,he,hj,hd,by linarith [Nat.cast_nonneg (α:=ℝ) H],
    ht',Nat.lt_succ_self _,hb b le_rfl,hf,hs⟩

/-- Retain all vertices, deleting only the edges with excluded labels. -/
def screen (D : Network ℝ I G) (bad : ℝ → Finset ℕ) : Network ℝ I G :=
  {D with edges := (Priming.clean D bad).links,
          inside := (Priming.clean D bad).endpoints}

theorem Region.screened (A : M.Region D Y Pr p L ε) (bad : ℝ → Finset ℕ) :
    M.Region (screen D bad) Y Pr p L ε := by
  have h := (Priming.clean D bad).esub
  exact ⟨A.window,A.primes,fun i hi => A.labels i (h hi),
    fun i hi j hj => A.distinct i (h hi) j (h hj),fun i hi => A.ordered i (h hi),
    fun i hi => A.narrow i (h hi),A.paths,fun i hi => A.edges i (h hi),
    fun i hi => A.net i (h hi)⟩

omit [Group G] in
theorem subset_growth {W : ℝ} (g : Growth D Y W K τ ρ) (bad : ℝ → Finset ℕ) :
    Growth (screen D bad) Y W K τ ρ := by
  refine ⟨g.size,fun A => g.inner ⟨A.verts,A.links,A.vsub,
    A.esub.trans (Priming.clean D bad).esub,A.endpoints⟩,?_⟩
  intro B C hb hc
  apply le_trans _ (g.cross B C hb hc)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(Priming.clean D bad).esub h,h'⟩

namespace Constants
variable (C : M.Constants ε K τ)

def Regular (C : M.Constants ε K τ) (D : Network ℝ I G) (L : ℝ) :=
  ∀ v ∈ D.vertices, M.Z.Aperiodic (D.path v) M.N C.b v L

theorem screen_exists (A : M.Region D Y Pr p L ε)
    (h : C.Large p L) (hx : C.Regular D L) :
    ∃ bad : ℝ → Finset ℕ, (∀ v, (bad v).card ≤ C.exclusions) ∧
      D.edges.card ≤ (screen D bad).edges.card + 2*D.vertices.card*Pr.card*C.exclusions ∧
      Priming.Tests M.Z (fun x => L*x) L M.N C.b Pr D bad := by
  have hg (v : ℝ) (hv : v ∈ D.vertices) : M.Z.Horizontal M.N (D.path v) := by
    intro i
    obtain ⟨f,hf,he⟩ := M.poly _ (A.paths v hv) (M.project.hor i)
    exact ⟨f,hf,fun t => (M.project.horizontal _ _).trans (he t)⟩
  obtain ⟨bad,hb,hc,ht⟩ := Priming.band_screening A.window h.2.1 h.2.2 A.primes
    (fun i hi => (A.labels _ hi).1) (fun i hi => (A.labels _ hi).2) A.distinct A.narrow hg hx
  exact ⟨bad,fun v => (hb v).2,hc,ht⟩
end Constants
end Model
end
end Liouville.Tower
