import Liouville.TowerScreen
import Liouville.StrongClosurePackBounds
import Liouville.RigidCornerGrowth
import Liouville.TowerChoices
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

/-- Fixed path group, lattice and coordinates for the local theorem. -/
structure Model (P : Subgroup (ℝ → G)) (Γ : Subgroup G) where
  w : ℕ
  N : ℕ
  h : ℕ
  z : ℕ
  ρ : ℝ
  coord : G → Fin w → ℝ
  sys : System P Γ
  poly : ∀ E ∈ P, Poly coord N E
  inj : Function.Injective coord
  positive : 0 < ρ
  step : TwoStep Γ coord ρ
  growth : Priming.Growth coord
  Z : Priming.Layer Γ h z
  project : Priming.Projection Z coord

namespace Model
variable (M : Model P Γ)

structure Region (M : Model P Γ) (D : Network ℝ I G)
    (Y : ℕ) (Pr : Finset ℕ) (p L ε : ℝ) : Prop where
  window : Window D.vertices Pr p Y
  primes : ∀ r ∈ Pr, Nat.Prime r
  labels : ∀ i ∈ D.edges, D.p i ∈ Pr ∧ D.q i ∈ Pr
  distinct : Priming.InjectiveEdges D
  ordered : ∀ i ∈ D.edges, D.p i < D.q i
  narrow : ∀ i ∈ D.edges, |D.p i*D.src i-D.q i*D.dst i| ≤ p/10
  paths : ∀ x ∈ D.vertices, D.path x ∈ P
  edges : ∀ i ∈ D.edges, Edge P Γ 1 (D.p i) (D.q i) (D.left i)
    (D.path (D.src i)) (D.path (D.dst i))
  net : ∀ i ∈ D.edges, ∀ t : ℝ, |D.q i*t/L - D.src i| ≤ 1 →
    box M.coord ε (D.left i t)

structure Constants (M : Model P Γ) (ε K τ : ℝ) where
  J : ℕ
  H : ℕ
  l : ℕ
  k : ℕ
  b : ℕ
  d : ℕ
  lad : Ladder M.coord M.N J H ε
  ep : 0 ≤ ε
  jp : 0 < J
  dp : 0 < d
  big : (48:ℝ)*6^(cutoff J) ≤ H*10
  thresh : Threshold M.w lad.top M.ρ l
  size : l*(2*H+1) < k
  chart : Priming.CornerChart M.coord (enlarged lad.top (2*(2+H)) M.N) b
  frontier : 16*K ≤ J*τ
  seed : 2*K ≤ d*τ^2

namespace Constants
variable {M} (C : M.Constants ε K τ)
def exclusions := (2*C.b+1)^M.h*M.z
def Large (p L : ℝ) :=
  limit M.N C.lad.top M.ρ ≤ p ∧ p^10 ≤ L ∧ 16*(Priming.span M.N (2*C.b):ℝ) ≤ p^6

def bounds (A : M.Region D Y Pr p L ε) (h : C.Large p L) (X : State D P Γ) :
    Closure.Bounds X Pr M.coord M.N Y C.J C.l C.H M.ρ p L := by
  have geo : Window X.A.verts Pr p Y :=
    ⟨A.window.positive,A.window.band,fun _ hx => A.window.range _ (X.A.vsub hx),
      fun _ hx _ hy => A.window.separated _ (X.A.vsub hx) _ (X.A.vsub hy)⟩
  exact C.lad.bounds geo (Atlas.of_network M.sys A.paths M.poly) M.inj
    (M.step.discrete M.inj _) M.positive C.ep h.1 h.2.1 C.thresh A.primes
    (by unfold widthAt; linarith only [mul_le_mul_of_nonneg_right C.big geo.positive.le])
    (fun _ hi => A.narrow _ (X.A.esub hi)) (fun _ hi => A.ordered _ (X.A.esub hi))
    A.distinct (fun _ hi => A.labels _ (X.A.esub hi)) A.net
end Constants
end Model
end
end Liouville.Tower
