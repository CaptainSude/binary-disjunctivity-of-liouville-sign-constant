import Liouville.StrongClosurePack
import Liouville.TowerParametersBase
namespace Liouville.Tower.Closure
open Finset Replicate ClusterPack
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {p L ρ K β τ : ℝ} {J Y k l H N w d u n a B : ℕ}
  {coord : G → Fin w → ℝ}

def widthAt (p : ℝ) (i : ℕ) := 6^i*(p/10)
def cutoff (J : ℕ) := 8*J+5
def indexAt (J j : ℕ) := min (4*j+1) (cutoff J)

theorem widthAt_pos (hp : 0 < p) (i : ℕ) : 0 < widthAt p i := by
  unfold widthAt
  positivity

theorem widthAt_mono (hp : 0 < p) : Monotone (widthAt p) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 6 by norm_num) hij) (by positivity)

theorem widthAt_succ (p : ℝ) (i : ℕ) : widthAt p (i+1) = 6*widthAt p i := by
  unfold widthAt
  rw [pow_succ]
  ring

theorem index_le (J j : ℕ) : indexAt J j ≤ cutoff J := min_le_right _ _

theorem index_eq {j : ℕ} (hj : j ≤ 2*J+1) : indexAt J j = 4*j+1 := by
  unfold indexAt cutoff
  omega

/-- Only finitely many enlargements are needed. The displacement
is multiplied by six at each enlargement. The coordinate bound can
grow independently of the displacement. -/
structure Bounds (X : State D P Γ) (Pr : Finset ℕ) (coord : G → Fin w → ℝ)
    (N Y J l H : ℕ) (ρ p L : ℝ) where
  b : ℕ → ℝ
  mono : Monotone b
  geo : Window X.A.verts Pr p Y
  space : 48*widthAt p (cutoff J) ≤ H*p
  narrow : Narrow X (p/10)
  order : Ordered X.A
  distinct : Priming.InjectiveEdges D
  mem : ∀ i ∈ X.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr
  net : ∀ i ∈ (both X.A).links, OnWindows coord N (b 0) p L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i)
  unit : box coord (b 0) 1
  ready : ∀ i < cutoff J+3, Ready X Pr coord N ρ (b (i+1)) p L l
  chain : ∀ i < cutoff J+3, ViaBounds X Pr coord N (b i) (b (i+1)) p L
    (8*widthAt p (cutoff J))
  around : ∀ i < cutoff J, AroundBounds X Pr coord N (b i) (b (i+1)) p L
    (8*widthAt p (cutoff J))
end
end Liouville.Tower.Closure
