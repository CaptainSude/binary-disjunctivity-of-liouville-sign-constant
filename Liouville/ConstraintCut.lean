import Liouville.Fixed
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace Liouville
open Metric
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure ConstraintCut (D : Set H) (J R : ℕ → H →L[ℝ] E) where
  clip : H → H
  cut : ℕ → E → E
  inside : ∀ y, clip y ∈ D
  comm : ∀ j y, J j (clip y) = cut j (J j y)
  nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖R j x - z‖

def constraintCut {D : Set H} (hne : D.Nonempty) (hc : IsClosed D) (hv : Convex ℝ D)
    (J R : ℕ → H →L[ℝ] E) (hi : ∀ j x, ‖J j x‖ = ‖x‖)
    (hb : ∀ j x, x ∈ D → ∀ y, infDist y D ≤ ‖R j x - J j y‖) :
    ConstraintCut D J R := by
  classical
  have hp (y : H) : ∃ w ∈ D, ‖y-w‖ = infDist y D := by
    rw [infDist_eq_iInf]
    simp only [dist_eq_norm]
    exact exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv y
  choose clip hin hd using hp
  have hinj (j : ℕ) : Function.Injective (J j) := by
    intro x y he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hi j,map_sub,he,sub_self,norm_zero]
  let cut (j : ℕ) (z : E) :=
    if z ∈ Set.range (J j) then J j (clip (Function.invFun (J j) z)) else z
  have he (j : ℕ) (y : H) : J j (clip y) = cut j (J j y) := by
    unfold cut
    rw [if_pos (Set.mem_range_self y),Function.leftInverse_invFun (hinj j) y]
  refine ⟨clip,cut,hin,he,?_⟩
  intro j x hx z
  by_cases hz : z ∈ Set.range (J j)
  · obtain ⟨y,rfl⟩ := hz
    rw [← he,← map_sub,hi,hd]
    exact hb j x hx y
  unfold cut
  rw [if_neg hz,sub_self,norm_zero]
  exact norm_nonneg _

end
end Liouville
