import Liouville.Fixed
import Mathlib.Analysis.InnerProductSpace.Continuous
namespace Liouville
open scoped RealInnerProductSpace
open Finset
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure HilbertCut (H E : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  space : Submodule ℝ H
  closed : IsClosed (space : Set H)
  embed : H →L[ℝ] E
  iso : ∀ x, ‖embed x‖ = ‖x‖

namespace HilbertCut
variable (P : HilbertCut H E) [CompleteSpace H]

theorem exists_projection (u : E) :
    ∃ y ∈ P.space, ∀ z ∈ P.space, ⟪u - P.embed y,P.embed z⟫ = 0 := by
  have hi : Isometry P.embed := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,P.iso]
  have hc := P.space.convex.linear_image P.embed.toLinearMap
  have hcl : IsComplete (P.embed '' (P.space : Set H)) :=
    (isComplete_image_iff hi.isUniformInducing).mpr P.closed.isComplete
  have hne : (P.embed '' (P.space : Set H)).Nonempty := ⟨_,0,P.space.zero_mem,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_norm_eq_iInf_of_complete_convex
    hne hcl hc u
  have hmin := (norm_eq_iInf_iff_real_inner_le_zero hc (show P.embed y ∈
    P.embed '' (P.space : Set H) from ⟨y,hy,rfl⟩)).mp h
  refine ⟨y,hy,fun z hz => ?_⟩
  have h₁ := hmin _ ⟨y+z,P.space.add_mem hy hz,rfl⟩
  have h₂ := hmin _ ⟨y-z,P.space.sub_mem hy hz,rfl⟩
  simp only [ContinuousLinearMap.coe_coe,map_add,map_sub,inner_sub_right,inner_add_right] at h₁ h₂
  linarith

def proj (u : E) : H := (P.exists_projection u).choose

theorem mem (u : E) : P.proj u ∈ P.space := (P.exists_projection u).choose_spec.1

theorem orth (u : E) {z : H} (hz : z ∈ P.space) :
    ⟪u - P.embed (P.proj u),P.embed z⟫ = 0 := (P.exists_projection u).choose_spec.2 z hz

theorem unique {u : E} {y : H} (hy : y ∈ P.space)
    (h : ∀ z ∈ P.space, ⟪u - P.embed y,P.embed z⟫ = 0) : P.proj u = y := by
  have hd := P.space.sub_mem (P.mem u) hy
  have he := P.orth u hd
  have ht := h _ hd
  have hs : ‖P.proj u-y‖^2 = 0 := by
    rw [← P.iso,← real_inner_self_eq_norm_sq,map_sub]
    rw [map_sub,inner_sub_left] at he ht
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem proj_sum {K : ℕ} (u : Fin K → E) :
    P.proj (∑ i, u i) = ∑ i, P.proj (u i) := by
  apply P.unique (P.space.sum_mem fun i _ => P.mem (u i))
  intro z hz
  rw [map_sum,← sum_sub_distrib,sum_inner]
  exact sum_eq_zero fun i _ => P.orth _ hz

theorem proj_smul (r : ℝ) (u : E) : P.proj (r • u) = r • P.proj u := by
  apply P.unique (P.space.smul_mem r (P.mem u))
  intro z hz
  rw [map_smul,← smul_sub,real_inner_smul_left,P.orth u hz,mul_zero]

theorem continuous_proj : Continuous P.proj := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have hd := P.space.sub_mem (P.mem u) (P.mem v)
  have h := real_inner_le_norm (u-v) (P.embed (P.proj u-P.proj v))
  have he : ⟪u-v,P.embed (P.proj u-P.proj v)⟫ = ‖P.proj u-P.proj v‖^2 := by
    rw [← P.iso,← real_inner_self_eq_norm_sq,map_sub,inner_sub_left,inner_sub_left]
    have hu := P.orth u hd
    have hv := P.orth v hd
    rw [map_sub,inner_sub_left] at hu hv
    linarith
  rw [he,P.iso] at h
  nlinarith [norm_nonneg (u-v)]

end HilbertCut
end
end Liouville
