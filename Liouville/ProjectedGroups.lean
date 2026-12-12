import Liouville.LiftOrthogonal
import Liouville.HilbertCut
import Liouville.GroupReading
namespace Liouville
open Filter Topology Residues Finset
open scoped RealInnerProductSpace
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Residues.sum_group_lift {K : ℕ} {a : ℝ} {x : ℕ} (c : Band a x → Fin K)
    (g : ℕ → ℝ) (t : ℕ) :
    (∑ i, groupLift (bin c i) g t) = rawLift a x g t := by
  unfold groupLift groupSum bin rawLift downSum
  rw [← mul_sum]
  simp_rw [sum_filter]
  rw [sum_comm]
  simp [bandPrimes]

namespace ArrayModel
variable (A : ArrayModel H E)

/-- A bounded generator and its ordinary lift. Only the restricted-cube
estimate remains an arithmetic input. The space of projection is fixed. -/
def ProjectedGroups (x : H) (s : E) (V : Submodule ℝ H) (J : H →L[ℝ] E) : Prop :=
  ∃ g : ℕ → ℕ → ℝ, (∀ n t, |g n t| ≤ 1) ∧
    Tendsto (fun n => meanOn (A.X n) (fun t => g n t ^ 2)) atTop (𝓝 (‖x‖^2)) ∧
  ∀ K : ℕ, 0 < K → ∃ c : ∀ n, Band A.a (A.X n) → Fin K,
    (∀ i, Tendsto (fun n => groupMass (bin (c n) i)) atTop (𝓝 (Real.log 2/K))) ∧
    ∃ (φ : ℕ → ℕ) (u : Fin K → E), Tendsto φ atTop atTop ∧
      s = ∑ i, u i ∧
      (∀ i, Tendsto (fun n => meanOn (A.X (φ n)) (fun t =>
        (groupLift (bin (c (φ n)) i) (g (φ n)) t)^2)) atTop (𝓝 (‖u i‖^2))) ∧
      ∀ i j, i ≠ j → ∀ y ∈ V, (∀ z ∈ V, ⟪u i - J y,J z⟫ = 0) →
        Subgrid.LiftTest (u i) (J y) (u j)

variable [CompleteSpace H]

theorem reading_of_projected {x : H} {s : E} (P : HilbertCut H E)
    (h : A.ProjectedGroups x s P.space P.embed) :
    A.GroupReading x s (P.embed (P.proj s)) := by
  obtain ⟨g,hg,hn,h⟩ := h
  refine ⟨g,hg,hn,fun K hk => ?_⟩
  obtain ⟨c,hc,φ,u,hφ,hs,ht,hdis⟩ := h K hk
  refine ⟨c,hc,φ,u,fun i => P.embed (P.proj (u i)),hφ,hs,?_,?_,?_,ht⟩
  · rw [hs,P.proj_sum,map_sum]
  · exact fun i j => P.orth _ (P.mem _)
  · exact fun i j hij => (hdis i j hij _ (P.mem _) (fun _ hz => P.orth _ hz)).orthogonal

theorem extend_projection (hm : MertensInput) (R : H →L[ℝ] E) (P : HilbertCut H E)
    (D : Set H) (hd : D ⊆ A.G)
    (hg : ∀ y ∈ D, A.ProjectedGroups y (R y) P.space P.embed)
    {x : H} (hx : x ∈ closure {z | ∃ (r : ℝ) (y : H), y ∈ D ∧ z = r • y}) :
    ‖R x - P.embed (P.proj (R x))‖^2 ≤ ‖x‖^2 / Real.log 2 := by
  have hc : IsClosed {z | ‖R z - P.embed (P.proj (R z))‖^2 ≤ ‖z‖^2 / Real.log 2} :=
    isClosed_le ((R.continuous.sub (P.embed.continuous.comp
      (P.continuous_proj.comp R.continuous))).norm.pow 2) ((continuous_norm.pow 2).div_const _)
  apply closure_minimal _ hc hx
  rintro _ ⟨r,y,hy,rfl⟩
  have h := (A.group_estimate hm (hd hy) (A.reading_of_projected P (hg y hy))).split.energy
  simp only [Set.mem_setOf_eq,map_smul,P.proj_smul,← smul_sub,norm_smul,mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end ArrayModel
end
end Liouville
