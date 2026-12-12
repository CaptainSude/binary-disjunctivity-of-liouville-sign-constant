import Liouville.LiftSample
namespace Liouville.Subgrid
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Approximate the projected group by w. The constant in the direct
estimate may depend on ε but is uniform as τ tends to zero. -/
def LiftTest (u y v : E) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ w : E, ‖y-w‖ ≤ τ ∧
      Nonempty (LiftSample ⟪u-w,v⟫ ε C τ B)

theorem LiftTest.orthogonal {u y v : E} (h : LiftTest u y v) : ⟪u-y,v⟫ = 0 := by
  obtain ⟨B,hB,tests⟩ := h
  by_contra hn
  let d := |⟪u-y,v⟫|
  have hd : 0 < d := abs_pos.mpr hn
  let ε := d / (4*(1+B))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hr⟩ := tests ε he
  let K := 1 + 3*C + ‖v‖
  have hk : 0 < K := by unfold K; positivity
  let τ := min 1 (d/(4*K))
  have ht : 0 < τ := lt_min (by norm_num) (by positivity)
  obtain ⟨w,hw,⟨S⟩⟩ := hr τ ht (min_le_left _ _)
  have hdiff : |⟪u-w,v⟫ - ⟪u-y,v⟫| ≤ τ * ‖v‖ := by
    rw [← inner_sub_left,sub_sub_sub_cancel_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hu := (le_div_iff₀ (by positivity : 0 < 4*K)).mp (show τ ≤ d/(4*K) from min_le_right _ _)
  have hv : ε * (4*(1+B)) = d := div_mul_cancel₀ _ (by positivity)
  have ha : d ≤ |⟪u-w,v⟫| + τ*‖v‖ := by
    have h₁ := abs_sub_abs_le_abs_sub ⟪u-y,v⟫ ⟪u-w,v⟫
    rw [abs_sub_comm] at h₁
    unfold d
    linarith
  unfold K at hu
  linarith [S.estimate ht he hC]

end
end Liouville.Subgrid
