import Liouville.DivisionSum
namespace Liouville.Residues
open Filter Topology
noncomputable section
variable {a : ℝ} {X : ℕ → ℕ} {f : ℕ → ℕ → ℝ}

theorem bandMass_limit (hm : MertensInput) (ha : 0 < a) :
    Tendsto (bandMass a) atTop (𝓝 (Real.log 2)) :=
  (logBand_limit hm).comp (radius_grows ha)

theorem down_error (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hf : ∀ n t, |f n t| ≤ 1) (j : ℕ) :
    Tendsto (fun n => ((j:ℝ)+1)*countMoment a (j+1) (X n) (down a (X n) j (f n)) -
      bandMass a (X n)*countMoment a j (X n) (f n)) atTop (𝓝 0) := by
  have ht := ((bandMass_limit hm ha).mul (cost_vanishes ha hu)).comp hx
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => abs_nonneg _
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    ((radius_grows ha).comp hx).eventually (eventually_gt_atTop 0)] with n hn hr
  exact division_sum hn hr j (hf n)

theorem one_division (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hf : ∀ n t, |f n t| ≤ 1) (j : ℕ) :
    Tendsto (fun n => conditional a (j+1) (X n) (down a (X n) j (f n)) -
      conditional a j (X n) (f n)) atTop (𝓝 0) := by
  have h₀ := (fraction_limit hm ha hu j).comp hx
  have h₁ := (fraction_limit hm ha hu (j+1)).comp hx
  have h₂ := h₁.const_mul ((j:ℝ)+1)
  have h₃ := (((bandMass_limit hm ha).comp hx).mul h₀).sub h₂
  have he : Real.log 2 * poisson (Real.log 2) j - ((j:ℝ)+1)*poisson (Real.log 2) (j+1) = 0 := by
    rw [poisson_step,mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0),sub_self]
  rw [he] at h₃
  have hb : IsBoundedUnder (· ≤ ·) atTop
      ((fun x : ℝ => ‖x‖) ∘ (fun n => conditional a j (X n) (f n))) := by
    refine ⟨1,?_⟩
    change ∀ᶠ n in atTop, ‖conditional a j (X n) (f n)‖ ≤ 1
    filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
    rw [Real.norm_eq_abs]
    exact conditional_bound hn (hf n)
  have ht := ((down_error hm ha hu hx hf j).add
    (h₃.zero_mul_isBoundedUnder_le hb)).div h₂
      (mul_pos (by positivity) (poisson_pos (j+1))).ne'
  rw [zero_add,zero_div] at ht
  apply ht.congr'
  filter_upwards [(tendsto_order.mp h₀).1 0 (poisson_pos j),
    (tendsto_order.mp h₁).1 0 (poisson_pos (j+1))] with n hn hp
  simp only [Pi.div_apply,Function.comp_apply,conditional] at *
  field_simp
  ring

theorem down_limit (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hf : ∀ n t, |f n t| ≤ 1) {j : ℕ} {b : ℝ}
    (hl : Tendsto (fun n => conditional a j (X n) (f n)) atTop (𝓝 b)) :
    Tendsto (fun n => conditional a (j+1) (X n) (down a (X n) j (f n))) atTop (𝓝 b) := by
  simpa using (one_division hm ha hu hx hf j).add hl

end
end Liouville.Residues
