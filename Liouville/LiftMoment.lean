import Liouville.OrdinaryLift
namespace Liouville.ArrayModel
open Filter Topology Residues
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : ArrayModel H E)

theorem off_convergence (hm : MertensInput) {x : H} (hx : x ∈ A.G) :
    Tendsto (fun n => ordinaryOff A.a (A.X n) (A.v x n)) atTop
      (𝓝 ((Real.log 2)^2*A.quadratic x)) := by
  have h := off_row_limit hm A.pos A.small A.grows 0 (A.bounded x hx) (A.stride x hx)
    (A.normR x hx 1) (A.square hm hx 1)
  have h' : Tendsto (fun n => offRow A.a (A.X n) (A.v x n)) atTop
      (𝓝 ((Real.log 2)^2*A.quadratic x)) := by
    norm_num [quadratic] at h ⊢
    exact h
  have ht := (((bandMass_limit hm A.pos).pow 2).mul
    ((size_over_mass A.small).const_mul 4)).comp A.grows
  rw [mul_zero,mul_zero] at ht
  have he : Tendsto (fun n => ordinaryOff A.a (A.X n) (A.v x n) -
      offRow A.a (A.X n) (A.v x n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ => abs_nonneg _
    filter_upwards [A.grows.eventually (eventually_ge_atTop 2)] with n hn
    exact ordinary_off_bound A.a hn (A.bounded x hx n)
  simpa using he.add h'

theorem raw_norm_limit (hm : MertensInput) {x : H} (hx : x ∈ A.G) :
    Tendsto (fun n => meanOn (A.X n) (fun t => (rawLift A.a (A.X n) (A.v x n) t)^2))
      atTop (𝓝 (‖x‖^2 / Real.log 2 + A.quadratic x)) := by
  have hg (n t : ℕ) : |A.v x n t ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (A.bounded x hx n t)
  have hd := raw_diag_limit hm A.pos A.small A.grows hg (A.norm x hx)
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht := ((((bandMass_limit hm A.pos).comp A.grows).inv₀ hp.ne').pow 2).mul
    (hd.add (A.off_convergence hm hx))
  rw [show (Real.log 2)⁻¹^2 * (Real.log 2 * ‖x‖^2 + (Real.log 2)^2 * A.quadratic x) =
      ‖x‖^2 / Real.log 2 + A.quadratic x by field_simp] at ht
  exact ht.congr fun n => (ordinary_expansion _ _ _).symm

end
end Liouville.ArrayModel
