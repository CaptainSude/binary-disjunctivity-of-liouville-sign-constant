import Liouville.CountInsert
namespace Liouville.Residues
open Filter Topology
noncomputable section

theorem mass_log_floor : ∀ᶠ x : ℕ in atTop, Real.log x / 4 ≤ mass x (x^2) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with x hx hp
  change 2 ≤ Real.log x at hx
  let n := ⌊Real.log x⌋₊
  have he : (2:ℝ)^n ≤ x := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_bounds.2])).trans
      (Nat.floor_le (by linarith))
  have h := harm_log (x := x) (n := n) (by exact_mod_cast he)
  unfold n at h
  linarith [Nat.lt_floor_add_one (Real.log x)]

theorem size_over_mass {a : ℝ} (hu : 8*a < 1) :
    Tendsto (fun x : ℕ => (radius a x)^8 / mass x (x^2)) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((tendsto_rpow_atTop (by linarith : 0 < 1-8*a)).comp hl).inv_tendsto_atTop
  have hv := ht.const_mul 4
  rw [mul_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · filter_upwards [eventually_ge_atTop 2] with x hx
    exact div_nonneg (by positivity) (by linarith [harm_lower hx])
  filter_upwards [hl.eventually (eventually_gt_atTop 0),mass_log_floor] with x hx hm
  change 0 < Real.log x at hx
  change _ ≤ 4*((Real.log x)^(1-8*a))⁻¹
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hm).trans
  unfold radius
  rw [← Real.rpow_mul_natCast hx.le,Real.rpow_sub hx,Real.rpow_one]
  push_cast
  rw [mul_comm a,inv_div]
  exact le_of_eq (by ring)

def divisionCost (a : ℝ) (x : ℕ) :=
  2*(radius a x)^8 / mass x (x^2) + (1/(radius a x)^4 + 2/mass x (x^2))

theorem cost_vanishes {a : ℝ} (ha : 0 < a) (hu : 8*a < 1) :
    Tendsto (divisionCost a) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm : Tendsto (fun x : ℕ => mass x (x^2)) atTop atTop :=
    tendsto_atTop_mono' _ mass_log_floor (hl.atTop_div_const (by norm_num : (0:ℝ)<4))
  have h₁ : Tendsto (fun x => 1/(radius a x)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (radius_grows ha))
  have h₂ : Tendsto (fun x => 2/mass x (x^2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hm
  simpa only [divisionCost,mul_zero,zero_add,← mul_div_assoc] using
    ((size_over_mass hu).const_mul 2).add (h₁.add h₂)

end
end Liouville.Residues
