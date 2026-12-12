import Liouville.LogBand
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def bandProduct (r : ℝ) := ∏ i : logBand r, bandPrimes r i
def radius (a : ℝ) (x : ℕ) := (Real.log x)^a

theorem band_product_bound (r : ℝ) : bandProduct r ≤ 4^⌊r^8⌋₊ := by
  apply le_trans _ (primorial_le_4_pow _)
  apply Nat.le_of_dvd (primorial_pos _)
  change (∏ i ∈ (logBand r).attach, i.val) ∣ _
  rw [prod_attach (logBand r) (fun p => p)]
  exact prod_dvd_prod_of_subset (logBand r) (primesTo (r^8)) (fun p => p) sdiff_subset

theorem radius_grows {a : ℝ} (ha : 0 < a) :
    Tendsto (radius a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem radius_budget {a : ℝ} (ha : 8*a < 1) :
    ∀ᶠ x in atTop, (⌊(radius a x)^8⌋₊:ℝ)*Real.log 4 ≤ Real.log x / 2 := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (by linarith : 0 < 1-8*a)).comp hl).eventually
      (eventually_ge_atTop (2 * Real.log 4))] with x hx he
  change 2 * Real.log 4 ≤ (Real.log x)^(1-8*a) at he
  have hh : (radius a x)^8 = (Real.log x)^(8*a) := by
    unfold radius
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
    ring_nf
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
    (Real.log_nonneg (by norm_num)))
  rw [hh]
  have h := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hx.le (8*a))
  rw [← Real.rpow_add hx,show 8*a+(1-8*a) = 1 by ring,Real.rpow_one] at h
  linarith

theorem band_period {a : ℝ} (ha : 8*a < 1) :
    Tendsto (fun x : ℕ => 1/((x:ℝ)+1) * (bandProduct (radius a x):ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun x : ℕ => Real.exp (-(Real.log x/2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hl.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [radius_budget ha,eventually_gt_atTop 0] with x hx hp
  have hp' : (0:ℝ) < x := by exact_mod_cast hp
  rw [← mul_div_right_comm,one_mul,show -(Real.log x/2) = Real.log x/2 - Real.log x by ring,
    Real.exp_sub,Real.exp_log hp']
  apply div_le_div₀ (by positivity) _ hp' (by linarith : (x:ℝ) ≤ x+1)
  have he := Real.exp_le_exp.mpr hx
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)] at he
  exact le_trans (by exact_mod_cast band_product_bound (radius a x)) he

end
end Liouville.Residues
