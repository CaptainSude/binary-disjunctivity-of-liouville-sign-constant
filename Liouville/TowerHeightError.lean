import Liouville.TowerHeight
namespace Liouville.Tower
open Filter
noncomputable section
variable {Y : ℕ → ℕ} {P : ℕ → ℝ} {Q : ℕ → Finset ℕ}

theorem height_error (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hb : Spectrum.Bands (fun i => (Y i:ℝ)) P Q)
    {v K τ : ℝ} {c : ℕ} (hv : 0 < v) (hk : 0 < K) (ht : 0 < τ) (hc : 0 < c) :
    ∀ᶠ i in atTop, K*(P i)^(-v) ≤ τ/4 ∧ ∀ W : ℝ, 0 ≤ W →
      4*(K*(P i)^(-v))*Y i*W ≤ (Y i:ℝ)*W/((c:ℝ)*height (Y i)) := by
  filter_upwards [hb.1.eventually (eventually_gt_atTop 0),
    height_small hy hb hv 0 (4*K/τ),height_small hy hb hv 1 (4*K*c)]
    with i hp h₁ h₂
  rw [pow_zero,mul_one] at h₁
  rw [pow_one] at h₂
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
  have hq : 0 < (P i)^v := (by positivity : 0 < 4*K/τ).trans_le h₁
  have hh : 0 < (c:ℝ)*height (Y i) := by
    have hx := height_pos (Y i)
    positivity
  constructor
  · apply (div_le_iff₀ hq).mpr
    linarith only [(div_le_iff₀ ht).mp h₁]
  intro W hw
  have h₃ : 4*(K/(P i)^v) ≤ 1/((c:ℝ)*height (Y i)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hq hh).mpr
    linarith only [h₂]
  rw [div_eq_mul_one_div ((Y i:ℝ)*W), mul_comm ((Y i:ℝ)*W), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)) hw
end
end Liouville.Tower
