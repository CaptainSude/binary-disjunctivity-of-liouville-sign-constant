import Liouville.ReturnDirect
import Liouville.WidthLogs
namespace Liouville.Interval
open Fit Finset Filter Residues
noncomputable section
variable {a b ε : ℝ}

theorem width_tiny (ha : 0 < a) (hb : 0 < b) (i : ℕ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, 10*(width a b i x:ℝ)^2 ≤ (x+1:ℝ)*ε ∧
      8*Real.log (width a b i x) ≤ mass x (x^2)*ε := by
  let D := b+2*a*i
  have hd : 0 < D := by unfold D; positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp ht
  have h := (isLittleO_log_rpow_rpow_atTop (D*2) (by norm_num : (0:ℝ)<1)).def
    (by positivity : 0 < ε/10)
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).def
    (by positivity : 0 < ε/(32*D))
  filter_upwards [ht.eventually h,hl.eventually hs,hl.eventually (eventually_gt_atTop 1),
    mass_log_floor,width_logs ha hb i] with x hh hs' hx hm hw
  change 1 < Real.log x at hx
  have hp : 0 < Real.log x := by linarith
  constructor
  · have hu : (width a b i x:ℝ) ≤ (Real.log x)^D := by
      apply (Real.log_le_log_iff (Nat.cast_pos.mpr (width_pos _ _ _ _)) (by positivity)).mp
      rw [Real.log_rpow hp]
      exact hw.2
    simp only [Real.norm_eq_abs,Real.rpow_one,Nat.abs_cast] at hh
    have h₂ : (width a b i x:ℝ)^2 ≤ (Real.log x)^(D*2) := by
      convert pow_le_pow_left₀ (by positivity) hu 2 using 1
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
    linarith [h₂.trans ((le_abs_self _).trans hh)]
  simp only [Function.comp_apply,Real.rpow_one,Real.norm_eq_abs,abs_of_pos (Real.log_pos hx),
    abs_of_pos hp] at hs'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hs'
  have hu : Real.log (width a b i x) ≤ D*Real.log (Real.log x) := hw.2
  nlinarith [mul_le_mul_of_nonneg_right hm he.le]

end
end Liouville.Interval
