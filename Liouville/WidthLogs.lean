import Liouville.NestedWidths
import Liouville.ShortIntervals
namespace Liouville.Interval
open Filter Residues Sliding
noncomputable section
variable {a b : ℝ}

theorem width_logs (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    ∀ᶠ x : ℕ in atTop, (i:ℝ)*a*Real.log (Real.log x) ≤ Real.log (width a b i x) ∧
      Real.log (width a b i x) ≤ (b+2*a*i)*Real.log (Real.log x) := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 1),(radius_grows ha).eventually (eventually_ge_atTop 2)] with x hx hr
  change 1 ≤ Real.log x at hx
  have hp : 0 < Real.log x := by linarith
  have hw : (width a b i x:ℝ) ≤ (Real.log x)^(b+2*a*i) := by
    rw [width,Nat.cast_mul,Nat.cast_pow,Real.rpow_add hp,Real.rpow_mul_natCast hp.le]
    exact mul_le_mul (len_le hb hx) (pow_le_pow_left₀ (by positivity)
      (len_le (by positivity : 0 < 2*a) hx) _) (by positivity) (Real.rpow_nonneg hp.le _)
  have hl : radius a x ≤ (positiveLen (2*a) x:ℝ) := by
    have hf := Nat.lt_floor_add_one (radius (2*a) x)
    have hs : radius (2*a) x = radius a x ^ 2 := by
      unfold radius
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num [mul_comm]
    apply le_trans _ (Nat.cast_le.mpr (le_max_right _ _))
    change radius a x ≤ (⌊radius (2*a) x⌋₊:ℝ)
    nth_rw 1 [hs] at hf
    nlinarith
  have hlow : radius a x ^ i ≤ (width a b i x:ℝ) := by
    rw [width,Nat.cast_mul,Nat.cast_pow]
    apply (pow_le_pow_left₀ (by linarith) hl i).trans
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast len_pos b x)
  have hl' := Real.log_le_log (pow_pos (by linarith : 0 < radius a x) i) hlow
  have hu := Real.log_le_log (Nat.cast_pos.mpr (width_pos a b i x)) hw
  rw [Real.log_pow,radius,Real.log_rpow hp] at hl'
  rw [Real.log_rpow hp] at hu
  exact ⟨by linarith,hu⟩

end
end Liouville.Interval
