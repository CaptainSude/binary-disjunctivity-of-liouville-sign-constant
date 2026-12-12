import Liouville.MenuBridge
namespace Liouville.Generated
open Windows Residues
noncomputable section

def cap (R v : ℝ) := R * unitClip (v/R)

theorem cap_dist {R v x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    |cap R v - x| ≤ |v-x| := by
  have h : unitClip (x/R) = x/R := clip_fixed (by
    rw [abs_div,abs_of_pos hR]; exact (div_le_one hR).mpr hx)
  have ht := mul_le_mul_of_nonneg_left (clip_lip (v/R) (x/R)) hR.le
  rw [h] at ht
  have he (a : ℝ) : R * |a| = |R*a| := by rw [abs_mul,abs_of_pos hR]
  rw [he,he] at ht
  unfold cap
  simpa only [mul_sub,mul_div_cancel₀ _ hR.ne'] using ht

theorem cap_sign {R v : ℝ} (hR : 0 < R) :
    0 ≤ (v-cap R v) * cap R v := by
  unfold cap unitClip
  nth_rw 1 [← mul_div_cancel₀ v hR.ne']
  generalize v/R = a
  rw [← mul_sub, mul_mul_mul_comm]
  apply mul_nonneg (mul_self_nonneg _)
  rcases le_total a (-1) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    nlinarith
  rw [max_eq_right (le_min (by norm_num) h)]
  rcases le_total a 1 with ha|ha
  · simp [min_eq_right ha]
  rw [min_eq_left ha]
  nlinarith

theorem cap_power {R : ℝ} (hR : 0 < R) (v u : ℝ) (p : ℕ) :
    |cap R v|^(2*p+2) ≤ 2*R^(2*p+1) * ((v-u) * unitClip (v/R)^(2*p+1)) +
      (2*|u|)^(2*p+2) := by
  let w := cap R v
  have h : w^2 ≤ 2*(v-u)*w + (2*|u|)^2 := by
    rw [mul_pow,sq_abs]
    nlinarith [cap_sign (v := v) hR,sq_nonneg (w+u),sq_nonneg u]
  have hh : 2*R^(2*p+1) * ((v-u) * unitClip (v/R)^(2*p+1)) =
      2*(v-u)*w*w^(2*p) := by
    change _ = 2*(v-u)*(R*unitClip (v/R))*(R*unitClip (v/R))^(2*p)
    rw [mul_pow,pow_succ,pow_succ (unitClip _)]
    ring
  rw [hh,show |cap R v|^(2*p+2) = w^(2*p)*w^2 by
    rw [pow_add,pow_mul, sq_abs,pow_mul]]
  have hn : 0 ≤ w^(2*p) := by rw [pow_mul]; positivity
  by_cases hw : |w| ≤ 2*|u|
  · have he : w^(2*p) ≤ (2*|u|)^(2*p) := by
      simpa only [pow_mul,sq_abs] using pow_le_pow_left₀ (abs_nonneg w) hw (2*p)
    rw [pow_add (2*|u|)]
    nlinarith [mul_le_mul_of_nonneg_right h hn,mul_le_mul_of_nonneg_right he (sq_nonneg (2*|u|))]
  · have ht : 2*u*w ≤ w^2 := by
      have hd := mul_le_mul_of_nonneg_right (le_of_not_ge hw) (abs_nonneg w)
      nlinarith [le_abs_self (u*w),abs_mul u w,sq_abs w]
    have hv : w^2 ≤ 2*(v-u)*w := by nlinarith [cap_sign (v := v) hR]
    have he := mul_le_mul_of_nonneg_right hv hn
    rw [mul_comm (w^(2*p))]
    exact he.trans (le_add_of_nonneg_right (by positivity))

end
end Liouville.Generated
