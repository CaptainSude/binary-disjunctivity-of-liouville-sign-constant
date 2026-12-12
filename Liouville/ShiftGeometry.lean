import Liouville.WaveBridge
namespace Liouville.Collision
open Finset
noncomputable section

def center (Y x : ℝ) := Y*Real.log (x/Y)
def shift (Y : ℝ) (k : ℕ × ℕ) := Y*Real.log ((k.1:ℝ)/k.2)

theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b-a ≤ b*(Real.log b-Real.log a) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < a/b by positivity)
  rw [Real.log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at h
  linarith

theorem center_gap {Y x y : ℝ} (hy : 0 < Y) (hx : Y ≤ x)
    (hu : y ≤ 2*Y) (h : x+1 ≤ y) : 1/2 ≤ center Y y-center Y x := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have hh := log_gap hp hq
  have hl := Real.log_le_log hp (show x ≤ y by linarith)
  unfold center
  rw [Real.log_div hp.ne' hy.ne',Real.log_div hq.ne' hy.ne']
  linarith only [hh,h,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl)]

theorem log_near {Y P a b : ℝ} (hy : 0 < Y) (hp : 0 < P)
    (ha : P*Y ≤ a) (hb : P*Y ≤ b) (h : |a-b| ≤ P/10) :
    Y*(Real.log a-Real.log b) ≤ 1/10 := by
  have h₁ := lt_of_lt_of_le (mul_pos hp hy) ha
  have h₂ := lt_of_lt_of_le (mul_pos hp hy) hb
  rcases le_total a b with hl|hl
  · exact (mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr
      (Real.log_le_log h₁ hl))).trans (by norm_num)
  have ht := Real.log_le_log h₂ hl
  have ht' := Real.log_le_sub_one_of_pos (show 0 < a/b by positivity)
  rw [Real.log_div h₁.ne' h₂.ne',le_sub_iff_add_le,le_div_iff₀ h₂] at ht'
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht',(abs_le.mp h).2,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht)]

theorem shift_near {Y P x y : ℝ} {k : ℕ × ℕ} (hy : 0 < Y) (hp : 0 < P)
    (hx : Y ≤ x) (hy' : Y ≤ y) (hk : P ≤ k.1 ∧ P ≤ k.2)
    (h : |k.1*x-k.2*y| ≤ P/10) :
    |center Y x+shift Y k-center Y y| ≤ 1/10 := by
  have ha := mul_le_mul hk.1 hx hy.le (hp.trans_le hk.1).le
  have hb := mul_le_mul hk.2 hy' hy.le (hp.trans_le hk.2).le
  have h₁ := log_near hy hp ha hb h
  have h₂ := log_near hy hp hb ha ((abs_sub_comm _ _).le.trans h)
  have hp' := hp.trans_le hk.1
  have hq' := hp.trans_le hk.2
  have hx' := hy.trans_le hx
  have hz := hy.trans_le hy'
  unfold center shift
  rw [Real.log_div hx'.ne' hy.ne',Real.log_div hp'.ne' hq'.ne',Real.log_div hz.ne' hy.ne']
  rw [Real.log_mul hp'.ne' hx'.ne',Real.log_mul hq'.ne' hz.ne'] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end
end Liouville.Collision
