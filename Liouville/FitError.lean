import Liouville.GreedyFit
namespace Liouville.Fit
open Residues Generated OrbitPredictor
noncomputable section

theorem normalized {m q : ℕ} (hm : 2 ≤ m) (hq : m ≤ q) (z h : ℝ) (hh : |h| ≤ 1) :
    |z-(unitClip z-h)|^m ≤ (3^m+2) * |z|^q + 2*z*h + ((unitClip z-h)^2 - (unitClip z)^2) := by
  by_cases hz : |z| ≤ 1
  · rw [clip_fixed hz,sub_sub_cancel]
    have he := pow_le_pow_of_le_one (abs_nonneg h) hh hm
    rw [sq_abs] at he
    linarith [show 0 ≤ ((3:ℝ)^m+2) * |z|^q by positivity]
  have hz' := le_of_not_ge hz
  have ha := clip_bound z
  have hd : |z-(unitClip z-h)| ≤ 3*|z| := by
    linarith [abs_sub z (unitClip z-h),abs_sub (unitClip z) h]
  have he := (pow_le_pow_left₀ (abs_nonneg _) hd m)
  rw [mul_pow] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz' hq)
    (by positivity : 0 ≤ (3:ℝ)^m))
  have hb : 2*z*h + ((unitClip z-h)^2 - (unitClip z)^2) ≥ -2*|z| := by
    have ht : |z-unitClip z| ≤ |z| := by
      have hh' := cap_sign (v := z) (show (0:ℝ) < 1 by norm_num)
      simp only [cap,div_one,one_mul] at hh'
      exact (sq_le_sq.mp (by nlinarith [sq_nonneg (unitClip z)] :
        (z-unitClip z)^2 ≤ z^2))
    have hu := (mul_le_of_le_one_right (abs_nonneg (z-unitClip z)) hh).trans ht
    rw [← abs_mul] at hu
    nlinarith [(abs_le.mp hu).1,sq_nonneg h]
  have hn : 2*|z| ≤ 2*|z|^q := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz' (show 1 ≤ q by omega))
      (by norm_num : (0:ℝ) ≤ 2)
  linarith

def truncRow (R : ℝ) (f : Row) : Row := fun t => unitClip (f t/R)
def rest (R : ℝ) (f h : Row) : Row := fun t => R * (truncRow R f t-h t)
def power (x m : ℕ) (f : Row) := meanOn x (fun t => |f t|^m)

theorem rest_bound {R : ℝ} (hR : 0 < R) {h : Row} (hh : ∀ t, |h t| ≤ 1) (f : Row) (t : ℕ) :
    |rest R f h t| ≤ R*2 := by
  rw [rest,abs_mul,abs_of_pos hR]
  apply mul_le_mul_of_nonneg_left _ hR.le
  unfold truncRow
  linarith [abs_sub (unitClip (f t/R)) (h t),clip_bound (f t/R),hh t]

theorem rest_error {x m q : ℕ} (hx : 0 < mass x (x^2)) (hm : 2 ≤ m) (hq : m ≤ q)
    {R : ℝ} (hR : 0 < R) {f h : Row} (hh : ∀ t, |h t| ≤ 1)
    (hl : loss x (truncRow R f) h ≤ loss x (truncRow R f) 0) :
    power x m (f-rest R f h) ≤
      R^m * (((3:ℝ)^m+2)/R^q * power x q f + (2/R)*score x f h) := by
  let a := truncRow R f
  have he : power x m (f-rest R f h) ≤ R^m *
      ((((3:ℝ)^m+2)/R^q * power x q f + (2/R)*meanOn x (fun t => f t * h t)) +
        (loss x a h - loss x a 0)) := by
    unfold power loss
    rw [← mean_mul,← mean_mul,← mean_add,← mean_sub,← mean_add,← mean_mul]
    apply mean_mono hx
    intro t _
    change |f t-R*(a t-h t)|^m ≤ R^m * (_ + ((a t-h t)^2 - (a t-0)^2))
    rw [show f t-R*(a t-h t) = R*(f t/R-(a t-h t)) by
      rw [mul_sub R (f t/R),mul_div_cancel₀ _ hR.ne'],abs_mul,abs_of_pos hR,mul_pow,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (normalized hm hq (f t/R) (h t) (hh t)).trans_eq
    rw [abs_div,abs_of_pos hR,div_pow]
    unfold a truncRow
    ring
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_of_nonpos_right (sub_nonpos.mpr hl)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

end
end Liouville.Fit
