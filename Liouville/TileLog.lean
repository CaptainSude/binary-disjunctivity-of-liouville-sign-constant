import Liouville.CoeffPaint
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Liouville.Tile
open Collision
noncomputable section

def clock (W x Y t : ℝ) := W*x*Real.exp (t/Y)

theorem clock_shift {W x y Y u v : ℝ} {k : ℕ × ℕ}
    (hx : 0 < x) (hy : 0 < y) (hY : 0 < Y) (hp : 0 < k.1) (hq : 0 < k.2)
    (he : center Y x + u + Collision.shift Y k = center Y y + v) :
    clock W y Y v = (k.1:ℝ)*(clock W x Y u / k.2) := by
  have hh := congrArg (fun a => Real.exp (a/Y)) he
  simp only [center,Collision.shift,add_div,mul_div_cancel_left₀ _ hY.ne',Real.exp_add,
    Real.exp_log (div_pos hx hY),Real.exp_log (div_pos hy hY),
    Real.exp_log (show 0 < (k.1:ℝ)/k.2 by positivity)] at hh
  unfold clock
  calc
    _ = W*Y*(y/Y*Real.exp (v/Y)) := by field_simp
    _ = _ := by rw [← hh]; field_simp

theorem clock_near {W x Y u q : ℝ}
    (hw : 0 < W) (hx : 0 ≤ x) (hx' : x ≤ 2*Y) (hY : 1 ≤ Y) (hq : 0 < q)
    (hu : |u| ≤ 1/5) :
    |q*(clock W x Y u/q)/W - x| ≤ 1 := by
  have hpos : 0 < Y := by linarith
  have he : |u/Y| ≤ 1 := by
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    linarith
  rw [mul_div_cancel₀ _ hq.ne',clock,mul_assoc,mul_div_cancel_left₀ _ hw.ne',
    ← mul_sub_one,abs_mul,abs_of_nonneg hx]
  refine (mul_le_mul hx' (Real.abs_exp_sub_one_le he) (abs_nonneg _) (by positivity)).trans ?_
  rw [abs_div,abs_of_pos hpos,show 2*Y*(2*(|u|/Y)) = 4*|u| by field_simp; ring]
  linarith

theorem clock_deriv (W x Y t : ℝ) : HasDerivAt (clock W x Y) (clock W x Y t/Y) t := by
  have h := (((hasDerivAt_id' t).div_const Y).exp).const_mul (W*x)
  unfold clock
  convert h using 1
  ring

theorem log_deriv (p : Polynomial ℝ) (W x Y t : ℝ) :
    HasDerivAt (fun s => p.eval (clock W x Y s))
      (p.derivative.eval (clock W x Y t)*(clock W x Y t/Y)) t :=
  (p.hasDerivAt (clock W x Y t)).comp t (clock_deriv W x Y t)

end
end Liouville.Tile
