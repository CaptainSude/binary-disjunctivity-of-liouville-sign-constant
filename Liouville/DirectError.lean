import Liouville.StrideBridge
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {d L : ℕ} {g h : Row} {ε C : ℝ}

theorem corr_error (he : 0 < ε) (f : Fin L → ℝ)
    (hs : (∑ i : Fin L, (g i.val-h i.val)^2) / (L:ℝ) ≤ ε^2) :
    |corr f g - corr f h| ≤ ε * (1 + (∑ i, f i^2)/(L:ℝ)) := by
  have hz : 2*ε * |corr f g - corr f h| ≤
      ε^2 * ((∑ i, f i^2)/(L:ℝ)) + (∑ i : Fin L, (g i.val-h i.val)^2)/(L:ℝ) := by
    rw [corr,corr,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)),
      ← mul_div_assoc,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*ε)).trans
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul]
    nlinarith [sq_nonneg (ε*|f i|-|g i.val-h i.val|),sq_abs (f i),sq_abs (g i.val-h i.val),
      congrArg (fun x : ℝ => ε^2*x) (sq_abs (f i))]
  have hp : 0 ≤ (∑ i, f i^2)/(L:ℝ) := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*ε)
  linarith [mul_nonneg (sq_nonneg ε) hp,sq_nonneg ε]

theorem smooth_to_direct (he : 0 < ε)
    (hs : (∑ i : Fin L, (g i.val-h i.val)^2) / (L:ℝ) ≤ (ε/2)^2)
    (hd : SmoothDirect d L h (ε/2) C) : Direct d L g ε C := by
  intro f
  have ha := (abs_sub_abs_le_abs_sub (corr f g) (corr f h)).trans (corr_error (half_pos he) f hs)
  linarith [hd f,mul_le_mul_of_nonneg_left (abs_energy f) (half_pos he).le]

def SmoothAt (d L : ℕ) (g : Row) (ε C : ℝ) :=
  ∃ h : Row, (∑ i : Fin L, (g i.val-h i.val)^2) / (L:ℝ) ≤ (ε/2)^2 ∧
    SmoothDirect d L h (ε/2) C

theorem SmoothAt.direct (he : 0 < ε) (h : SmoothAt d L g ε C) : Direct d L g ε C := by
  obtain ⟨_,hs,hd⟩ := h
  exact smooth_to_direct he hs hd

end
end Liouville.Interval
