import Liouville.IntervalBridge
namespace Liouville.Fit.Layout
open Finset Residues
noncomputable section
attribute [local instance] Layout.fj
variable {x : ℕ} (L : Layout x)

def integral (f : Row) := ∑ j, L.μ j * L.avg j f
def gap (f : Row) := meanOn x f - L.integral f

theorem integral_pos {f : Row} (h : ∀ t, 0 ≤ f t) : 0 ≤ L.integral f :=
  sum_nonneg fun j _ => mul_nonneg (L.pos j)
    (div_nonneg (sum_nonneg fun _ _ => h _) (by positivity))

theorem gap_sub (f g : Row) : L.gap (fun t => f t-g t) = L.gap f-L.gap g := by
  simp only [gap,mean_sub,integral,avg,sum_sub_distrib,sub_div,mul_sub]
  ring

theorem gap_add (f g : Row) : L.gap (fun t => f t+g t) = L.gap f+L.gap g := by
  simp only [gap,mean_add,integral,avg,sum_add_distrib,add_div,mul_add]
  ring

theorem gap_scale (c : ℝ) (f : Row) :
    L.gap (fun t => c*f t) = c*L.gap f := by
  rw [gap,gap,mean_mul,mul_sub]
  congr 1
  unfold integral avg
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  ring

theorem gap_le (f : Row) (R : ℝ) :
    2*R*L.gap f ≤ R^2*L.gap (fun _ => 1) + meanOn x (fun t => f t^2) := by
  let g := fun t => (R^2*1+f t^2) - 2*R*f t
  have hg (t) : 0 ≤ g t := by unfold g; nlinarith [sq_nonneg (R-f t)]
  have he : 0 ≤ L.gap g := sub_nonneg.mpr (L.dominated g hg)
  unfold g at he
  rw [gap_sub,gap_add,gap_scale,gap_scale] at he
  apply (sub_nonneg.mp he).trans
  exact add_le_add le_rfl (sub_le_self _ (L.integral_pos fun _ => sq_nonneg _))

theorem gap_abs (f : Row) (R : ℝ) :
    2*R*|L.gap f| ≤ R^2*L.gap (fun _ => 1) + meanOn x (fun t => f t^2) := by
  rcases le_total 0 (L.gap f) with h|h
  · rw [abs_of_nonneg h]
    exact L.gap_le f R
  rw [abs_of_nonpos h]
  have he := L.gap_le (fun t => (-1)*f t) R
  rw [gap_scale] at he
  simpa using he

end
end Liouville.Fit.Layout
