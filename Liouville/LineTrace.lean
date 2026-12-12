import Liouville.PieceLaw
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r p : ℕ}

def keep (p : ℕ) (g : Row) (n : ℕ) := if p ∣ n then g n else 0

theorem keep_lift (hr : 0 < r) (g : Row) :
    liftDiv (r*p) (dilate p g) = liftDiv r (keep p g) := by
  funext t
  by_cases h : r ∣ t
  · obtain ⟨s,rfl⟩ := h
    simp only [liftDiv,keep,dilate,Nat.mul_dvd_mul_iff_left hr,dvd_mul_right,if_true,
      Nat.mul_div_cancel_left _ hr,← Nat.div_div_eq_div_mul]
    split
    · next h => rw [Nat.mul_div_cancel' h]
    rfl
  simp [liftDiv,h,show ¬ r*p ∣ t from fun hu => h (dvd_trans (dvd_mul_right _ _) hu)]

def lineRow (j : Index x W) (r : ℕ) (f g : Row) (n : ℕ) :=
  f (r*(offset j r+n+1)) * g (offset j r+n+1)

def discrepancy (p n : ℕ) : ℝ := (if p ∣ n then (p:ℝ) else 0) - 1

theorem slice_linear (hx : 2 ≤ x) (hr : 0 < r) (hp : 0 < p)
    (j : Index x W) (f g : Row) :
    sliceCorr j (r*p) f (dilate p g) - sliceCorr j r f g =
      (r:ℝ)/W * ∑ n ∈ range (size j r),
        discrepancy p (offset j r+n+1) * lineRow j r f g n := by
  rw [← slice_eq hx (Nat.mul_pos hr hp),← slice_eq hx hr,keep_lift hr]
  change ((r*p:ℕ):ℝ) * ((∑ i ∈ tile j, f (i+1) * liftDiv r (keep p g) (i+1))/((tile j).card:ℝ)) -
    (r:ℝ) * ((∑ i ∈ tile j, f (i+1) * liftDiv r g (i+1))/((tile j).card:ℝ)) = _
  rw [stride_sum hr,stride_sum hr,show (tile j).card = W by simp [tile],
    ← Fin.sum_univ_eq_sum_range,Nat.cast_mul]
  simp only [sum_div,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  unfold discrepancy lineRow subrow shiftRow keep
  split <;> ring

end
end Liouville.Interval
