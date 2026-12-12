import Liouville.WaveSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace Liouville.Abelian
open Finset Sliding Fit
noncomputable section

theorem cos_change (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun u => -Real.sin u)
    (fun u _ => (Real.hasDerivAt_cos u).hasDerivWithinAt)
    (fun u _ => by simpa using Real.abs_sin_le_one u)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa using h

variable {R U L : ℝ} {H : ℕ} {s e : Row}

theorem cos_variation (c θ : ℝ) (hc : |c| ≤ U) (hL : 0 ≤ L) (hH : 0 < H)
    (hs : ∀ i < H, |s i| ≤ R) (hm : Monotone s)
    (he : ∀ i < H, ∀ j < H, |e i - e j| ≤ L*|s i - s j|) :
    variationCost (fun i => c*Real.cos (e i+θ)) H ≤ U+U*L*(2*R) := by
  have hu := (abs_nonneg _).trans hc
  apply add_le_add
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hc
  have hh (i : ℕ) (hi : i ∈ range (H-1)) :
      |c*Real.cos (e (i+1)+θ) - c*Real.cos (e i+θ)| ≤ U*L*(s (i+1)-s i) := by
    have := mem_range.mp hi
    rw [← mul_sub,abs_mul,mul_assoc]
    apply mul_le_mul hc _ (abs_nonneg _) hu
    apply (cos_change _ _).trans
    rw [add_sub_add_right_eq_sub]
    have ha := he (i+1) (by omega) i (by omega)
    rwa [abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))] at ha
  apply (sum_le_sum hh).trans
  rw [← mul_sum,sum_range_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [(abs_le.mp (hs (H-1) (by omega))).2,(abs_le.mp (hs 0 hH)).1]

def offset (b : Bool) : ℝ := if b then 0 else Real.pi/2

theorem two_cos (c x y : ℝ) :
    (∑ b : Bool, c*Real.cos (y+offset b)*Real.cos (x+ -offset b)) =
    c*Real.cos (x+y) := by
  rw [Fintype.sum_bool]
  simp only [offset,if_true,Bool.false_eq_true,if_false,neg_zero,add_zero,
    Real.cos_add_pi_div_two,← sub_eq_add_neg,Real.cos_sub_pi_div_two]
  rw [Real.cos_add x y]
  ring

end
end Liouville.Abelian
