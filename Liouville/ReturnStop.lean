import Liouville.ReturnRoute
namespace Liouville.Interval
open Fit Residues Filter
noncomputable section
variable {a b : ℝ} {x i : ℕ}

def stopAt (a : ℝ) (i x : ℕ) := positiveLen (2*a) x ^ (2*i)
def returnWidth (a b : ℝ) (i x : ℕ) := width a b (2*i+5) x

theorem stop_pos (a : ℝ) (i x : ℕ) : 0 < stopAt a i x :=
  pow_pos (len_pos _ _) _

theorem stop_length (a : ℝ) (i x : ℕ) :
    stopAt a i x ≤ positiveLen (2*a) x ^ (2*(i+1)) :=
  Nat.pow_le_pow_right (len_pos _ _) (by omega)

theorem stop_prime (ha : 0 < a) (hx : 1 ≤ Real.log x) (p : Band a x) :
    positiveLen (2*a) x ≤ p.val := by
  have h := fits_prime ha hx 1 0 p
  simp only [width,Nat.zero_add,pow_zero,pow_one,mul_one] at h
  rw [mul_comm p.val] at h
  exact Nat.le_of_mul_le_mul_left h (len_pos _ _)

theorem cap_fifth (ha : 0 < a) :
    ∀ᶠ x : ℕ in atTop, strideCap a x ≤ positiveLen (2*a) x ^ 5 := by
  filter_upwards [(radius_grows ha).eventually (eventually_ge_atTop 8),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with x hr hx
  change 1 ≤ Real.log x at hx
  have he : radius (2*a) x = radius a x ^ 2 := by
    unfold radius
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log x)]
    norm_num [mul_comm]
  have hq : radius a x ^ 2 ≤ 2*(positiveLen (2*a) x:ℝ) := by
    rw [← he]
    have hn : (⌊radius (2*a) x⌋₊:ℝ) ≤ positiveLen (2*a) x :=
      Nat.cast_le.mpr (le_max_right _ _)
    have hp : (1:ℝ) ≤ positiveLen (2*a) x := by exact_mod_cast len_pos (2*a) x
    linarith [Nat.lt_floor_add_one (radius (2*a) x)]
  have hh : (16:ℝ) ≤ positiveLen (2*a) x := by nlinarith
  apply max_le (Nat.one_le_pow _ _ (len_pos _ _))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  apply (Nat.floor_le (by positivity : 0 ≤ radius a x ^ 8)).trans
  rw [show 8 = 2*4 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) hq 4).trans
  rw [mul_pow,pow_succ _ 4]
  nlinarith only [mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (positiveLen (2*a) x:ℝ)^4)]

theorem stop_width (a b : ℝ) (i x : ℕ) :
    returnWidth a b i x = stopAt a i x * width a b 5 x := by
  unfold returnWidth stopAt width
  rw [pow_add]
  ring

theorem terminal_range (hc : strideCap a x ≤ positiveLen (2*a) x ^ 5)
    {s : ℕ} (hs : stopAt a i x ≤ s) (ht : s ≤ stopAt a i x * strideCap a x) :
    s * positiveLen b x ≤ returnWidth a b i x ∧
    returnWidth a b i x ≤ s * width a b 5 x := by
  rw [stop_width]
  refine ⟨?_,Nat.mul_le_mul_right _ hs⟩
  apply (Nat.mul_le_mul_right _ (ht.trans (Nat.mul_le_mul_left _ hc))).trans_eq
  unfold width
  ring

end
end Liouville.Interval
