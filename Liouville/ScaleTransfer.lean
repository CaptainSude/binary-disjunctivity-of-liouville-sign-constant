import Liouville.TwistMean
namespace Liouville.Sliding
open Filter Topology
noncomputable section

theorem log_square {u v : ℕ} (hu : 0 < u) (_hv : 0 < v) (h : u ≤ v^2) :
    Real.log u ≤ 2*Real.log v := by
  have hl := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hu)
    (show (u:ℝ) ≤ (v:ℝ)^2 by exact_mod_cast h)
  simpa [Real.log_pow] using hl

theorem ratio_scale {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (hac : a ≤ 2*c) (hdb : d ≤ 2*b) : a/b ≤ 4*(c/d) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hb hd]
  have hc : 0 ≤ c := by linarith
  calc
    _ ≤ (2*c)*(2*b) := by gcongr
    _ = _ := by ring

def Scales.transfer (A : Scales) (Y B : ℕ → ℕ)
    (hy : Tendsto Y atTop atTop) (hb : Tendsto B atTop atTop)
    (h : ∀ᶠ n in atTop, A.X n ≤ Y n ^ 2 ∧ Y n ≤ A.X n ^ 2 ∧
      A.H n ≤ B n ^ 2 ∧ B n ≤ A.H n ^ 2) : Scales := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : ∀ᶠ n in atTop, 2 ≤ Real.log (A.X n) ∧ 2 ≤ Real.log (Y n) ∧
      2 ≤ Real.log (A.H n) ∧ 2 ≤ Real.log (B n) :=
    ((hl.comp A.large).eventually (eventually_ge_atTop 2)).and
      (((hl.comp hy).eventually (eventually_ge_atTop 2)).and
      (((hl.comp A.long).eventually (eventually_ge_atTop 2)).and
      ((hl.comp hb).eventually (eventually_ge_atTop 2))))
  have hp := (A.large.eventually (eventually_gt_atTop 0)).and
    ((hy.eventually (eventually_gt_atTop 0)).and ((A.long.eventually (eventually_gt_atTop 0)).and
      (hb.eventually (eventually_gt_atTop 0))))
  refine ⟨Y,B,hy,hb,?_,?_⟩
  · have hu := A.short.const_mul 4
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [ht] with n hn
      exact div_nonneg (by linarith [hn.2.2.2]) (by linarith [hn.2.1])
    filter_upwards [ht,h,hp] with n hn he hm
    exact ratio_scale (by linarith [hn.2.2.2]) (by linarith [hn.2.1]) (by linarith [hn.1])
      (log_square hm.2.2.2 hm.2.2.1 he.2.2.2) (log_square hm.1 hm.2.1 he.1)
  have hu := A.lower.const_mul 4
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht] with n hn
    exact div_nonneg (Real.log_nonneg (by linarith [hn.2.1])) (by linarith [hn.2.2.2])
  filter_upwards [ht,h,hp] with n hn he hm
  apply ratio_scale (Real.log_nonneg (by linarith [hn.2.1])) (by linarith [hn.2.2.2])
    (by linarith [hn.2.2.1]) _ (log_square hm.2.2.1 hm.2.2.2 he.2.2.1)
  have hu' : Real.log (Y n) ≤ Real.log (A.X n)^2 := by
    nlinarith [hn.1,log_square hm.2.1 hm.1 he.2.1]
  simpa [Real.log_pow] using Real.log_le_log (by linarith [hn.2.1]) hu'

theorem divide_scale {H k : ℕ} (hk : 0 < k) (hh : 2*k ≤ H/k) : H ≤ (H/k)^2 := by
  have hu := Nat.lt_mul_div_succ H hk
  have hm : H/k+1 ≤ 2*(H/k) := by omega
  calc
    _ ≤ _ := hu.le
    _ ≤ k*(2*(H/k)) := Nat.mul_le_mul_left _ hm
    _ = 2*k*(H/k) := by ring
    _ ≤ _ := by rw [sq]; gcongr

def Scales.dyad (A : Scales) {k r : ℕ} (hk : 0 < k) (hr : 0 < r) : Scales := by
  have hy : Tendsto (fun n => r*A.X n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hr) A.large
  have hb : Tendsto (fun n => A.H n/k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (A.long.eventually (eventually_ge_atTop (b*k))).mono fun _ h =>
      (Nat.le_div_iff_mul_le hk).mpr h
  apply A.transfer _ _ hy hb
  filter_upwards [A.large.eventually (eventually_ge_atTop r),
    hb.eventually (eventually_ge_atTop (2*k))] with n hx hh
  exact ⟨(Nat.le_mul_of_pos_left _ hr).trans (Nat.le_self_pow (by decide) _),
    by rw [sq]; exact Nat.mul_le_mul_right _ hx,divide_scale hk hh,
    (Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) _)⟩

end
end Liouville.Sliding
