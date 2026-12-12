import Liouville.TwistZero
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

theorem below_nat (n : ℕ) : below ((n:ℝ)+1) = Mertens.primes n := by
  ext p
  rw [mem_below (by positivity),Mertens.primes,mem_filter,mem_range,and_comm]
  norm_cast

theorem Formula.pnt (h : Formula) : Mertens.PNT := by
  obtain ⟨c,d,hc,he⟩ := h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => Mertens.T n / ((n:ℝ)+1)) atTop (𝓝 1) := by
    have hz := (tendsto_rpow_neg_atTop hc).comp ht
    have hu := hz.const_add 1
    have hl := hz.const_sub 1
    rw [add_zero] at hu
    rw [sub_zero] at hl
    have hb : ∀ᶠ n : ℕ in atTop, |Mertens.T n - ((n:ℝ)+1)| ≤ ((n:ℝ)+1)*((n:ℝ)+1)^(-c) := by
      filter_upwards [ht.eventually he,ht.eventually (eventually_ge_atTop
        ((Real.log (2+|(0:ℝ)|))^d))] with n hh hn
      have hh' := at_zero (hh 0 hn)
      rw [below_nat] at hh'
      exact hh'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [hb] with n hn
      rw [le_div_iff₀ (by positivity)]
      simp only [Function.comp_apply]
      linarith only [(abs_le.mp hn).1]
    filter_upwards [hb] with n hn
    rw [div_le_iff₀ (by positivity)]
    simp only [Function.comp_apply]
    linarith only [(abs_le.mp hn).2]
  have hs := ha.mul ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1 |>.const_add 1)
  rw [add_zero,mul_one] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Mertens.T n / ((n:ℝ)+1) * (1+1/(n:ℝ)) = _
  field_simp

end
end Liouville.Explicit
