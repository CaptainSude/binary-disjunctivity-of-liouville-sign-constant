import Liouville.SpectrumRanges
namespace Liouville.Spectrum
open Sliding Filter Topology Sieve Finset
noncomputable section

theorem log_room (A : Scales) {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ i in atTop, Real.log (A.X i)^d ≤ (A.H i:ℝ)^a := by
  have hl := A.lower.const_mul (d:ℝ)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds ha),A.large.eventually (eventually_gt_atTop 1),
    A.long.eventually (eventually_gt_atTop 1)] with i hi hx hh
  have hp : (1:ℝ) < A.H i := by exact_mod_cast hh
  have hq := Real.log_pos (show (1:ℝ) < A.X i by exact_mod_cast hx)
  have hp' : (0:ℝ) < A.H i := by linarith
  rw [← mul_div_assoc,div_lt_iff₀ (Real.log_pos hp)] at hi
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp']
  exact hi.le

theorem growth {A : Scales} {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop) {a : ℝ}
    (ha : 0 < a) {Y P : ℕ → ℝ} {Q : ℕ → Finset ℕ}
    (hy : ∀ᶠ i in atTop, 1 ≤ Y i ∧ Y i ≤ A.X (φ i))
    (hp : ∀ᶠ i in atTop, (A.H (φ i):ℝ)^a < 2*P i)
    (hq : ∀ᶠ i in atTop, ∀ p : ℕ, p ∈ Q i ↔ Nat.Prime p ∧ P i ≤ p ∧ (p:ℝ) < 2*P i) :
    Bands Y P Q := by
  have h := (tendsto_rpow_atTop (half_pos ha)).comp
    (tendsto_natCast_atTop_atTop.comp (A.long.comp ht))
  have he : ∀ᶠ i in atTop, (A.H (φ i):ℝ)^(a/2) ≤ P i := by
    filter_upwards [h.eventually (eventually_ge_atTop 2),hp,
      (A.long.comp ht).eventually (eventually_gt_atTop 0)] with i hi hb hh
    change 2 ≤ (A.H (φ i):ℝ)^(a/2) at hi
    have hh' : (0:ℝ) < A.H (φ i) := by exact_mod_cast (show 0 < A.H (φ i) from hh)
    rw [← add_halves a,Real.rpow_add hh'] at hb
    nlinarith
  refine ⟨tendsto_atTop_mono' atTop he h,fun d => ?_,hq⟩
  filter_upwards [he,hy,ht.eventually (log_room A (half_pos ha) d)] with i hi hb hh
  exact (pow_le_pow_left₀ (Real.log_nonneg hb.1)
    (Real.log_le_log (by linarith [hb.1]) hb.2) d).trans (hh.trans hi)
end
end Liouville.Spectrum
