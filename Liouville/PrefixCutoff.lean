import Liouville.PrefixError
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

def cutoff (N : ℕ) := ⌈(Real.log N)^64⌉₊

theorem growth : Tendsto cutoff atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : 64 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem cutoff_log (hl : 2 ≤ Real.log N) (hm : 1 ≤ cutoff N) :
    Real.log (cutoff N) ≤ 65 * Real.log (Real.log N) := by
  have ht : 1 ≤ Real.log N := by linarith
  have hc : (cutoff N:ℝ) ≤ Real.log N ^ 65 := by
    have hb := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log N ^ 64)
    unfold cutoff
    apply hb.le.trans
    rw [show 65 = 64+1 by decide,pow_succ _ 64]
    nlinarith [one_le_pow₀ ht (n:=64)]
  have hh := Real.log_le_log (show 0 < (cutoff N:ℝ) by positivity) hc
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

theorem small_cost (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 2 + ε/4*(1+Real.log N) + (1+Real.log (cutoff N))^2*3 ≤ ε*Real.log N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hr := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).def
    (show 0 < ε/60000 by positivity)
  filter_upwards [hl.eventually hr,hl.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (8/ε)),growth.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with N h ht hx hm hh
  change 2 ≤ Real.log N at ht
  change 8/ε ≤ Real.log N at hx
  change 1 ≤ Real.log (Real.log N) at hh
  have hb := cutoff_log ht hm
  have hc := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (cutoff N:ℝ))
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log (cutoff N))
    (show 1+Real.log (cutoff N) ≤ 66*Real.log (Real.log N) by linarith) 2
  change ‖Real.log (Real.log N) ^ (2:ℝ)‖ ≤ ε/60000 * ‖Real.log N ^ (1:ℝ)‖ at h
  rw [Real.rpow_one,Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by linarith : 0 ≤ Real.log N)] at h
  linarith only [h,hs,(div_le_iff₀ he).mp hx,mul_le_mul_of_nonneg_left ht he.le]
end
end Liouville.Prefix
