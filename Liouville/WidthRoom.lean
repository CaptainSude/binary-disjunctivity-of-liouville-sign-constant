import Liouville.WidthLogs
namespace Liouville.Interval
open Filter Residues Sliding
noncomputable section
variable {a b : ℝ}

theorem width_room (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
      ∀ z, x ≤ z → z < x^2 → Sliding.Room k (width a b i x) z := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*((k:ℝ)+1)/a))] with i hi
  have hh := (div_le_iff₀ ha).mp hi
  let C := b+2*a*i
  have hc : 0 < C := by unfold C; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).def
    (by positivity : 0 < 1/(((k:ℝ)+1)*C))
  have hg : Tendsto (width a b i) atTop atTop :=
    tendsto_atTop_mono (fun x => width_base a b i x)
      (tendsto_nat_floor_atTop.comp (radius_grows hb))
  filter_upwards [width_logs ha hb i,ht.eventually (eventually_ge_atTop 2),ht.eventually hs,
    hg.eventually (eventually_ge_atTop k),eventually_ge_atTop k] with x hw hx hs' hB hk
  intro z hz hz'
  change 2 ≤ Real.log x at hx
  have hp : 0 < Real.log x := by linarith
  have hx' := Real.log_pos (show 1 < Real.log x by linarith)
  have hn : 0 < (x:ℝ) := by
    by_contra! h
    rw [show (x:ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) x],Real.log_zero] at hx
    linarith
  have hl := Real.log_le_log hn (Nat.cast_le.mpr hz)
  have hzpos : 0 < Real.log z := hp.trans_le hl
  have hlog := Real.log_pos (show 1 < Real.log z by linarith)
  have hu := Real.log_le_log (hn.trans_le (Nat.cast_le.mpr hz)) (Nat.cast_le.mpr hz'.le)
  rw [Nat.cast_pow,Real.log_pow] at hu
  have hu' := Real.log_le_log hzpos (show Real.log z ≤ Real.log x ^ 2 by norm_num at hu; nlinarith)
  rw [Real.log_pow] at hu'
  norm_num at hu'
  have hlow : 0 < Real.log (width a b i x) :=
    lt_of_lt_of_le (mul_pos (by linarith : 0 < (i:ℝ)*a) hx') hw.1
  refine ⟨hk.trans hz,hB,?_,?_⟩
  · simp only [Function.comp_apply,Real.rpow_one,Real.norm_eq_abs,abs_of_pos hx',abs_of_pos hp] at hs'
    rw [abs_of_pos (div_pos hlow hzpos),div_le_div_iff₀ hzpos (by positivity)]
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hs'
    have hle : Real.log (width a b i x) ≤ C * Real.log (Real.log x) := hw.2
    nlinarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (k:ℝ)+1)]
  rw [abs_of_pos (div_pos hlog hlow),div_le_div_iff₀ hlow (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hh hx'.le,
    mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ (k:ℝ)+1),hw.1]

end
end Liouville.Interval
