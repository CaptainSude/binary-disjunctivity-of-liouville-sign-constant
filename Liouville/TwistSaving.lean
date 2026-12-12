import Liouville.TwistPsi
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

theorem log_control {x v : ℝ} (hv : (Real.log (2+|v|))^32 ≤ x) :
    Real.log (2+|v|) ≤ x^((1:ℝ)/32) := by
  have hp := Real.log_nonneg (show 1 ≤ 2+|v| by linarith [abs_nonneg v])
  have he := Real.rpow_le_rpow (pow_nonneg hp 32) hv (by norm_num : (0:ℝ) ≤ 1/32)
  rw [show (1:ℝ)/32 = (↑(32:ℕ):ℝ)⁻¹ by norm_num,Real.pow_rpow_inv_natCast hp (by decide)] at he
  simpa only [one_div,Nat.cast_ofNat] using he

theorem saving {C x v : ℝ} (hc : 0 < C) (hx : 1 ≤ x)
    (hl : Real.log x ≤ x^((1:ℝ)/32)) (hb : 1+8*C ≤ x^((1:ℝ)/32))
    (hv : (Real.log (2+|v|))^32 ≤ x) :
    Real.sqrt x * Real.log x + C*x^((3:ℝ)/4)*(Real.log (x*(2+|v|)))^3 ≤ x*x^(-(1/8:ℝ)) := by
  have hp : 0 < x := by linarith
  have he : Real.log (x*(2+|v|)) ≤ 2*x^((1:ℝ)/32) := by
    rw [Real.log_mul hp.ne' (by positivity)]
    linarith [log_control hv]
  have hn : 0 ≤ Real.log (x*(2+|v|)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hx (by linarith [abs_nonneg v]))
  have h₁ : Real.sqrt x * Real.log x ≤ x^((27:ℝ)/32) := by
    apply (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg x)).trans
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h₂ : C*x^((3:ℝ)/4)*(2*x^((1:ℝ)/32))^3 = 8*C*x^((27:ℝ)/32) := by
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    calc
      _ = 8*C*(x^((3:ℝ)/4)*x^((1:ℝ)/32*↑(3:ℕ))) := by ring
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 3)
    (by positivity : 0 ≤ C*x^((3:ℝ)/4))
  rw [h₂] at h₃
  have h₄ : x^((1:ℝ)/32) * x^((27:ℝ)/32) = x*x^(-(1/8:ℝ)) := by
    rw [← Real.rpow_add hp] 
    rw [show (1:ℝ)/32+27/32 = 1+ -(1/8:ℝ) by norm_num,Real.rpow_add hp,Real.rpow_one]
  rw [← h₄]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^((27:ℝ)/32))]

theorem PsiEstimate.formula (h : PsiEstimate) : Formula := by
  obtain ⟨C,hc,he⟩ := h
  have ht := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/32)).def zero_lt_one
  have hu := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)
  refine ⟨1/8,32,by norm_num,?_⟩
  filter_upwards [he,ht,hu.eventually (eventually_ge_atTop (1+8*C)),eventually_ge_atTop 1]
    with x hψ hl hb hx
  intro v hv
  have hp : 0 < x := by linarith
  simp only [Real.rpow_one,one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),
    abs_of_pos (show 0 < x^((1:ℝ)/32) by positivity)] at hl
  apply (norm_sub_le_norm_sub_add_norm_sub _ (psi x v) _).trans
  rw [norm_sub_rev (theta x v)]
  exact (add_le_add (remove_powers hx v) (hψ v)).trans (saving hc hx hl hb hv)

end
end Liouville.Explicit
