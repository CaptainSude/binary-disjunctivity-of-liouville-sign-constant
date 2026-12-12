import Liouville.DirichletPowers
namespace Liouville.DirichletBounds
open Finset Filter Topology Spectrum Characters ArithmeticFunction Explicit
noncomputable section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

theorem saving_theta (h : PsiBound χ) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, (Real.log (2+|v|))^32 ≤ x →
      ‖thetaSum χ x v‖ ≤ 2*x*Mellin.weight v + x*x^(-(1/8:ℝ)) := by
  obtain ⟨C,hc,he⟩ := h
  have ht := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/32)).def zero_lt_one
  have hu := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)
  filter_upwards [he,ht,hu.eventually (eventually_ge_atTop (1+8*C)),eventually_ge_atTop 1]
    with x hψ hl hb hx
  intro v hv
  have hp : 0 < x := by linarith
  simp only [Real.rpow_one,one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),
    abs_of_pos (show 0 < x^((1:ℝ)/32) by positivity)] at hl
  have ht := norm_le_norm_sub_add (thetaSum χ x v) (psiSum χ x v)
  rw [norm_sub_rev] at ht
  linarith only [ht,remove_powers χ hx v,hψ v,saving hc hx hl hb hv]

end
end Liouville.DirichletBounds
