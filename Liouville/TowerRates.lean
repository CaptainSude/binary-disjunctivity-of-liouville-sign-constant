import Liouville.TowerRatesBase
namespace Liouville.Tower
open Schedule
noncomputable section
variable {K τ : ℝ} {d k T c a D A : ℕ}

/-- Linear cost in the number of lifts. We use a = cT and
ξ = 1/(4T), with a separate denominator DT for β. -/
theorem rates (hk : 0 < K) (ht : 0 < τ) (d k : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ T : ℕ, 0 < T →
      ∃ (a : ℕ) (ξ β : ℝ), Rates K τ d k T c a ξ β := by
  obtain ⟨D,c,hD,hd,h₁,h₂,h₃,h₄⟩ := choose_coefficients hk ht d k
  have hc : 0 < c := hD.trans_le hd
  refine ⟨c,hc,?_⟩
  intro T hT
  have hq : 0 < (D:ℝ)*T := by positivity
  have hw : 0 < (c:ℝ)*T := by positivity
  have hv : 0 < 4*(T:ℝ) := by positivity
  have hl : (D:ℝ)*T ≤ (c:ℝ)*T :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)
  refine ⟨c*T,1/(4*(T:ℝ)),1/((D:ℝ)*T),by positivity,by positivity,by positivity,
    ?_,?_,?_,?_,le_rfl,one_div_le_one_div_of_le hq hl,?_⟩
  · rw [← mul_div_assoc, mul_one,div_self hv.ne']
  · rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div,one_mul]
    apply (div_le_div_iff₀ hq hv).mpr
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg T)]
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hq).mpr
    have h : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith only [h₂,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)]
  · rw [Nat.cast_mul,← mul_div_assoc,mul_one]
    apply (le_div_iff₀ hq).mpr
    linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg T)]
  intro ρ Y W hy hw' hr
  have hh : 1/((c:ℝ)*T) ≤ τ^2/(32*K)*(1/((D:ℝ)*T)) := by
    rw [div_mul_div_comm,mul_one]
    apply (div_le_div_iff₀ hw (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg T)]
  apply hr.trans
  rw [div_eq_mul_one_div, mul_comm (Y*W), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hy) hw'
end
end Liouville.Tower
