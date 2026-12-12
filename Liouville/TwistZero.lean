import Liouville.TwistBand
namespace Liouville.Explicit
open Finset Filter Topology Spectrum
noncomputable section

theorem at_zero {x c : ℝ} (h : ‖theta x 0 - main x 0‖ ≤ x*x^(-c)) :
    |(∑ p ∈ below x, Real.log p)-x| ≤ x*x^(-c) := by
  have he : theta x 0 - main x 0 = (((∑ p ∈ below x, Real.log p)-x : ℝ) : ℂ) := by
    simp [theta,main,term,twist,Complex.real_smul]
  rwa [he,Complex.norm_real,Real.norm_eq_abs] at h

theorem lower_card {P c : ℝ} {Q : Finset ℕ} (hp : 2 ≤ P) (hc : 0 < c) (hq : Full Q P)
    (hs : P^(-c) ≤ 1/6)
    (he : ∀ x : ℝ, P ≤ x → x ≤ 2*P → ‖theta x 0 - main x 0‖ ≤ x*x^(-c)) :
    P ≤ 4*Real.log P*Q.card := by
  have h₀ : 0 < P := by linarith
  have hu : P ≤ 2*P := by linarith
  have h₁ := (abs_le.mp (at_zero (he P le_rfl hu))).2
  have h₂ := (abs_le.mp (at_zero (he _ hu le_rfl))).1
  have hd := (Real.rpow_le_rpow_of_nonpos h₀ hu (neg_nonpos.mpr hc.le)).trans hs
  have hw : ∑ p ∈ Q, Real.log p =
      (∑ p ∈ below (2*P), Real.log p) - ∑ p ∈ below P, Real.log p := by
    have h (p : ℕ) : term 0 p = ((Real.log p : ℝ) : ℂ) := by simp [term,twist,Complex.real_smul]
    simpa only [theta,h,Complex.re_sum,Complex.sub_re,Complex.ofReal_re] using
      congrArg Complex.re (full_sum (v := 0) h₀ hq)
  have hb : ∑ p ∈ Q, Real.log p ≤ ∑ _p ∈ Q, 2*Real.log P := by
    apply sum_le_sum
    intro p h
    obtain ⟨_,ha,hb⟩ := (hq p).mp h
    have hl := Real.log_le_log (h₀.trans_le ha) hb.le
    rw [Real.log_mul (by norm_num) h₀.ne'] at hl
    linarith [Real.log_le_log (by norm_num) hp]
  rw [sum_const,nsmul_eq_mul] at hb
  linarith only [hw,hb,h₁,h₂,mul_le_mul_of_nonneg_left hd h₀.le,
    mul_le_mul_of_nonneg_left hs h₀.le]

theorem estimate {P c v : ℝ} {Q : Finset ℕ} (hp : 2 ≤ P) (hc : 0 < c)
    (hq : Full Q P) (hl : P ≤ 4*Real.log P*Q.card)
    (he : ∀ x : ℝ, P ≤ x → x ≤ 2*P → ‖theta x v - main x v‖ ≤ x*x^(-c)) :
    ‖∑ p ∈ Q, twist p v‖ / (Q.card:ℝ) ≤ 32*(1/(1+|v|)+P^(-c)) := by
  have h₁ : 1 < P := by linarith
  have h₂ := Real.log_pos h₁
  have hn : 0 < (Q.card:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos h₂.le h]
  rw [div_le_iff₀ hn]
  apply (unweight h₁ hc hq he).trans
  rw [one_div,inv_mul_le_iff₀ h₂]
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/(1+|v|)+P^(-c))]

end
end Liouville.Explicit
