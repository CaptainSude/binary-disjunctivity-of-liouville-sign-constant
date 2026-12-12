import Liouville.DirichletBand
namespace Liouville.DirichletBounds
open Finset Filter Topology Spectrum Characters ArithmeticFunction Explicit
noncomputable section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

open Sieve
theorem normalized {P v δ : ℝ} {Q : Finset ℕ} (hp : 2 ≤ P)
    (hq : Full Q P) (hl : P ≤ 4*Real.log P*Q.card) (hs : P^(-(1/8:ℝ)) ≤ δ/64)
    (he : ∀ x : ℝ, P ≤ x → x ≤ 2*P →
      ‖thetaSum χ x v‖ ≤ 2*x*Mellin.weight v + x*x^(-(1/8:ℝ))) :
    ‖Mellin.poly χ Q v‖ ≤ P*mass Q*(64*Mellin.weight v+δ) := by
  have h₁ : 1 < P := by linarith
  have h₂ := Real.log_pos h₁
  have h₀ : 0 < P := by linarith
  have h₃ : (Q.card:ℝ) ≤ 2*P*mass Q := by
    rw [mass,mul_sum,show (Q.card:ℝ) = ∑ _p ∈ Q, (1:ℝ) by simp]
    apply sum_le_sum
    intro p h
    obtain ⟨ha,_,hb⟩ := (hq p).mp h
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast ha.pos),one_mul]
    exact hb.le
  have h₄ : Mellin.poly χ Q v = -(∑ p ∈ Q, χ p * twist p v) := by
    rw [Mellin.poly,← sum_neg_distrib]
    apply sum_congr rfl
    intro p h
    simp [mode,wave,Liouville.sign,Liouville.omega,Nat.primeFactorsList_prime ((hq p).mp h).1]
  rw [h₄,norm_neg]
  apply (unweight χ h₁ (by norm_num : (0:ℝ)<1/8) hq he).trans
  rw [one_div,inv_mul_le_iff₀ h₂]
  have hw : 0 ≤ Mellin.weight v := by unfold Mellin.weight; positivity
  have hm := mass_nonneg Q
  have hh := hl.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ Mellin.weight v + P^(-(1/8:ℝ)) by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.log P*P*mass Q by positivity)]
end
end Liouville.DirichletBounds
