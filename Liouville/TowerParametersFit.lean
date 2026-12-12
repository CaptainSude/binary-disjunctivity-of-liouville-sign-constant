import Liouville.TowerParametersAssemble
namespace Liouville.Tower
open Schedule
noncomputable section
variable {W J d k H a B u n : ℕ}

namespace Parameters

/-- Fitting a level of size u under the linear cap Q*u ≤ W, while
retaining a prescribed quadratic lower bound. -/
theorem fit {Q E : ℕ} (hq : 0 < Q) (he : 0 < E) (hw : 4*E*Q^2 ≤ W) :
    ∃ u, u ≤ W ∧ E ≤ u ∧ E*W ≤ u^2 ∧ Q*u ≤ W := by
  let u := W / Q
  have hQ : Q ≤ W := by
    have hx : Q ≤ Q^2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ hq
    exact hx.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*E)).trans hw)
  have hp : 0 < W := hq.trans_le hQ
  have hu : 0 < u := Nat.div_pos hQ hq
  have hv : u ≤ W := Nat.div_le_self _ _
  have h₁ : W ≤ 2*Q*u := by
    have h₂ : W % Q + Q*u = W := Nat.mod_add_div W Q
    have h₃ : W % Q < Q := Nat.mod_lt W hq
    have h₄ : Q ≤ Q*u := Nat.le_mul_of_pos_right _ hu
    rw [mul_assoc]
    omega
  have h₂ : E*W ≤ u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*Q^2 by positivity)
    have ht : W^2 ≤ (2*Q*u)^2 := Nat.pow_le_pow_left h₁ _
    linarith only [Nat.mul_le_mul_right W hw,ht]
  have h₃ : E ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact h₂.trans (by rw [sq]; exact Nat.mul_le_mul_left u hv)
  exact ⟨u,hv,h₃,h₂,Nat.mul_div_le W Q⟩
end Parameters
end
end Liouville.Tower
