import Liouville.CoeffCoreApprox

namespace Liouville.Coeff

theorem log_bound {Y u n : ℕ} (h : u ≤ Y^n) :
    Nat.log 2 u ≤ n*(Nat.log 2 Y + 1) := by
  have h' := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y).le n
  rw [← pow_mul] at h'
  have hg := Nat.log_mono_right (b := 2) (h.trans h')
  rwa [Nat.log_pow (by decide : 1 < 2),Nat.mul_comm] at hg

/-- Use the least walk length for which the product bound reaches Y². -/
theorem params {P₀ Y : ℕ} (hp : 2 ≤ P₀) (hpy : P₀ ≤ Y) (hy : 3 ≤ Y) (j : ℕ) :
    ∃ k : ℕ, Y^2 ≤ P₀^k ∧ P₀^k ≤ Y^3 ∧ k ≤ Y^3 ∧
      (P₀^k)^(2*j)*2 ≤ Y^(6*j+1) ∧
      Nat.log 2 ((P₀^k)^2) ≤ 6*(Nat.log 2 Y+1) ∧
      Nat.log 2 ((P₀^k)^(2*j)*2) ≤ (6*j+1)*(Nat.log 2 Y+1) ∧
      Nat.log 2 (P₀^k) ≤ 3*(Nat.log 2 Y+1) := by
  let k := Nat.clog P₀ (Y^2)
  have hY : 1 < Y^2 := by nlinarith
  have hk : 0 < k := Nat.clog_pos hp hY
  have h₁ : Y^2 ≤ P₀^k := Nat.le_pow_clog hp _
  have h₂ : P₀^k ≤ Y^3 := calc
    _ = P₀^(k-1)*P₀ := by rw [← pow_succ,Nat.sub_add_cancel hk]
    _ ≤ Y^2*Y := Nat.mul_le_mul (Nat.pow_pred_clog_lt_self hp hY).le hpy
    _ = _ := (pow_succ Y 2).symm
  have h₃ : (P₀^k)^(2*j)*2 ≤ Y^(6*j+1) := calc
    _ ≤ (Y^3)^(2*j)*Y := Nat.mul_le_mul (Nat.pow_le_pow_left h₂ _) (by omega)
    _ = _ := by rw [← pow_mul,← Nat.mul_assoc,pow_succ Y (6*j)]
  have h₄ : (P₀^k)^2 ≤ Y^6 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left h₂ 2
  exact ⟨k,h₁,h₂,(Nat.lt_pow_self hp).le.trans h₂,h₃,
    log_bound h₄,log_bound h₃,log_bound h₂⟩

theorem count {P₀ Y t k a : ℕ} (hy : 3 ≤ Y) (hl : Y^2 ≤ P₀^k) (ha : a ≤ 2*Y)
    (ht : (Nat.log 2 (P₀^k))^2*P₀ ≤ t) :
    (Nat.log 2 (P₀^k))^(2*k)*a < t^k := by
  have hu : a < P₀^k := lt_of_lt_of_le (by nlinarith : a < Y^2) hl
  have hp : 1 ≤ Nat.log 2 (P₀^k) :=
    Nat.le_log_of_pow_le (by decide) ((by nlinarith : 2^1 ≤ Y^2).trans hl)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left ht k)
  rw [mul_pow,← pow_mul]
  exact Nat.mul_lt_mul_of_pos_left hu (pow_pos hp _)

end Liouville.Coeff
