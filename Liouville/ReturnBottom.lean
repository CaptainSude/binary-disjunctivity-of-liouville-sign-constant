import Liouville.ReturnTransport
namespace Liouville.Residues
open Fit Finset Subgrid
noncomputable section

structure Terminal (m : ℕ) (value ε C U : ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  pos : ∀ j, 0 ≤ weight j
  mass : ∑ j, weight j ≤ 1
  localNorm : Fin count → ℝ
  nonneg : ∀ j, 0 ≤ localNorm j
  power : ∑ j, weight j * localNorm j^(m+1) ≤ U^(m+1)
  response : Fin count → ℝ
  direct : ∀ j, |response j| ≤ ε/2 + C*localNorm j
  edge : |value - ∑ j, weight j * response j| ≤ ε/2

variable {m : ℕ} {value ε C U : ℝ} (A : Terminal m value ε C U)

theorem Terminal.average (hu : 0 ≤ U) :
    ∑ j, A.weight j * A.localNorm j ≤ 2*U := by
  have aux (t : ℝ) (ht : 0 < t) (hle : U ≤ t) :
      ∑ j, A.weight j * A.localNorm j ≤ 2*t := by
    have hb := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (root_error (A.nonneg j) (le_refl 0) ht m) (A.pos j)
    simp only [sub_zero,abs_of_nonneg (A.nonneg _),zero_pow (Nat.succ_ne_zero m),
      abs_of_nonneg (pow_nonneg (A.nonneg _) _),mul_add,sum_add_distrib,← mul_assoc,← sum_mul] at hb
    apply le_of_mul_le_mul_right _ (pow_pos ht m)
    have h₁ := mul_le_of_le_one_left (pow_nonneg ht.le (m+1)) A.mass
    have h₂ := A.power.trans (pow_le_pow_left₀ hu hle (m+1))
    rw [pow_succ] at h₁ h₂ hb
    linarith
  by_contra! hn
  let s := ∑ j, A.weight j * A.localNorm j
  change 2*U < s at hn
  have h := aux ((s+2*U)/4) (by linarith) (by linarith)
  change s ≤ _ at h
  linarith

include A in
theorem Terminal.bound (hu : 0 ≤ U) (he : 0 ≤ ε) (hc : 0 ≤ C) :
    |value| ≤ ε + (2*C)*U := by
  have h₁ := (abs_sub_abs_le_abs_sub _ _).trans A.edge
  have h₂ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun j _ =>
    show |A.weight j * A.response j| ≤ A.weight j * (ε/2 + C*A.localNorm j) by
      rw [abs_mul,abs_of_nonneg (A.pos j)]
      exact mul_le_mul_of_nonneg_left (A.direct j) (A.pos j))
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (A.weight _) C,← mul_sum] at h₂
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ ε/2) A.mass,
    mul_le_mul_of_nonneg_left (A.average hu) hc]

end
end Liouville.Residues
