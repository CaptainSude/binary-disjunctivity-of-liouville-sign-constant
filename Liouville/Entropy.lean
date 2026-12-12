import Liouville.Shift

namespace Liouville.Residues
open Finset
noncomputable section
variable {T : Type} [Fintype T] (X Y : ℕ) (word : ℕ → T)

open Classical in
def law (t : T) := weightedSum X Y (fun n => if word n = t then 1 else 0) / mass X Y

def entropy := ∑ t, law X Y word t * (-Real.log (law X Y word t))
def smooth (t : T) := (law X Y word t + (Fintype.card T : ℝ)⁻¹) / 2

theorem group_words (h : 0 < mass X Y) (f : T → ℝ) :
    weightedSum X Y (fun n => f (word n)) =
      mass X Y * ∑ t, law X Y word t * f t := by
  classical
  rw [Finset.mul_sum]
  simp_rw [law,← mul_assoc,mul_div_cancel₀ _ h.ne']
  unfold weightedSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (word (i+1))]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem law_total (h : 0 < mass X Y) : ∑ t, law X Y word t = 1 := by
  have he := group_words X Y word h (fun _ => 1)
  simp only [mul_one] at he
  apply mul_left_cancel₀ h.ne'
  rw [mul_one,← he]
  simp [weightedSum,mass]

omit [Fintype T] in
theorem law_nonneg (h : 0 < mass X Y) (t : T) : 0 ≤ law X Y word t := by
  unfold law weightedSum
  apply div_nonneg _ h.le
  apply sum_nonneg
  intro i _
  dsimp only
  split <;> positivity

theorem smooth_pos (h : 0 < mass X Y) (t : T) : 0 < smooth X Y word t := by
  letI : Nonempty T := ⟨t⟩
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have := law_nonneg X Y word h t
  unfold smooth
  positivity

theorem smooth_total (h : 0 < mass X Y) : ∑ t, smooth X Y word t = 1 := by
  letI : Nonempty T := ⟨word 0⟩
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold smooth
  rw [← sum_div,sum_add_distrib,law_total X Y word h,sum_const,card_univ,nsmul_eq_mul,
    mul_inv_cancel₀ hn.ne']
  norm_num

theorem smooth_cost (h : 0 < mass X Y) (B : ℕ) :
    weightedSum X Y (fun n => -Real.log (smooth X Y word (word n)) / B) ≤
      mass X Y * ((entropy X Y word + Real.log 2) / B) := by
  rw [group_words X Y word h (fun t => -Real.log (smooth X Y word t) / B)]
  apply mul_le_mul_of_nonneg_left _ h.le
  simp_rw [← mul_div_assoc,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have ht : (∑ t, law X Y word t * Real.log 2) = Real.log 2 := by
    rw [← sum_mul,law_total X Y word h,one_mul]
  unfold entropy
  conv_rhs => rhs; rw [← ht]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rcases (law_nonneg X Y word h t).eq_or_lt with hz|hp
  · simp [← hz]
  have hs : law X Y word t / 2 ≤ smooth X Y word t := by
    unfold smooth
    linarith [show 0 ≤ (Fintype.card T:ℝ)⁻¹ by positivity]
  have he := Real.log_le_log (by positivity) hs
  rw [Real.log_div hp.ne' (by norm_num)] at he
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le
end
end Liouville.Residues
