import Liouville.SlicePair
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

def liftDiv (p : ℕ) (f : ℕ → ℝ) (n : ℕ) := if p ∣ n then f (n/p) else 0

theorem prefix_div {p : ℕ} (hp : 0 < p) (y : ℕ) (f : ℕ → ℝ) :
    (p:ℝ)*weightedSum 0 y (liftDiv p f) = weightedSum 0 (y/p) f := by
  unfold weightedSum liftDiv
  simp only [Nat.Ico_zero_eq_range,mul_ite,mul_zero,← sum_filter,mul_sum]
  symm
  apply sum_bij (fun m _ => p*(m+1)-1)
  · intro m hm
    have ht := (Nat.le_div_iff_mul_le hp).mp (mem_range.mp hm : m+1 ≤ y/p)
    rw [Nat.mul_comm] at ht
    change p*(m+1) ≤ y at ht
    have h : 0 < p*(m+1) := by positivity
    rw [mem_filter,mem_range,Nat.sub_add_cancel h]
    exact ⟨by omega,dvd_mul_right _ _⟩
  · intro m _ n _ eq
    have h1 : 0 < p*(m+1) := by positivity
    have h2 : 0 < p*(n+1) := by positivity
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp (by omega : p*(m+1)=p*(n+1)))
  · intro i hi
    obtain ⟨hi,⟨m,hm⟩⟩ := mem_filter.mp hi
    have h0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < p*m by omega)
    refine ⟨m-1,?_,by rw [Nat.sub_add_cancel h0]; omega⟩
    apply mem_range.mpr
    rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,Nat.sub_add_cancel h0,Nat.le_div_iff_mul_le hp,Nat.mul_comm,← hm]
    exact mem_range.mp hi
  · intro m _
    have h : 0 < p*(m+1) := by positivity
    have he : ((p*(m+1)-1:ℕ):ℝ)+1 = (p:ℝ)*(m+1) := by
      exact_mod_cast Nat.sub_add_cancel h
    rw [he,Nat.sub_add_cancel h,Nat.mul_div_cancel_left _ hp]
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
    field_simp

theorem prefix_tail {p : ℕ} (hp : 0 < p) (y : ℕ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |weightedSum 0 y f - weightedSum 0 (y/p) f| ≤ p := by
  unfold weightedSum
  rw [← sum_Ico_consecutive _ (Nat.zero_le (y/p)) (Nat.div_le_self y p),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i : ℕ) (hi : i ∈ Ico (y/p) y) :
      |1/((i:ℝ)+1)*f (i+1)| ≤ (p:ℝ)/(y+1) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((i:ℝ)+1))]
    apply (mul_le_of_le_one_right (by positivity) (hf _)).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (Nat.lt_mul_div_succ y hp).trans_le
      (Nat.mul_le_mul_left p (Nat.succ_le_succ (mem_Ico.mp hi).1))
  apply (sum_le_sum hh).trans
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((Nat.sub_le y (y/p)).trans (Nat.le_succ y))) (by positivity)

theorem prefix_split {x y : ℕ} (h : x ≤ y) (f : ℕ → ℝ) :
    weightedSum x y f = weightedSum 0 y f - weightedSum 0 x f := by
  unfold weightedSum
  rw [← sum_Ico_consecutive _ (Nat.zero_le x) h,add_sub_cancel_left]

theorem lift_error {x p : ℕ} (hx : 2 ≤ x) (hp : 0 < p)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |(p:ℝ)*meanOn x (liftDiv p f) - meanOn x f| ≤ 2*p / mass x (x^2) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have h : x ≤ x^2 := by nlinarith
  rw [meanOn,meanOn,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hm,
    prefix_split h,prefix_split h,mul_sub,prefix_div hp,prefix_div hp]
  apply div_le_div_of_nonneg_right _ hm.le
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (prefix_tail hp x hf)).1,
    (abs_le.mp (prefix_tail hp x hf)).2,(abs_le.mp (prefix_tail hp (x^2) hf)).1,
    (abs_le.mp (prefix_tail hp (x^2) hf)).2])

end
end Liouville.Residues
