import Liouville.ReturnCatalog
namespace Liouville.Residues
open Finset
noncomputable section

theorem log_weight (i : ℕ) :
    1/((i:ℝ)+1) ≤ 2*(Real.log ((i:ℝ)+1+1)-Real.log ((i:ℝ)+1)) := by
  let a := (i:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have hp : 0 < a := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < a/(a+1))
  rw [Real.log_div hp.ne' (by positivity)] at h
  have he : 1/a ≤ 2*(1-a/(a+1)) := by
    field_simp
    linarith
  change 1/a ≤ 2*(Real.log (a+1)-Real.log a)
  linarith

theorem prefix_log {p : ℕ} (hp : 0 < p) (y : ℕ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |weightedSum 0 y f - weightedSum 0 (y/p) f| ≤ 2*Real.log p := by
  unfold weightedSum
  rw [← sum_Ico_consecutive _ (Nat.zero_le (y/p)) (Nat.div_le_self y p),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  let g := fun i : ℕ => Real.log ((i:ℝ)+1)
  have ht (i : ℕ) : |1/((i:ℝ)+1)*f (i+1)| ≤ 2*(g (i+1)-g i) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((i:ℝ)+1))]
    apply (mul_le_of_le_one_right (by positivity) (hf _)).trans
    simpa only [g,Nat.cast_add,Nat.cast_one] using log_weight i
  apply (sum_le_sum (fun i _ => ht i)).trans
  rw [← mul_sum,sum_Ico_sub g (Nat.div_le_self y p)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold g
  rw [← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast Nat.lt_mul_div_succ y hp

theorem lift_log {x p : ℕ} (hx : 2 ≤ x) (hp : 0 < p)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |(p:ℝ)*meanOn x (liftDiv p f) - meanOn x f| ≤ 4*Real.log p / mass x (x^2) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have h : x ≤ x^2 := by nlinarith
  rw [meanOn,meanOn,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hm,
    prefix_split h,prefix_split h,mul_sub,prefix_div hp,prefix_div hp]
  apply div_le_div_of_nonneg_right _ hm.le
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (prefix_log hp x hf)).1,
    (abs_le.mp (prefix_log hp x hf)).2,(abs_le.mp (prefix_log hp (x^2) hf)).1,
    (abs_le.mp (prefix_log hp (x^2) hf)).2])

end
end Liouville.Residues
