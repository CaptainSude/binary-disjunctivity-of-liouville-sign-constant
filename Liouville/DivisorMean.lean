import Liouville.MomentApprox
namespace Liouville.Residues
open Finset
noncomputable section

theorem prefix_control {x : ℕ} (hx : 2 ≤ x) :
    mass 0 x ≤ 1 + 2*mass x (x^2) := by
  have h (k : ℕ) : mass 0 (k+1) ≤ 1 + 2*mass x (x*(k+1)) := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      have lo : x ≤ x*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
      have hi : x*(k+1) ≤ x*(k+2) := by gcongr; omega
      have hl : 1/((k:ℝ)+1+1) ≤ mass (x*(k+1)) (x*(k+2)) := by
        calc
          _ = ∑ _ ∈ Ico (x*(k+1)) (x*(k+2)), 1/((x:ℝ)*(k+1+1)) := by
            rw [sum_const,Nat.card_Ico,show x*(k+2)-x*(k+1)=x by
              rw [Nat.mul_succ x (k+1),Nat.add_sub_cancel_left],nsmul_eq_mul]
            have hp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
            field_simp
          _ ≤ _ := by
            apply sum_le_sum
            intro i hi
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast (mem_Ico.mp hi).2
      unfold mass at *
      rw [← sum_Ico_consecutive _ lo hi,Nat.Ico_zero_eq_range,sum_range_succ,Nat.cast_succ]
      rw [Nat.Ico_zero_eq_range] at ih
      linarith [show (0:ℝ) ≤ 1/(k+1+1:ℝ) by positivity]
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ x),sq] using h (x-1)

theorem divisor_mean {x d : ℕ} (hx : 2 ≤ x) (hd : 0 < d) :
    meanOn x (liftDiv d (fun _ => 1)) ≤ 5*(1/(d:ℝ)) := by
  have hm := harm_lower hx
  have h : x ≤ x^2 := by nlinarith
  have h₁ : weightedSum 0 (x^2/d) (fun _ => 1) ≤ mass 0 (x^2) := by
    simp only [weightedSum,mul_one,mass]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.div_le_self _ _))
      (fun _ _ _ => by positivity)
  have h₂ : 0 ≤ weightedSum 0 (x/d) (fun _ => 1) := sum_nonneg fun _ _ => by positivity
  have h₃ : mass 0 (x^2) = mass 0 x + mass x (x^2) :=
    (sum_Ico_consecutive _ (Nat.zero_le x) h).symm
  rw [← mul_div_assoc,mul_one,le_div_iff₀' (by positivity),meanOn,← mul_div_assoc,
    div_le_iff₀ (by linarith),prefix_split h,mul_sub,prefix_div hd,prefix_div hd]
  linarith [prefix_control hx]

end
end Liouville.Residues
