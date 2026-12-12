import Liouville.ReturnScale
namespace Liouville.Sliding
open Residues Finset
noncomputable section
variable {x y : ℕ} {e : ℝ} {F : ℕ → ℝ}

def Dyadic (x : ℕ) (F : ℕ → ℝ) (e : ℝ) :=
  ∀ z, x ≤ z → z < x^2 → ∑ i ∈ Ico z (z+z), F (i+1) ≤ z*e

theorem segment (h : Dyadic x F e) (hp : ∀ i, 0 ≤ F i)
    {z : ℕ} (hz : x ≤ z) (hz' : z < x^2) (h0 : 0 < z) (hy : y ≤ z+z) :
    weightedSum z y F ≤ e := by
  have hpos : 0 < (z:ℝ) := by positivity
  unfold weightedSum
  calc
    _ ≤ ∑ i ∈ Ico z y, 1/(z:ℝ)*F (i+1) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos
        (by exact_mod_cast (mem_Ico.mp hi).1.trans (Nat.le_succ i))) (hp _)
    _ ≤ ∑ i ∈ Ico z (z+z), 1/(z:ℝ)*F (i+1) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hy⟩
      exact fun i _ _ => mul_nonneg (by positivity) (hp _)
    _ ≤ e := by
      rw [← mul_sum,one_div,inv_mul_le_iff₀ hpos]
      exact h _ hz hz'

theorem dyadic_mean (hx : 2 ≤ x) (he : 0 ≤ e) (hp : ∀ i, 0 ≤ F i)
    (h : Dyadic x F e) : meanOn x F ≤ 4*e := by
  have aux (n z : ℕ) (hz : x ≤ z) (hz' : z < x^2) (hn : x^2 ≤ z+n) :
      weightedSum z (x^2) F ≤ 2*e*mass z (x^2)+e := by
    induction n generalizing z with
    | zero => omega
    | succ n ih =>
      by_cases ht : x^2 ≤ z+z
      · exact (segment h hp hz hz' (by omega) ht).trans
          (le_add_of_nonneg_left (mul_nonneg (by positivity)
            (sum_nonneg fun _ _ => by positivity)))
      have hl : 1/2 ≤ mass z (z+z) := by
        have h0 : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
        calc
          (1:ℝ)/2 = ∑ _ ∈ Ico z (z+z), 1/((z:ℝ)+z) := by
            rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,← mul_div_assoc]
            apply (eq_div_iff (by positivity)).mpr
            ring
          _ ≤ _ := by
            apply sum_le_sum
            intro i hi
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast (mem_Ico.mp hi).2
      have h₁ := segment h hp hz hz' (by omega) (le_refl (z+z))
      have h₂ := ih (z+z) (by omega) (by omega) (by omega)
      unfold weightedSum mass at *
      rw [← sum_Ico_consecutive _ (show z ≤ z+z by omega) (show z+z ≤ x^2 by omega),
        ← sum_Ico_consecutive _ (show z ≤ z+z by omega) (show z+z ≤ x^2 by omega)]
      nlinarith
  have hl := harm_lower hx
  apply (div_le_iff₀ (show 0 < mass x (x^2) by linarith)).mpr
  nlinarith [aux (x^2) x le_rfl (by nlinarith) (by omega)]

end
end Liouville.Sliding
