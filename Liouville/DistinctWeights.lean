import Liouville.CatalogBridge
namespace Liouville.Interval
open Finset Residues
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] {m : ℕ}

def distinctWeight (w : I → ℝ) (f : Fin m → I) := ∏ i ∈ univ.image f, w i

theorem extend_weight (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Fin m → I) :
    ∑ i, distinctWeight w (Fin.cons i f) ≤
      ((m:ℝ) + ∑ i, w i) * distinctWeight w f := by
  let s := univ.image f
  have hs : s.card ≤ m := by simpa using (card_image_le (s := univ) (f := f))
  have he (i : I) : univ.image (Fin.cons i f : Fin (m+1) → I) = insert i s := by
    ext j
    simp only [mem_image,mem_univ,true_and,mem_insert,s]
    constructor
    · rintro ⟨k,hk⟩
      cases k using Fin.cases with
      | zero => exact Or.inl (by simpa using hk.symm)
      | succ k => exact Or.inr ⟨k,by simpa using hk⟩
    rintro (rfl|⟨k,rfl⟩)
    · exact ⟨0,by simp⟩
    exact ⟨k.succ,by simp⟩
  have hp : 0 ≤ distinctWeight w f := prod_nonneg fun _ _ => hw _
  apply le_trans (b := ∑ i, ((if i ∈ s then (1:ℝ) else 0)+w i)*distinctWeight w f)
  · apply sum_le_sum
    intro i _
    unfold distinctWeight
    rw [he]
    by_cases h : i ∈ s
    · rw [insert_eq_of_mem h,if_pos h]
      exact le_mul_of_one_le_left hp (le_add_of_nonneg_right (hw i))
    rw [if_neg h,zero_add,prod_insert h]
  rw [← sum_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (by exact_mod_cast hs) le_rfl) hp

theorem distinct_total (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    ∑ f : Fin m → I, distinctWeight w f ≤ ((m:ℝ) + ∑ i, w i)^m := by
  induction m with
  | zero => simp [distinctWeight]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => I)),Fintype.sum_prod_type_right]
    apply (sum_le_sum (s := univ) (fun f _ => extend_weight w hw f)).trans
    rw [← mul_sum,Nat.cast_succ]
    have hp : 0 ≤ ∑ i, w i := sum_nonneg fun _ _ => hw _
    apply (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (m:ℝ) + ∑ i, w i)).trans
    rw [← pow_succ']
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable {x : ℕ} {a : ℝ} (s : Finset (Band a x))

def choiceCost (i : Option s) : ℝ := match i with
  | none => 1
  | some p => 1/(prime s p:ℝ)

theorem cost_nonneg (i : Option s) : 0 ≤ choiceCost s i := by
  cases i <;> simp only [choiceCost] <;> positivity

theorem assignment_total (m : ℕ) :
    ∑ f : Fin m → Option s, distinctWeight (choiceCost s) f ≤
      ((m:ℝ) + (1+bandMass a x))^m := by
  apply (distinct_total _ (cost_nonneg s) m).trans
  apply pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => cost_nonneg s i))
  rw [Fintype.sum_option]
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  apply (sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) (fun i => 1/(i.val:ℝ))).symm.le.trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => by positivity)

end
end Liouville.Interval
