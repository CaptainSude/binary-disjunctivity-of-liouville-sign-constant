import Liouville.LiftMoment
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
variable {a : ℝ} {x : ℕ}

def groupMass (s : Finset (Band a x)) := ∑ i ∈ s, 1/(i.val:ℝ)

def groupSum (s : Finset (Band a x)) (g : ℕ → ℝ) (t : ℕ) :=
  ∑ i ∈ s, liftDiv i.val g t

theorem group_expansion (s : Finset (Band a x)) (g : ℕ → ℝ) :
    meanOn x (fun t => (groupSum s g t)^2) =
      (∑ i ∈ s, meanOn x (liftDiv i.val (fun m => g m ^ 2))) +
      ∑ i ∈ s, ∑ l ∈ s.erase i, meanOn x (twoLift a x g i l) := by
  have he (t : ℕ) : (groupSum s g t)^2 =
      (∑ i ∈ s, liftDiv i.val (fun m => g m ^ 2) t) +
      ∑ i ∈ s, ∑ l ∈ s.erase i, twoLift a x g i l t := by
    unfold groupSum
    rw [sq,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum,← add_sum_erase _ _ hi]
    congr 1
    unfold liftDiv
    split <;> simp [sq]
  simp_rw [he,mean_add,mean_finset]

theorem group_pair_le (hx : 2 ≤ x) {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1)
    {i l : Band a x} (hil : i ≠ l) :
    meanOn x (twoLift a x g i l) ≤ 1/(i.val:ℝ) * (1/(l.val:ℝ)) *
      (1+4*((radius a x)^8/mass x (x^2))) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hp (u : Band a x) : 0 < u.val := (logBand_mem.mp u.property).1.pos
  have he : twoLift a x g i l = liftDiv (i.val*l.val) (twoRow a x g i l) :=
    funext fun t => lift_product (p := bandPrimes (radius a x)) hp
      (band_coprime _ i l hil) g t
  have h := (abs_le.mp (unscale (Nat.mul_pos (hp i) (hp l))
    (lift_pair hx (hp i) (hp l) (two_unit hg i l)))).2
  have hh : meanOn x (twoRow a x g i l) ≤ 1 :=
    (mean_mono hm (fun t _ => (le_abs_self _).trans (two_unit hg i l t))).trans_eq (mean_const hm 1)
  rw [he,div_mul_div_comm,one_mul,← Nat.cast_mul]
  apply (sub_le_iff_le_add'.mp h).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc]
  apply add_le_add hh
  apply div_le_div_of_nonneg_right _ hm.le
  linarith [(logBand_mem.mp i.property).2.2,(logBand_mem.mp l.property).2.2]

theorem group_square_bound (s : Finset (Band a x)) (hx : 2 ≤ x)
    {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    meanOn x (fun t => (groupSum s g t)^2) ≤
      groupMass s * (meanOn x (fun t => g t^2) + 2*((radius a x)^8/mass x (x^2))) +
      (groupMass s)^2 * (1+4*((radius a x)^8/mass x (x^2))) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  rw [group_expansion]
  apply add_le_add
  · unfold groupMass
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have hp := (logBand_mem.mp i.property).1.pos
    have hg' (t : ℕ) : |g t ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg t)
    have h := (abs_le.mp (unscale hp (lift_error hx hp hg'))).2
    apply (sub_le_iff_le_add'.mp h).trans
    rw [← mul_add,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (logBand_mem.mp i.property).2.2 (by norm_num)) hm.le)) (by positivity)
  · unfold groupMass
    rw [sq,sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_sum,sum_mul]
    apply le_trans (sum_le_sum (fun l hl => group_pair_le hx hg (mem_erase.mp hl).1.symm))
    exact sum_le_sum_of_subset_of_nonneg (erase_subset i s) (fun _ _ _ => by positivity)

end
end Liouville.Residues
