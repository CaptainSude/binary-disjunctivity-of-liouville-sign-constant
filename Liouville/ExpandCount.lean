import Liouville.OffLimit
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

theorem expand_square {I : Type} [Fintype I] [DecidableEq I] (f : I → ℝ) :
    (∑ i, f i)^2 = (∑ i, (f i)^2) + ∑ i, ∑ l ∈ univ.erase i, f i*f l := by
  rw [sq,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sq,add_comm,sum_erase_add _ _ (mem_univ i)]

theorem point_expansion (a : ℝ) (x j : ℕ) (g : ℕ → ℝ) (t : ℕ) :
    (((j+1:ℕ):ℝ)+1)^2 * (lowerOp a x (j+1) g t)^2 =
    (((j+1:ℕ):ℝ)+1) * down a x (j+1) (fun m => g m ^ 2) t +
    ∑ i : Band a x, ∑ l ∈ univ.erase i, twoLift a x g i l t := by
  unfold lowerOp down downSum
  rw [neg_sq,← mul_pow,mul_div_cancel₀ _ (by positivity : ((j+1:ℕ):ℝ)+1 ≠ 0),
    mul_div_cancel₀ _ (by positivity : ((j+1:ℕ):ℝ)+1 ≠ 0),expand_square]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold liftDiv
  split <;> simp

theorem mean_finset {I : Type} (s : Finset I) (x : ℕ) (f : I → ℕ → ℝ) :
    meanOn x (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, meanOn x (f i) := by
  unfold meanOn weightedSum
  simp only [mul_sum,← sum_div]
  rw [sum_comm]

theorem count_expansion (a : ℝ) (x j : ℕ) (g : ℕ → ℝ) :
    offMoment a x j g =
    (((j+1:ℕ):ℝ)+1)^2 * countMoment a (j+2) x (fun t => (lowerOp a x (j+1) g t)^2) -
    (((j+1:ℕ):ℝ)+1) * countMoment a (j+2) x (down a x (j+1) (fun m => g m ^ 2)) := by
  unfold offMoment countMoment
  rw [← mean_mul,← mean_mul,← mean_sub]
  simp_rw [← mul_assoc,point_expansion,add_mul,add_sub_cancel_left,sum_mul]
  rw [mean_finset]
  apply sum_congr rfl
  intro i _
  rw [mean_finset]

end
end Liouville.Residues
