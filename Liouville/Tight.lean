import Liouville.CountLaw
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℕ}

theorem truncation (hp : ∀ i, 0 < p i) (r : ℕ) :
    1 - reciprocal p / ((r:ℝ)+1) ≤ ∑ j ∈ range (r+1), rowMean p j 0 ∧
    ∑ j ∈ range (r+1), rowMean p j 0 ≤ 1 := by
  letI : Nonempty (Rows p) := ⟨fun i => ⟨0,hp i⟩⟩
  have hn : 0 < (Fintype.card (Rows p):ℝ) := by exact_mod_cast Fintype.card_pos
  have h (x : Rows p) : 1 - (∑ i, mark x i) / ((r:ℝ)+1) ≤
      ∑ j ∈ range (r+1), level x j ∧ ∑ j ∈ range (r+1), level x j ≤ 1 := by
    unfold level mark
    rw [sum_ite_eq, sum_boole]
    change 1 - ((zeros x).card:ℝ) / _ ≤ _ ∧ _
    split
    · exact ⟨sub_le_self _ (by positivity),le_rfl⟩
    · rename_i hh
      have ht : (r:ℝ)+1 ≤ (zeros x).card := by
        exact_mod_cast le_of_not_gt (mt mem_range.mpr hh)
      exact ⟨sub_nonpos.mpr ((one_le_div (by positivity)).mpr ht),zero_le_one⟩
  have hl := sum_le_sum (s := univ) (fun x _ => (h x).1)
  have hu := sum_le_sum (s := univ) (fun x _ => (h x).2)
  rw [sum_sub_distrib,← sum_div,sum_comm (s := univ) (t := univ)] at hl
  simp_rw [marginal hp,← sum_mul] at hl
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hl hu
  simp_rw [rowMean_formula,← sum_div]
  rw [sum_comm,le_div_iff₀ hn,div_le_iff₀ hn,one_mul,sub_mul,one_mul,div_mul_eq_mul_div]
  exact ⟨hl,hu⟩

namespace Family
attribute [local instance] fi di
variable {z : ℝ} (A : Family z)
include A in
theorem probability : HasSum (poisson z) 1 := by
  have nn (j : ℕ) : 0 ≤ poisson z j := by
    apply ge_of_tendsto (A.limit j)
    filter_upwards with n
    rw [rowMean_formula]
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun x _ => by unfold level; split <;> norm_num
  apply (hasSum_iff_tendsto_nat_of_nonneg nn 1).mpr
  have h (r : ℕ) : 1-z/((r:ℝ)+1) ≤ ∑ j ∈ range (r+1), poisson z j ∧
      ∑ j ∈ range (r+1), poisson z j ≤ 1 := by
    have hs := tendsto_finset_sum (range (r+1)) (fun j _ => A.limit j)
    exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (A.total.div_const _)) hs
      (Eventually.of_forall fun n => (truncation (A.pos n) r).1),
      le_of_tendsto hs (Eventually.of_forall fun n => (truncation (A.pos n) r).2)⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z)
  simp only [← mul_div_assoc,mul_one,mul_zero,sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (Eventually.of_forall fun r => (h r).1) (Eventually.of_forall fun r => (h r).2)
end Family
end
end Liouville.Residues
