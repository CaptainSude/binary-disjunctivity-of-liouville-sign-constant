import Liouville.DenseWeights
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {M W : ℕ}

def len (M : ℕ) (i : Fin W) := (M+W-1-i.val)/W

theorem in_class (M : ℕ) (i : Fin W) (j : ℕ) :
    j < len M i ↔ i.val + W*j < M := by
  have hw := i.isLt
  unfold len
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.succ_mul,Nat.mul_comm j]
  omega

theorem len_upper (M : ℕ) (i : Fin W) : W * len M i ≤ M+W := by
  unfold len
  exact (Nat.mul_div_le _ _).trans (by omega)

theorem len_lower (M : ℕ) (i : Fin W) : M/W ≤ len M i := by
  exact Nat.div_le_div_right (by have := i.isLt; omega : M ≤ M+W-1-i.val)

theorem class_sum (hw : 0 < W) (M : ℕ) (F : ℕ → ℝ) :
    (∑ i : Fin W, ∑ j ∈ range (len M i), F (i.val+W*j)) = ∑ q ∈ range M, F q := by
  let r := fun q : ℕ => (⟨q%W,Nat.mod_lt q hw⟩ : Fin W)
  rw [← sum_fiberwise (range M) r F]
  apply sum_congr rfl
  intro i _
  apply sum_bij (fun j _ => i.val+W*j)
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ((in_class M i j).mp (mem_range.mp hj)),?_⟩
    exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt))
  · intro j _ l _ he
    exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel he)
  · intro q hq
    obtain ⟨h,e⟩ := mem_filter.mp hq
    have he : i.val + W*(q/W) = q := by rw [← e]; exact Nat.mod_add_div _ _
    exact ⟨q/W,mem_range.mpr ((in_class M i _).mpr (he.trans_lt (mem_range.mp h))),he⟩
  · intros; rfl

theorem rough_period (M W i j : ℕ) : roughWeight M W (i+W*j) = roughWeight M W i := by
  simp only [roughWeight,← Nat.add_assoc,Nat.coprime_add_mul_left_left]

def share (M : ℕ) (i : Fin W) : ℝ := (len M i:ℝ)*roughWeight M W i.val

theorem share_nn (M : ℕ) (i : Fin W) : 0 ≤ share M i := by
  unfold share roughWeight
  split <;> positivity

theorem classes (hw : 0 < W) (M : ℕ) (F : ℕ → ℝ) :
    (∑ i : Fin W, share M i * ((∑ j ∈ range (len M i), F (i.val+W*j)) / len M i)) =
    ∑ q ∈ range M, roughWeight M W q * F q := by
  rw [← class_sum hw M (fun q => roughWeight M W q * F q)]
  apply sum_congr rfl
  intro i _
  simp only [rough_period,← mul_sum,share]
  by_cases h : len M i = 0
  · simp [h]
  have hn : (len M i:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp

theorem reduced_pos (hw : 0 < W) (hm : W ≤ M) : 0 < (reduced M W).card := by
  have h := Nat.mod_lt M hw
  by_cases hz : M%W = 0
  · refine card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [show M+1+0 = 1+W*(M/W) by have := Nat.mod_add_div M W; omega, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  refine card_pos.mpr ⟨W-M%W,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  have eq : M+1+(W-M%W) = 1+W*(M/W+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div M W
    omega
  rw [eq,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem shares (hw : 0 < W) (hm : W ≤ M) : ∑ i : Fin W, share M i = 1 := by
  rw [← rough_total (reduced_pos hw hm),← class_sum hw M (roughWeight M W)]
  simp only [rough_period,sum_const,card_range,nsmul_eq_mul,share]

end
end Liouville.Residues.Cyclic
