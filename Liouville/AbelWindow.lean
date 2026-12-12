import Liouville.PrefixSmooth
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def variationCost (w : Row) (H : ℕ) :=
  |w (H-1)| + ∑ i ∈ range (H-1), |w (i+1)-w i|

theorem abel_window {f w : Row} {H x : ℕ} {U : ℝ}
    (h : ∀ k ≤ H, |raw f k x| ≤ U) :
    |∑ i ∈ range H, w i * f (x+1+i)| ≤ variationCost w H * U := by
  have eq := sum_range_by_parts w (fun i => f (x+1+i)) H
  simp only [smul_eq_mul] at eq
  rw [eq,variationCost,add_mul,sum_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h H le_rfl) (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h (i+1) (by have := mem_range.mp hi; omega)) (abs_nonneg _)

theorem abel_volume {f w : Row} {H M : ℕ} {C : ℝ} (hf : ∀ t, |f t| ≤ 1)
    (hw : variationCost w H ≤ C) (hm : 0 < M) (x : ℕ) :
    (M:ℝ) * |∑ i ∈ range H, w i * f (x+1+i)| ≤ C*(volume f M H x + M*(2*(M:ℝ))) := by
  let V := volume f M H x + M*(2*(M:ℝ))
  have hv : 0 ≤ V := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hb : ∀ k ≤ H, |raw f k x| ≤ V/M := fun k hk =>
    (le_div_iff₀' (by positivity : (0:ℝ)<M)).mpr (prefix_volume hf hk M x)
  apply (le_div_iff₀' (by positivity : (0:ℝ)<M)).mp
  apply (abel_window (w := w) hb).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ V/M)

theorem volume_sum {S : Finset ℕ} {X H : ℕ} (hs : Spaced X H S) (hh : H ≤ X)
    (f : Row) (M : ℕ) :
    ∑ x ∈ S, volume f M H x ≤ ∑ t ∈ Ico X (3*X), |raw f M t| := by
  have hd : (S : Set ℕ).PairwiseDisjoint (fun x => Ico x (x+H)) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hu
    rcases lt_or_gt_of_ne hxy with h|h
    · have := hs.apart x hx y hy h
      omega
    have := hs.apart y hy x hx h
    omega
  have hi : S.biUnion (fun x => Ico x (x+H)) ⊆ Ico X (3*X) := by
    intro t ht
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp ht
    have := mem_Ico.mp (hs.inside hx)
    rw [mem_Ico] at h ⊢
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => abs_nonneg _))
  rw [sum_biUnion hd]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rfl

end
end Liouville.Sliding
