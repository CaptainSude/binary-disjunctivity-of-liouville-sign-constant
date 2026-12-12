import Liouville.GridCounts
namespace Liouville.Interval
open Subgrid Finset
noncomputable section
variable {p H k : ℕ} {η : ℝ} (t : BlockPoint k p)

theorem normalized_grid (hp : 0 < p) (hl : p ≤ H) (he : 0 < η)
    (hb : 8*(k:ℝ)*2^k ≤ η*(H/p:ℕ))
    (F : (Fin k → ℕ) → ℝ) (hf : ∀ n, |F n| ≤ 1)
    (hm : |gridMean H p (digitRow t) F - boxMean H F| ≤ η) :
    |boxError t (fun n : BlockPoint k H => F (fun i => (n i).val))| ≤ 2*η*(H:ℝ)^k := by
  let S := gridSet H p (digitRow t)
  let G := fun n : BlockPoint k (H/p+1) => sample F p (digitRow t) (fun i => (n i).val)
  have hh : 0 < H/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hl)
  have hs : 0 < (S.card:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (pow_pos hh k) (grid_count t H).1
  have ht : 0 < (H:ℝ) := by exact_mod_cast hp.trans_le hl
  have hg : |gridMean H p (digitRow t) F| ≤ 1 := by
    change |(∑ n ∈ S, G n) / (S.card:ℝ)| ≤ 1
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul]
    exact mean_abs S G (fun n => hf _)
  have heq : boxError t (fun n : BlockPoint k H => F (fun i => (n i).val)) =
      ((p:ℝ)^k * S.card - (H:ℝ)^k) * gridMean H p (digitRow t) F +
      (H:ℝ)^k * (gridMean H p (digitRow t) F - boxMean H F) := by
    rw [box_split,hit_sum t hp H F]
    have h1 : (S.card:ℝ) * gridMean H p (digitRow t) F = ∑ n ∈ S, G n :=
      mul_div_cancel₀ _ hs.ne'
    have h2 : (H:ℝ)^k * boxMean H F =
        ∑ n : BlockPoint k H, F (fun i => (n i).val) := by
      unfold boxMean mean
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
        mul_div_cancel₀ _ (by positivity)]
    rw [sub_mul,mul_sub,mul_assoc,h1,h2]
    unfold G S
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)^k)]
  apply (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hg).trans
    (grid_ratio t hp hl he hb)) (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
  ring

end
end Liouville.Interval
