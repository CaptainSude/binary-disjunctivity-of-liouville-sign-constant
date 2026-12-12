import Liouville.AmbientBridge
namespace Liouville.Interval
open Fit Finset Residues Subgrid
noncomputable section
variable {I : Type} {p : I → ℕ} {d c e R Y : ℕ} {D : Catalog}
  {L τ : ℝ} {E : I → ℝ}

structure Expansion (D : Catalog) (d c e : ℕ) (L τ : ℝ) (R Y : ℕ)
    (p : I → ℕ) (E : I → ℝ) where
  count : ℕ
  size : Fin count → ℕ
  long : ∀ j, R*Y^2 ≤ size j
  rows : Fin count → Vertex d → Row
  segment : ∀ j A, segments (D.O c) 1 (rows j A) ∨ segments (D.O e) 1 (rows j A)
  weight : Fin count → ℝ
  total : ∑ j, |weight j| * (size j:ℝ)^(d+1) ≤ L
  residue : ∀ _ : Fin count, ∀ i, BlockPoint (d+1) (p i)
  remainder : ∀ i, |E i - ∑ j, weight j * boxError (residue j i)
    (segmentProduct (N := size j) (rows j))| ≤ τ/4

def errorCost (d : ℕ) := (2:ℝ)^(d+1)+1

theorem Expansion.crude (A : Expansion D d c e L τ R Y p E) (j : Fin A.count)
    (i : I) (h : p i ≤ A.size j) :
    |boxError (A.residue j i) (segmentProduct (N := A.size j) (A.rows j))| ≤
      errorCost d * (A.size j:ℝ)^(d+1) := by
  rw [errorCost,← mul_one ((2:ℝ)^(d+1)+1)]
  apply box_mass h _ _ zero_le_one
  intro n
  rw [segmentProduct,abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro a _
  exact (A.segment j a).elim (fun h => segments_bound h zero_le_one _)
    (fun h => segments_bound h zero_le_one _)

theorem Expansion.bound (A : Expansion D d c e L τ R Y p E) {δ : ℝ} (hd : 0 ≤ δ)
    (bad : Fin A.count → Finset ℕ) (i : I) (hl : ∀ j, p i ≤ A.size j)
    (hs : ∀ j, p i ∉ bad j →
      |boxError (A.residue j i) (segmentProduct (N := A.size j) (A.rows j))| ≤
        δ * (A.size j:ℝ)^(d+1)) :
    |E i| ≤ τ/4 + L*δ + ∑ j, (|A.weight j| *(A.size j:ℝ)^(d+1)*errorCost d) *
      (if p i ∈ bad j then 1 else 0) := by
  have hh := A.remainder i
  have ht := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [add_assoc]
  apply (sub_le_iff_le_add.mp ht).trans
  apply add_le_add_left
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right A.total hd) _)
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  by_cases h : p i ∈ bad j
  · rw [if_pos h,mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (mul_le_mul_of_nonneg_left (A.crude j i (hl j)) (abs_nonneg _)).trans_eq (by ring)
  rw [if_neg h,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_left (hs j h) (abs_nonneg _)).trans_eq (by ring)

end
end Liouville.Interval
