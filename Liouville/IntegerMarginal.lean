import Liouville.IntegerCube
namespace Liouville.Interval
open Finset
noncomputable section
variable {k L : ℕ}

def cost (k : ℕ) : ℕ := 3^k * (k+1)^(k+1)

theorem count_pos (k : ℕ) (hL : 0 < L) : 0 < Fintype.card (Box k L) :=
  lt_of_lt_of_le (by unfold side; positivity) (count_lower k hL)

theorem count_ratio (k : ℕ) (hL : 0 < L) :
    Fintype.card (Dir k L) * L ≤ cost k * Fintype.card (Box k L) := by
  have hs : Fintype.card (Step L) ≤ 3 * L := by
    rw [Fintype.card_Icc,Int.card_Icc]
    omega
  rw [Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ (3*L)^k*L := by gcongr
    _ = 3^k * L^(k+1) := by rw [mul_pow,pow_succ,mul_assoc]
    _ ≤ 3^k * ((k+1)*side k L)^(k+1) := by gcongr; exact side_scale _ _
    _ = cost k * side k L ^ (k+1) := by rw [mul_pow,cost,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (count_lower k hL)

theorem sum_vertex (A : Vertex k) (f : Fin L → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ b : Box k L, f (atV b A) ≤ (Fintype.card (Dir k L):ℝ) * ∑ i, f i := by
  let e := fun b : Box k L => (atV b A,b.val.2)
  let g := fun p : Fin L × Dir k L => f p.1
  have eq : ∑ b : Box k L, f (atV b A) = ∑ p ∈ univ.image e, g p :=
    (sum_image (f := g) (recover A).injOn).symm
  rw [eq]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hf p.1)).trans
  rw [Fintype.sum_prod_type]
  simp [g,mul_sum]

theorem marginal (hL : 0 < L) (A : Vertex k) (f : Fin L → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ b : Box k L, f (atV b A)) / (Fintype.card (Box k L):ℝ) ≤
      cost k * ((∑ i, f i) / (L:ℝ)) := by
  have hc := count_pos k hL
  apply (div_le_div_of_nonneg_right (sum_vertex A f hf) (by positivity)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
    mul_right_comm (cost k:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_ratio k hL) (sum_nonneg fun i _ => hf i)

def vertexEquiv (k : ℕ) : Vertex k ≃ Fin (2^k) :=
  Fintype.equivFinOfCardEq (by simp [Vertex])

def cubes (k L start : ℕ) : Fit.Cubes (2^k) where
  count := Fintype.card (Box k L)
  site j i := start + (atV ((Fintype.equivFin (Box k L)).symm j) ((vertexEquiv k).symm i)).val + 1

theorem site_bound (hL : 0 < L) (start : ℕ) (i : Fin (2^k)) (f : Fit.Row) (hf : ∀ t, 0 ≤ f t) :
    (∑ r, f ((cubes k L start).site r i)) / ((cubes k L start).count:ℝ) ≤
      cost k * ((∑ t ∈ Ico start (start+L), f (t+1))/(L:ℝ)) := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,← Fin.sum_univ_eq_sum_range]
  apply le_trans _ (marginal hL ((vertexEquiv k).symm i)
    (fun j => f (start+j.val+1)) (fun j => hf _))
  apply le_of_eq
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin (Box k L)).symm _ _ (fun _ => rfl)

end
end Liouville.Interval
