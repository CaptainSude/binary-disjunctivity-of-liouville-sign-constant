import Liouville.CubeReturnRatio
namespace Liouville.Interval
open Fit Finset Filter Residues
noncomputable section
variable {x W r N d : ℕ} {δ τ : ℝ} {D : Catalog} {c : ℕ}

def cubeCost (d : ℕ) := ((6:ℝ)*(d+1))^(d+1)
def cubeWeight (hx : 2 ≤ x) (d r : ℕ) (j : Index x W) :=
  (layout hx W).μ j * (cubeCount d (size j r))⁻¹

theorem cube_weight (hx : 2 ≤ x) (hr : 0 < r) (hw : r ≤ W) (d : ℕ) :
    ∑ j : Index x W, |cubeWeight hx d r j| * (cellSide W r:ℝ)^(d+1) ≤ cubeCost d := by
  apply le_trans _ (show (∑ j : Index x W, (layout hx W).μ j)*cubeCost d ≤ cubeCost d from
    mul_le_of_le_one_left (by unfold cubeCost; positivity) (layout hx W).total)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  have hs := size_floor (N := 1) j hr (by simpa)
  have hp : 0 < cubeCount d (size j r) := Nat.cast_pos.mpr (count_pos d hs)
  rw [cubeWeight,abs_mul,abs_of_nonneg ((layout hx W).pos j),abs_of_pos (inv_pos.mpr hp),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((layout hx W).pos j)
  rw [inv_mul_le_iff₀ hp,mul_comm]
  exact cost_count j hr hw d

theorem cube_pieces {I : Type} {p : I → ℕ} (hp : ∀ l, 0 < p l)
    (hx : 2 ≤ x) (hr : 0 < r) (hn : 0 < N) (hw : r ≤ W)
    (hsize : ∀ l, r*(p l*N) ≤ W) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hδ : 2*δ ≤ τ/4) (hm : (margin d:ℝ) ≤ δ*N) (hdeg : 0 < d)
    {f : Row} (hf : (D.O c).onTiles W f) :
    Nonempty (ReturnPieces D d c c (cubeCost d) τ W r 1 p
      (fun l => cubeDiff hx W d r f (p l))) := by
  have hW := hr.trans_le hw
  have hf' := D.unit hW c f hf
  let e := (Fintype.equivFin (Index x W)).symm
  choose t ht using fun (j : Index x W) l => tile_return j hr (hp l) hn
    (hsize l) hd hu hm hdeg hf'
  refine ⟨{
    count := Fintype.card (Index x W)
    size := fun _ => cellSide W r
    cover := fun _ => side_cover hr W
    rows := fun k => returnRows (e k) d hr f
    segment := fun k A => Or.inl (return_segments _ _ hf hW A)
    weight := fun k => cubeWeight hx d r (e k)
    total := ?_
    residue := fun k i => t (e k) i
    remainder := ?_ }⟩
  · apply le_trans _ (cube_weight hx hr hw d)
    exact le_of_eq (Fintype.sum_equiv e _ _ fun _ => rfl)
  intro l
  let F := fun j : Index x W => cubeWeight hx d r j *
    boxError (t j l) (segmentProduct (N := cellSide W r) (returnRows j d hr f))
  rw [Equiv.sum_comp e F,cubeDiff,powerAt,powerAt,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ ((mul_le_of_le_one_left (show 0 ≤ 2*δ by positivity)
    (layout hx W).total).trans hδ)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  unfold F cubeWeight
  rw [← mul_sub,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg ((layout hx W).pos j)]
  exact mul_le_mul_of_nonneg_left (ht j l) ((layout hx W).pos j)

end
end Liouville.Interval
