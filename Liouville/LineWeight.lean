import Liouville.LineSplit
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r H p : ℕ}

def lineWeight (hx : 2 ≤ x) (b : LineIndex x W r H) :=
  (layout hx W).μ b.1 * ((r:ℝ)/W)

theorem line_weight (hx : 2 ≤ x) (hr : 0 < r) (hh : 0 < H) (hw : r*H ≤ W) :
    ∑ b : LineIndex x W r H, |lineWeight hx b| * (H:ℝ)^(0+1) ≤ 3 := by
  have ht : 0 < W := (Nat.mul_pos hr hh).trans_le hw
  have hk : (chunks W r H:ℝ)*H*r ≤ 3*W := by exact_mod_cast chunks_cost hh hw
  rw [Fintype.sum_prod_type]
  apply le_trans _ (show (∑ j : Index x W, (layout hx W).μ j)*3 ≤ 3 from
    mul_le_of_le_one_left (by norm_num) (layout hx W).total)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  simp only [lineWeight,abs_mul,abs_of_nonneg ((layout hx W).pos j),
    abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/W),Nat.zero_add,pow_one,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc := mul_le_mul_of_nonneg_left hk ((layout hx W).pos j)
  field_simp
  linarith

theorem line_identity (hx : 2 ≤ x) (hr : 0 < r) (hh : 0 < H) (hp : 0 < p)
    (f g : Row) :
    ∃ t : LineIndex x W r H → BlockPoint (0+1) p,
      lineDiff hx W r f g p = ∑ b, lineWeight hx b *
        boxError (t b) (segmentProduct (N := H) (linePiece f g b)) := by
  choose t ht using fun j : Index x W => split_line hr hh hp f g j
  refine ⟨fun b => t b.1 b.2,?_⟩
  rw [lineDiff,tileCorr,tileCorr,← sum_sub_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub,slice_linear hx hr hp,ht,← mul_assoc,mul_sum]
  rfl

end
end Liouville.Interval
