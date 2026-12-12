import Liouville.SliceMask
namespace Liouville
open Finset Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section

def unitClip (x : ℝ) := max (-1) (min 1 x)

theorem unitClip_best (x y : ℝ) (hy : |y| ≤ 1) : |unitClip x - x| ≤ |y-x| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  unfold unitClip
  simp only [min_def,max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (y-x),neg_le_abs (y-x),abs_nonneg (y-x)]

theorem lower_unit {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) (a : ℝ) (x j t : ℕ)
    (h : (univ.filter fun i => bandPrimes (radius a x) i ∣ t).card = j+1) :
    |lowerOp a x j f t| ≤ 1 := by
  rw [lowerOp,abs_neg,down,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+1),
    div_le_iff₀ (by positivity),one_mul]
  unfold downSum liftDiv
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [h,nsmul_eq_mul,mul_one,Nat.cast_succ] using
    (sum_le_card_nsmul (univ.filter fun i => bandPrimes (radius a x) i ∣ t)
      (fun i => |f (t / bandPrimes (radius a x) i)|) 1 (fun i _ => hf _))

namespace Windows
variable (W : Windows)

theorem norm_mono {f g : W.rows} (h : ∀ n t, |f.val n t| ≤ |g.val n t|) :
    ‖W.space.inc f‖ ≤ ‖W.space.inc g‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [W.space.square,W.space.square]
  apply le_of_tendsto_of_tendsto' (W.reads f f) (W.reads g g)
  intro n
  apply mean_mono (W.positive n)
  intro t _
  simpa only [sq] using
    (show (f.val n t)^2 ≤ (g.val n t)^2 by
      rw [← sq_abs,← sq_abs (g.val n t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h n t) 2)

theorem clipped_mask (a : ℝ) (j : ℕ) (f g : Rows) (hf : ∀ n t, |f n t| ≤ 1) (n t : ℕ) :
    |W.mask a (j+1) (fun n t => unitClip (g n t)) n t - W.mask a (j+1) g n t| ≤
      |W.mask a (j+1) (W.divided a j f) n t - W.mask a (j+1) g n t| := by
  simp only [mask,LinearMap.coe_mk,AddHom.coe_mk,← sub_div,← sub_mul,abs_div,abs_mul]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [indicator_eq]
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (unitClip_best _ _ (lower_unit (hf n) a (W.X n) j t h))
      (abs_nonneg _)
  simp

end Windows
end
end Liouville
