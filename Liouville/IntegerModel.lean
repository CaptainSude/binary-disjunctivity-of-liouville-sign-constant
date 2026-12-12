import Liouville.IntervalTriangle
namespace Liouville.Interval
open Finset Fit
noncomputable section
variable {k L : ℕ}

theorem gauge_unit (hk : 0 < k) (hL : 0 < L) (f : Fin L → ℝ) (R : ℝ)
    (hf : ∀ t, |f t| ≤ R) : gauge k f ≤ R := by
  have hp := count_pos k hL
  have hr := (abs_nonneg _).trans (hf ⟨0,hL⟩)
  apply (pow_le_pow_iff_left₀ (gauge_pos hk f) hr (show (2:ℕ)^k ≠ 0 by positivity)).mp
  rw [gauge_power hk,div_le_iff₀ (by positivity)]
  apply le_trans (b := ∑ _ : Box k L, R^(2^k))
  · apply sum_le_sum
    intro b _
    apply (le_abs_self _).trans
    rw [abs_prod]
    apply (prod_le_prod (fun _ _ => abs_nonneg _) (fun A _ => hf (atV b A))).trans_eq
    simp [Vertex]
  simp [mul_comm]

def restrict (L start : ℕ) (f : Row) (t : Fin L) := f (start+t.val+1)

theorem gauge_eq (hk : 0 < k) (L start : ℕ) (f : Row) :
    gauge k (restrict L start f) ^ (2^k) = (cubes k L start).value f := by
  rw [gauge_power hk,Cubes.value]
  congr 1
  symm
  apply Fintype.sum_equiv (Fintype.equivFin (Box k L)).symm
  intro j
  exact Fintype.prod_equiv (vertexEquiv k).symm _ _ (fun _ => rfl)

structure Blocks {x : ℕ} (W : Layout x) where
  start : W.J → ℕ
  len : W.J → ℕ
  pos : ∀ j, 0 < len j
  interval : ∀ j, W.block j = Ico (start j) (start j + len j)

namespace Blocks
variable {x : ℕ} {W : Layout x} (B : Blocks W)
    (hk : 0 < k) (tests : ℕ → W.J → Set Row)

def model : LocalModel W (2^k) where
  cubes j := cubes k (B.len j) (B.start j)
  base j f := gauge k (restrict (B.len j) (B.start j) f)
  pos _ _ := gauge_pos hk _
  add _ _ _ := gauge_sub hk _ _
  unit j f R h := gauge_unit hk (B.pos j) (restrict (B.len j) (B.start j) f) R (fun t => h (B.start j+t.val+1))
  identity _ _ := gauge_eq hk _ _ _
  test := tests

theorem vertices : (B.model hk tests).Marginal (cost k) := by
  intro j i f hf
  unfold Layout.avg
  rw [B.interval,Nat.card_Ico,Nat.add_sub_cancel_left]
  exact site_bound (B.pos j) _ i f hf

end Blocks
end
end Liouville.Interval
