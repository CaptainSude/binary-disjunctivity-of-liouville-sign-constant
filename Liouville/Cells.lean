import Liouville.Threshold

namespace Liouville.TileSample
open Classical Finset Filter Topology
noncomputable section
variable {k : ℕ} (S : TileSample k)

/-- At a fixed site, the reference measure can weight each full tile
uniformly. Only the sum of absolute weight changes is needed below. -/
structure Cells where
  ref : Fin k → Fin S.size → ℝ
  num : Fin k → ℕ
  cell : ∀ i, Fin S.size → Fin (num i)
  value : ∀ i, Fin (num i) → ℝ
  constant : ∀ i r, (S.row r).p i = value i (cell i r)
  mean : ∀ i c, ∑ r with cell i r = c, ref i r * ((S.row r).a i - value i c) = 0

namespace Cells
variable {S} (C : Cells S)

def loss := ∑ i, ∑ r, |S.wt r - C.ref i r|

theorem orthogonal (i : Fin k) (f : ℝ → ℝ) :
    ∑ r, C.ref i r * (f ((S.row r).p i) * ((S.row r).a i - (S.row r).p i)) = 0 := by
  rw [← sum_fiberwise univ (C.cell i)]
  apply sum_eq_zero
  intro c _
  rw [← mul_zero (f (C.value i c)), ← C.mean i c, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [C.constant i r, (mem_filter.mp hr).2]
  ring

theorem change (i : Fin k) (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ r, S.wt r * (f ((S.row r).p i) * ((S.row r).a i - (S.row r).p i))| ≤
      ∑ r, |S.wt r - C.ref i r| := by
  rw [← sub_zero (∑ r, S.wt r * _), ← C.orthogonal i f, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← sub_mul,abs_mul,abs_mul]
  have ha := (S.row r).remote i
  have hp := (S.row r).prob i
  have h : |(S.row r).a i - (S.row r).p i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.1,hp.2], by linarith [ha.2,hp.1]⟩
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (hf _) (abs_nonneg _) h)

theorem bound (τ : ℝ) : |S.drift τ| ≤ C.loss := by
  let f := fun x : ℝ => flag (x < τ) - flag (1 - x < τ)
  have hf (x : ℝ) : |f x| ≤ 1 := by
    unfold f flag
    split_ifs <;> norm_num
  unfold drift avg TileRow.drift
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine le_trans (le_of_eq ?_) (C.change i f hf)
  congr 1
  apply sum_congr rfl
  intro r _
  unfold f
  ring

theorem drift_zero {T : ℕ → TileSample k} (D : ∀ n, Cells (T n))
    (h : Tendsto (fun n => (D n).loss) atTop (𝓝 0)) (τ : ℝ) :
    Tendsto (fun n => (T n).drift τ) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (D n).bound τ) h

end Cells
end
end Liouville.TileSample
