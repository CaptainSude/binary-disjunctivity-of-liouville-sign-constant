import Liouville.TileCut
namespace Liouville.Subgrid
open Finset
noncomputable section

theorem cut_error (f d : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {ε : ℝ} (he : 0 < ε)
    (hd : ∑ t ∈ range N, d t ^ 2 ≤ ε^2 * N) :
    ε * mean (range N) (fun t => |f t|) + |mean (range N) (fun t => f t*d t)| ≤
      ε * (1 + mean (range N) (fun t => f t^2)) := by
  have h (t : ℕ) : 2*ε*(ε*|f t| + |f t*d t|) ≤
      ε^2 + 2*ε^2*f t^2 + d t^2 := by
    rw [abs_mul]
    have h₁ := sq_nonneg (ε*|f t|-|d t|)
    have h₂ := sq_nonneg (ε*|f t|-ε)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₁
    rw [sub_sq,mul_pow,sq_abs] at h₂
    linarith
  have hs := sum_le_sum (s := range N) (fun t _ => h t)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hs
  have hp : 0 < (N:ℝ) := by positivity
  simp only [mean,card_range,abs_div,abs_of_pos hp]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  have ha := abs_sum_le_sum_abs (fun t => f t*d t) (range N)
  linarith [mul_le_mul_of_nonneg_left ha he.le]

theorem cut_direct {u v : ℕ → ℝ} (hu : ∀ t, |u t| ≤ 1) (hv : ∀ t, |v t| ≤ 1)
    {N w : ℕ} (hN : 0 < N) (hw : 0 < w) {ε C U : ℝ} (he : 0 < ε)
    (hsize : 4*(w:ℝ) ≤ ε^2*N) (b : ℕ) (f : ℕ → ℝ)
    (direct : |mean (range N) (fun t => f t * blend b w u v t)| ≤
      ε * mean (range N) (fun t => |f t|) + C*U) :
    |mean (range N) (fun t => f t * sharp b u v t)| ≤
      ε * (1 + mean (range N) (fun t => f t^2)) + C*U := by
  have herr := cut_error f (fun t => sharp b u v t - blend b w u v t) hN he
    ((cut_square hu hv N b hw).trans hsize)
  have eq : mean (range N) (fun t => f t * (sharp b u v t - blend b w u v t)) =
      mean (range N) (fun t => f t * sharp b u v t) -
      mean (range N) (fun t => f t * blend b w u v t) := by
    simp [mean,mul_sub,sum_sub_distrib,sub_div]
  rw [eq] at herr
  linarith [abs_sub_abs_le_abs_sub (mean (range N) (fun t => f t * sharp b u v t))
    (mean (range N) (fun t => f t * blend b w u v t))]

theorem cut_width {N : ℕ} {ε : ℝ} (h : 8 ≤ ε^2*N) :
    ∃ w : ℕ, 0 < w ∧ 4*(w:ℝ) ≤ ε^2*N ∧
      ∀ b t, |ramp b w (t+1) - ramp b w t| ≤ 8/(ε^2*N) := by
  let w := ⌊ε^2*N/4⌋₊
  have h₀ : ε^2*N/4 < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (w:ℝ) := by linarith
  refine ⟨w,by exact_mod_cast hp,?_,fun b t => (ramp_slope b w t).trans ?_⟩
  · have hi : (w:ℝ) ≤ ε^2*N/4 := Nat.floor_le (by positivity)
    linarith
  · rw [div_le_div_iff₀ hp (by linarith)]
    linarith

end
end Liouville.Subgrid
