import Liouville.CutDirect
namespace Liouville.Subgrid
open Finset
noncomputable section

def clip (x : ℝ) := min 1 (max 0 x)

theorem clip_diff (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  unfold clip
  simp only [min_def,max_def]
  split_ifs <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

def cutoff (N b w : ℕ) (x : ℝ) := clip ((N*x-b)/w)

theorem cutoff_eval {N : ℕ} (hn : 0 < N) (b w t : ℕ) :
    cutoff N b w ((t:ℝ)/N) = ramp b w t := by
  unfold cutoff clip ramp
  rw [mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)]
  rcases le_total b t with h|h
  · rw [Nat.cast_sub h,max_eq_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity))]

theorem scaled_cut {N : ℕ} {ε : ℝ} (h : 8 ≤ ε^2*N) (b : ℕ) :
    ∃ w : ℕ, 0 < w ∧ 4*(w:ℝ) ≤ ε^2*N ∧
      (∀ x, cutoff N b w x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x y, |cutoff N b w x - cutoff N b w y| ≤ (8/ε^2)*|x-y| := by
  obtain ⟨w,hw,hs,hr⟩ := cut_width h
  have h₁ := hr 0 0
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  simp [ramp] at h₁
  rw [← one_div,min_eq_right (one_div_le_one_div_of_le zero_lt_one hw' |>.trans (by norm_num)),
    abs_of_nonneg (by positivity)] at h₁
  have hn : 0 < (N:ℝ) := by by_contra! hh; nlinarith [sq_nonneg ε]
  have he : 0 < ε^2 := by by_contra! hh; nlinarith
  have h₂ : (N:ℝ)/w ≤ 8/ε^2 := by
    rw [div_le_div_iff₀ (by positivity) he]
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₁
    linarith
  refine ⟨w,hw,hs,fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,?_⟩
  intro x y
  apply (clip_diff _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_right,← mul_sub,abs_div,abs_mul,
    abs_of_pos hn,abs_of_pos (show 0 < (w:ℝ) by positivity),mul_comm,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- It suffices to have the direct estimate uniformly for real-valued
cutoffs on the rescaled interval, with complexity independent of N and b. -/
theorem direct_of_cutoffs {u v : ℕ → ℝ} (hu : ∀ t, |u t| ≤ 1) (hv : ∀ t, |v t| ≤ 1)
    {N : ℕ} {ε C U : ℝ} (he : 0 < ε) (hs : 8 ≤ ε^2*N) (f : ℕ → ℝ)
    (direct : ∀ a : ℝ → ℝ, (∀ x, a x ∈ Set.Icc (0:ℝ) 1) →
      (∀ x y, |a x - a y| ≤ (8/ε^2)*|x-y|) →
      |mean (range N) (fun t => f t *
        ((1-a ((t:ℝ)/N))*u t + a ((t:ℝ)/N)*v t))| ≤
      ε * mean (range N) (fun t => |f t|) + C*U) (b : ℕ) :
    |mean (range N) (fun t => f t * sharp b u v t)| ≤
      ε * (1 + mean (range N) (fun t => f t^2)) + C*U := by
  have hn : 0 < N := Nat.pos_of_ne_zero (by intro h; norm_num [h] at hs)
  obtain ⟨w,hw,hsize,hr,hl⟩ := scaled_cut hs b
  apply cut_direct hu hv hn hw he hsize
  simpa only [cutoff_eval hn,blend] using direct _ hr hl

end
end Liouville.Subgrid
