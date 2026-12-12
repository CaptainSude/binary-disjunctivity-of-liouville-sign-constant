import Liouville.CubeReturnSize
namespace Liouville.Interval
open Fit Finset Filter Residues
noncomputable section
variable {x W r p N d : ℕ} {δ : ℝ} (j : Index x W)

theorem return_ratio (hr : 0 < r) (hp : 0 < p) (hn : 0 < N)
    (hw : r*(p*N) ≤ W) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hm : (margin d:ℝ) ≤ δ*N) :
    |cubeCount d (size j (r*p))*(p:ℝ)^(d+1) - cubeCount d (size j r)| ≤
      2*δ*cubeCount d (size j r) := by
  obtain ⟨h₁,h₂⟩ := return_sizes j hr hp hw
  obtain ⟨ht,hl⟩ := size_again (r := r) j hp
  apply cube_ratio d hp ht hl hd hu ((Nat.mul_pos hp hn).trans_le h₁) (hn.trans_le h₂)
  · apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg p)).trans
    rw [mul_assoc,mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) hd.le
  exact hm.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) hd.le)

theorem normalize_error {u v A B z t : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : |u/B| ≤ 1) (h : |B*z-A| ≤ t*A) :
    |(u/B-v/A) - A⁻¹*(z*u-v)| ≤ t := by
  rw [show u/B-v/A-A⁻¹*(z*u-v) = -(u/B)*((B*z-A)/A) by field_simp; ring,
    abs_mul,abs_neg,abs_div _ A,abs_of_pos ha]
  exact (mul_le_of_le_one_left (by positivity) hu).trans ((div_le_iff₀ ha).mpr h)

theorem tile_return (hr : 0 < r) (hp : 0 < p) (hn : 0 < N)
    (hw : r*(p*N) ≤ W) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hm : (margin d:ℝ) ≤ δ*N) (hdeg : 0 < d)
    {f : Row} (hf : ∀ n, |f n| ≤ 1) :
    ∃ t : BlockPoint (d+1) p,
      |(gridNorm d j (r*p) f ^ (2^d) - gridNorm d j r f ^ (2^d)) -
        (cubeCount d (size j r))⁻¹ * boxError t
          (segmentProduct (N := cellSide W r) (returnRows j d hr f))| ≤ 2*δ := by
  obtain ⟨t,ht⟩ := return_box j d hr hp f
  obtain ⟨h₁,h₂⟩ := return_sizes j hr hp hw
  have hl := hn.trans_le h₂
  have hT := (Nat.mul_pos hp hn).trans_le h₁
  have ha : 0 < cubeCount d (size j r) := Nat.cast_pos.mpr (count_pos d hT)
  have hb : 0 < cubeCount d (size j (r*p)) := Nat.cast_pos.mpr (count_pos d hl)
  refine ⟨t,?_⟩
  rw [← ht,grid_power j hdeg (Nat.mul_pos hr hp),grid_power j hdeg hr]
  apply normalize_error ha hb _ (return_ratio j hr hp hn hw hd hu hm)
  rw [← grid_power j hdeg (Nat.mul_pos hr hp),gridNorm,abs_of_nonneg (pow_nonneg (gauge_pos hdeg _) _)]
  exact pow_le_one₀ (gauge_pos hdeg _) (gauge_unit hdeg hl _ 1 (fun t => hf _))

end
end Liouville.Interval
