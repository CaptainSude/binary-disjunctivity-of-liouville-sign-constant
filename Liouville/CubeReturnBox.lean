import Liouville.CubeResidue
namespace Liouville.Interval
open Fit Finset Residues
open scoped Classical
noncomputable section
variable {x W r p d : ℕ} (j : Index x W)

theorem raw_return (d : ℕ) (r p : ℕ) (f : Row) :
    (p:ℝ)^(d+1)*restrictedSum j d (r*p) f - restrictedSum j d r f =
      ∑ c : Box d W with onGrid j r c,
        ((if onGrid j (r*p) c then (p:ℝ)^(d+1) else 0)-1)*tileProduct j f c := by
  have he : (univ.filter (onGrid (d := d) j r)).filter (onGrid j (r*p)) =
      univ.filter (onGrid j (r*p)) := by
    ext c
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    exact ⟨dvd_trans (dvd_mul_right _ _) h.1,fun i =>
      dvd_trans (show (r:ℤ) ∣ ((r*p:ℕ):ℤ) by rw [Nat.cast_mul]; exact dvd_mul_right _ _) (h.2 i)⟩
  simp only [sub_mul,one_mul,sum_sub_distrib,ite_mul,zero_mul,← sum_filter,he,← mul_sum,
    restrictedSum]

theorem return_box (d : ℕ) (hr : 0 < r) (hp : 0 < p) (f : Row) :
    ∃ t : BlockPoint (d+1) p,
      (p:ℝ)^(d+1)*restrictedSum j d (r*p) f - restrictedSum j d r f =
        boxError t (segmentProduct (N := cellSide W r) (returnRows j d hr f)) := by
  let F := returnFrame j d hr
  obtain ⟨t,ht⟩ := multiple_vector j hr hp d
  refine ⟨t,?_⟩
  rw [raw_return,returnRows,← CellFrame.mask_eq]
  symm
  unfold boxError
  apply Eq.trans (sum_subset (filter_subset F.inside univ) (by
    intro n hn h
    have he : ¬ F.inside n := fun h' => h (mem_filter.mpr ⟨hn,h'⟩)
    simp only [CellFrame.mask,show ¬ (returnFrame j d hr).inside n from he,if_false,mul_zero])).symm
  apply sum_bij (fun n hn => F.cube n (mem_filter.mp hn).2)
  · intro n hn
    exact mem_filter.mpr ⟨mem_univ _,(frame_on j hr _).mp (F.matches_cube n (mem_filter.mp hn).2)⟩
  · exact fun _ _ _ _ he => F.cube_inj he
  · intro c hc
    obtain ⟨n,hn,he⟩ := F.cube_surj c ((frame_on j hr c).mpr (mem_filter.mp hc).2)
    exact ⟨n,mem_filter.mpr ⟨mem_univ _,hn⟩,he⟩
  intro n hn
  have hh := (mem_filter.mp hn).2
  rw [if_congr (ht n hh).symm rfl rfl,CellFrame.mask,if_pos hh]
  congr 1
  apply prod_congr rfl
  intro A _
  have h := congrArg Int.toNat (F.cube_site n hh A)
  simp only [Int.toNat_natCast] at h
  exact congrArg f h.symm

end
end Liouville.Interval
