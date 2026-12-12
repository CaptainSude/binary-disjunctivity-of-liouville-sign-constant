import Liouville.CubePieces
namespace Liouville.Interval
open Fit Finset Filter Residues
noncomputable section
variable {a b : ℝ} {D : Catalog} {d : ℕ}

theorem AmbientLaw.cubes (h : AmbientLaw D d) (hd : 0 < d) (ha : 0 < a)
    (hr : ReindexRoom a b d) : CubePieces D d a b := by
  intro i c
  let τ := (tolerance i/12)^(2^d)
  have ht : 0 < τ := by have := tolerance_pos i; unfold τ; positivity
  let δ := min (τ/8) (1/2)
  have he : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/2 := min_le_right _ _
  have hb : 2*δ ≤ τ/4 := by linarith [show δ ≤ τ/8 from min_le_left _ _]
  obtain ⟨n,hn⟩ := exists_nat_gt ((margin d:ℝ)/δ)
  have hm : (margin d:ℝ) ≤ δ*n := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hn).le
  have hn' : 0 < n := by exact_mod_cast (lt_of_le_of_lt (by positivity) hn : (0:ℝ) < n)
  refine ⟨1,⟨D,c,c,cubeCost d,by unfold cubeCost; positivity,h⟩,one_pos,?_⟩
  filter_upwards [return_long ha hr n 1] with x hx
  intro h2 W p f hf r hpos hlt
  have hw : r ≤ W := hlt.le.trans (by
    rw [show W = _ from stop_width a b i x]
    exact Nat.le_mul_of_pos_right _ (width_pos _ _ _ _))
  have hs (l : Band a x) : r*(p l*n) ≤ W := by
    rw [show W = _ from stop_width a b i x]
    apply Nat.mul_le_mul hlt.le
    rw [one_mul] at hx
    exact (Nat.mul_le_mul_right n ((band_le_cap l).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans hx
  exact cube_pieces (p := p) (fun l => (logBand_mem.mp l.property).1.pos)
    h2 hpos hn' hw hs he hu hb hm hd hf

theorem AmbientLaw.pieces (h : AmbientLaw D d) (hd : 0 < d) (ha : 0 < a)
    (hr : ReindexRoom a b d) (prod : D.Products) (h0 : AmbientLaw D 0) :
    PieceLaw D d a b :=
  (h.cubes hd ha hr).pieces prod h0

end
end Liouville.Interval
