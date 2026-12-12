import Liouville.WindowWitness
namespace Liouville.Generated.Basis
open Windows Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section
variable (P : Basis) (hm : MertensInput) (d : ℕ → ℕ)

def atomAt (i j : ℕ) : space P.g :=
  ⟨_,P.selected_le d i (show P.selected d i j ∈ space (P.selected d i) from ⟨.atom j,rfl⟩)⟩

theorem atom_member (i j : ℕ) :
    P.inc hm (P.atomAt d i j) ∈ P.closedLayer hm (P.levels d) i :=
  subset_closure (show P.inc hm (P.atomAt d i j) ∈ ((P.levels d).layer i).map (P.inc hm)
    from ⟨_,⟨.atom j,rfl⟩,rfl⟩)

theorem atom_unit (i j : ℕ) : ‖P.inc hm (P.atomAt d i j)‖ ≤ 1 := by
  have h := P.dist_uniform hm (P.atomAt d i j) 0 (by norm_num : (0:ℝ) ≤ 1)
    (fun n t => by simpa using P.selected_bound d i j n t)
  rwa [map_zero,dist_zero_right] at h

theorem pairing (i j : ℕ) (u w : P.data.W.rows) :
    |⟪P.data.W.space.inc (u-w),P.data.W.space.inc (P.data.plain hm (P.atomAt d (i+1) j))⟫| ≤
      ‖P.target hm d i u - P.data.W.space.inc w‖ := by
  let z := P.atomAt d (i+1) j
  have ho : ⟪P.data.W.space.inc u - P.target hm d i u,
      P.data.embed hm (P.inc hm z)⟫ = 0 :=
    (P.projectTo hm d (i+1)).orth _ (P.atom_member hm d (i+1) j)
  have he : P.data.embed hm (P.inc hm z) = P.data.W.space.inc (P.data.plain hm z) :=
    P.data.ordinary_inc hm z
  rw [map_sub,← he,← sub_add_sub_cancel (P.data.W.space.inc u) (P.target hm d i u)
    (P.data.W.space.inc w),inner_add_left,ho,zero_add]
  apply (abs_real_inner_le_norm _ _).trans
  rw [P.data.embed_iso]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.atom_unit hm d _ _)

theorem pair_small (i j : ℕ) (u w : P.data.W.rows) {ε : ℝ}
    (h : ‖P.target hm d i u - P.data.W.space.inc w‖ < ε) :
    ∀ᶠ n in (along : Filter ℕ),
      |P.data.W.pair (u-w) (P.data.plain hm (P.atomAt d (i+1) j)) n| < ε := by
  have ht := (P.pairing hm d i j u w).trans_lt h
  rw [P.data.W.space.read] at ht
  exact ((P.data.W.reads _ _).abs).eventually (gt_mem_nhds ht)

end
end Liouville.Generated.Basis
