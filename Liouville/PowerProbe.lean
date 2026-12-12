import Liouville.ClipPower
namespace Liouville.Generated
open Windows Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section

theorem positive_power (g : ℕ → Rows) {x : Rows} (hx : x ∈ space g) (p : ℕ) :
    (fun n t => x n t ^ (p+1)) ∈ space g := by
  induction p with
  | zero => simpa using hx
  | succ p ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := hx
    refine ⟨.mul u v,?_⟩
    rw [eval,hu,hv]
    funext n t
    exact (pow_succ _ _).symm

namespace Basis
variable (B : Basis) (hm : MertensInput) (d : ℕ → ℕ)

def probe (i m p : ℕ) : space B.g :=
  ⟨_,B.selected_le d i (positive_power _ (seq (B.selected d i) m).property p)⟩

theorem probe_mem (i m p : ℕ) :
    B.inc hm (B.probe d i m p) ∈ B.closedLayer hm (B.levels d) i :=
  subset_closure (show B.inc hm (B.probe d i m p) ∈ ((B.levels d).layer i).map (B.inc hm)
    from ⟨_,positive_power _ (seq (B.selected d i) m).property p,rfl⟩)

theorem probe_unit (i m p : ℕ) : ‖B.inc hm (B.probe d i m p)‖ ≤ 1 := by
  have h := B.dist_uniform hm (B.probe d i m p) 0 (by norm_num : (0:ℝ) ≤ 1)
    (fun n t => by
      change |(seq (B.selected d i) m).val n t ^ (p+1) - 0| ≤ 1
      rw [sub_zero,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (seq_mem _ _ n t))
  rwa [map_zero,dist_zero_right] at h

theorem probe_small (i m p : ℕ) (u v : B.data.W.rows) {ε : ℝ}
    (h : ‖B.target hm d i u - B.data.W.space.inc v‖ < ε) :
    ∀ᶠ n in (along : Filter ℕ),
      |B.data.W.pair (v-u) (B.data.plain hm (B.probe d (i+1) m p)) n| < ε := by
  let z := B.probe d (i+1) m p
  have ho : ⟪B.data.W.space.inc u - B.target hm d i u,
      B.data.embed hm (B.inc hm z)⟫ = 0 :=
    (B.projectTo hm d (i+1)).orth _ (B.probe_mem hm d (i+1) m p)
  have he : B.data.embed hm (B.inc hm z) = B.data.W.space.inc (B.data.plain hm z) :=
    B.data.ordinary_inc hm z
  refine ((B.data.W.reads (v-u) (B.data.plain hm z)).abs).eventually (gt_mem_nhds ?_)
  rw [← B.data.W.space.read,map_sub,← he,← sub_sub_sub_cancel_right
    (B.data.W.space.inc v) (B.data.W.space.inc u) (B.target hm d i u),inner_sub_left,ho,sub_zero]
  apply lt_of_le_of_lt (abs_real_inner_le_norm _ _) _
  rw [B.data.embed_iso,norm_sub_rev]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (B.probe_unit hm d _ _ _)) h

theorem recut (i m : ℕ) (s R : ℚ) :
    ∃ b, ∀ n t, (B.data.plain hm (B.generator d i b)).val n t =
      unitClip ((B.approxRow hm d i m s).val n t / (R:ℝ)) := by
  obtain ⟨b,hb⟩ := (exists_surjective_nat (Formula ℚ)).choose_spec
    (.scale (s/R) (.cut (enumerate m)))
  change enumerate b = _ at hb
  refine ⟨b,fun n t => ?_⟩
  let g := B.selected d i
  let a := B.family.chosen.φ n
  change unitClip (rational g (enumerate b) a t) =
    unitClip ((s:ℝ)*unitClip (rational g (enumerate m) a t) / (R:ℝ))
  rw [hb]
  simp only [rational,eval,Pi.smul_apply,smul_eq_mul,Rat.cast_div]
  congr 1
  ring

end Basis
end
end Liouville.Generated
