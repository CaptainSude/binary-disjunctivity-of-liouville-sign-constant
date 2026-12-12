import Liouville.ProjectionScore
namespace Liouville
open Windows Filter Topology Residues
noncomputable section
namespace Generated.Basis
variable (B : Basis) (hm : MertensInput) (d : ℕ → ℕ)

def approxRow (i m : ℕ) (r : ℚ) :=
  (r : ℝ) • B.data.plain hm (B.generator d i m)

theorem target_dense (i : ℕ) (u : B.data.W.rows) {δ : ℝ} (hd : 0 < δ) :
    ∃ m r, ‖B.target hm d i u - B.data.W.space.inc (B.approxRow hm d (i+1) m r)‖ < δ := by
  let y := (B.projectTo hm d (i+1)).proj (B.data.W.space.inc u)
  have hy : y ∈ B.closedLayer hm (B.levels d) (i+1) :=
    (B.projectTo hm d (i+1)).mem _
  obtain ⟨_,⟨s,_,⟨m,rfl⟩,rfl⟩,hs⟩ := Metric.mem_closure_iff.mp
    (B.sample_scaled hm d (i+1) hy) (δ/2) (half_pos hd)
  let z := B.inc hm (B.generator d (i+1) m)
  have hc : Continuous (fun a : ℝ => a • z) := continuous_id.smul continuous_const
  have hq : s • z ∈ closure ((fun a : ℝ => a • z) '' Set.range Rat.cast) :=
    image_closure_subset_closure_image hc ⟨s,Rat.denseRange_cast s,rfl⟩
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hr⟩ := Metric.mem_closure_iff.mp hq (δ/2) (half_pos hd)
  refine ⟨m,r,?_⟩
  have he : B.data.embed hm z = B.data.W.space.inc (B.data.plain hm (B.generator d (i+1) m)) :=
    B.data.ordinary_inc hm _
  rw [approxRow,map_smul,← he,← map_smul,target,← map_sub,B.data.embed_iso,← dist_eq_norm]
  exact (dist_triangle y (s • z) ((r:ℝ) • z)).trans_lt ((add_lt_add hs hr).trans_eq (add_halves _))

end Generated.Basis

namespace OrbitPredictor.TestMenus
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    {M : TestMenus P.a (X ∘ S.φ)} {L : P.Library hx S}

theorem Captures.uniform (h : M.Captures L) (hm : MertensInput) (i m K : ℕ) (j : Fin (K+1))
    {δ : ℝ} (hd : 0 < δ) :
    let B := L.atoms.basis hx
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    ∃ b r, let w := B.approxRow hm L.depth (i+1) b r
           ‖B.target hm L.depth i u - B.data.W.space.inc w‖ < δ ∧
      ∀ c, ∀ᶠ n in (along : Filter ℕ), ∀ g ∈ M.menu (i+1) c (B.family.chosen.φ n),
        score (B.data.W.X n) ((u-w).val n) g < δ := by
  intro B u
  obtain ⟨b,r,hr⟩ := B.target_dense hm L.depth i u (half_pos hd)
  let w := B.approxRow hm L.depth (i+1) b r
  refine ⟨b,r,hr.trans (half_lt_self hd),fun c => ?_⟩
  let q : Query := ⟨i,m,b,r,K,j,c⟩
  obtain ⟨l,hl⟩ := h q
  have he := ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
    B.family.chosen.mono.tendsto_atTop).mono_left (Ultrafilter.of_le atTop)).eventually
      (gt_mem_nhds (half_pos hd))
  filter_upwards [B.pair_small hm L.depth i l u w hr,he] with n hn hn'
  intro g hg
  exact (hl (B.family.chosen.φ n) g hg).trans_lt ((add_lt_add hn hn').trans_eq (add_halves _))

end OrbitPredictor.TestMenus
end
end Liouville
