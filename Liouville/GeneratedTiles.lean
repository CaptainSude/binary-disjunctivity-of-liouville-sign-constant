import Liouville.GeneratedFamily
namespace Liouville.Generated.Basis
open Filter Windows Residues
noncomputable section
variable (P : Basis) (hm : MertensInput)

def inc := (P.data.slices hm).S.inc

theorem cut_dist (x y : space P.g) (hy : y ∈ ball P.g) :
    dist (P.inc hm (P.cut x)) (P.inc hm y) ≤ dist (P.inc hm x) (P.inc hm y) := by
  unfold inc
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub (P.data.slices hm).S.inc,
    ← P.data.plain_iso hm,← P.data.plain_iso hm (x-y)]
  apply P.data.W.norm_mono
  intro n t
  let m := P.family.chosen.φ n
  change |unitClip (x.val m t)-y.val m t| ≤ |x.val m t-y.val m t|
  simpa only [clip_fixed (hy m t)] using clip_lip (x.val m t) (y.val m t)

theorem cut_dist_closed (x : space P.g) {y : (P.data.slices hm).S.H} (hy : y ∈ P.data.K hm) :
    dist (P.inc hm (P.cut x)) y ≤ dist (P.inc hm x) y := by
  refine closure_minimal (s := P.inc hm '' ball P.g)
    (t := {z | dist (P.inc hm (P.cut x)) z ≤ dist (P.inc hm x) z}) ?_
    (isClosed_le (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)) hy
  rintro _ ⟨w,hw,rfl⟩
  exact P.cut_dist hm x w hw

structure Levels where
  layer : ℕ → Submodule ℝ (space P.g)
  base : ∀ x, x ∈ layer 0
  stable : ∀ i x, x ∈ layer i → P.cut x ∈ layer i

variable (T : P.Levels)

def closedLayer (i : ℕ) := ((T.layer i).map (P.inc hm)).topologicalClosure

def source (i : ℕ) := P.inc hm '' ((T.layer i : Set (space P.g)) ∩ ball P.g)

theorem source_bounded (i : ℕ) : P.source hm T i ⊆ (P.data.A hm).G := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx.2,rfl⟩

theorem zero_layer (x : (P.data.slices hm).S.H) : x ∈ P.closedLayer hm T 0 := by
  apply closure_mono _ ((P.data.slices hm).S.dense x)
  rintro _ ⟨y,rfl⟩
  exact Submodule.mem_map.mpr ⟨y,T.base y,rfl⟩

theorem scaled_dense (i : ℕ) :
    (P.closedLayer hm T i : Set (P.data.slices hm).S.H) ⊆
      closure {z | ∃ (r : ℝ) (y : (P.data.slices hm).S.H), y ∈ P.source hm T i ∧ z = r • y} := by
  unfold closedLayer
  rw [Submodule.topologicalClosure_coe,Submodule.map_coe]
  apply closure_mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨C,hC,h⟩ := bounded P.g P.bound x.property
  have hb : C⁻¹ • x ∈ ball P.g := by
    intro n t
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hC]
    exact (inv_mul_le_iff₀ hC).mpr (by simpa using h n t)
  refine ⟨C,_,⟨C⁻¹ • x,⟨(T.layer i).smul_mem C⁻¹ hx,hb⟩,rfl⟩,?_⟩
  rw [← map_smul,smul_inv_smul₀ hC.ne']

theorem bounded_dense (i : ℕ) :
    P.data.K hm ∩ (P.closedLayer hm T i : Set (P.data.slices hm).S.H) ⊆
      closure (P.source hm T i) := by
  rintro y ⟨hy,hm'⟩
  change y ∈ closure (((T.layer i).map (P.inc hm)) : Set _) at hm'
  rw [Submodule.map_coe] at hm'
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hm' ε he
  refine ⟨_,⟨P.cut x,⟨T.stable i x hx,P.cut_mem x⟩,rfl⟩,?_⟩
  rw [dist_comm] at h ⊢
  exact (P.cut_dist_closed hm x hy).trans_lt h

end
end Liouville.Generated.Basis
