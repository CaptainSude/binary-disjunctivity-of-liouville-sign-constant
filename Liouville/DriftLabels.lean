import Liouville.CollisionBridge
namespace Liouville.Collision
open Finset
noncomputable section

variable {C : Cells} {S : Finset ℕ} {z : ℕ → ℤ} {U L ε : ℝ}

structure Drift (C : Cells) (S : Finset ℕ) (z : ℕ → ℤ) (U L ε : ℝ) : Prop where
  valid : S ⊆ C.ids
  loc : ∀ i ∈ S, |C.left i| ≤ 1
  error : ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ Set.Icc (C.left i) (C.right i),
    |((z i:ℝ)-z j) - U*(t-C.left j)| ≤ L*|t-C.left j| + 2*ε

theorem Drift.labels (h : Drift C S z U L ε) (hu : 1 ≤ |U|) (hl : 2*L ≤ |U|)
    (he : ε ≤ 1) (hn : S.Nonempty) :
    ∃ Z : Finset ℤ, (Z.card:ℝ) ≤ 6*|U| ∧ ∀ i ∈ S, z i ∈ Z := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image z hn
  obtain ⟨j,hj,hs⟩ := S.exists_min_image z hn
  refine ⟨Icc (z j) (z i),?_,fun a ha => mem_Icc.mpr ⟨hs a ha,hm a ha⟩⟩
  have hji := hs i hi
  have hb := h.error i hi j hj (C.left i) ⟨le_rfl,(C.positive i (h.valid hi)).le⟩
  have ht : |C.left i-C.left j| ≤ 2 := by
    linarith [abs_sub (C.left i) (C.left j),h.loc i hi,h.loc j hj]
  have ha := abs_sub_abs_le_abs_sub ((z i:ℝ)-z j) (U*(C.left i-C.left j))
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hji))] at ha
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [ha,hb,he,hu,mul_le_mul_of_nonneg_right hl (abs_nonneg (C.left i-C.left j)),
    mul_le_mul_of_nonneg_left ht (abs_nonneg U)]

theorem Drift.fiber (h : Drift C S z U L ε) (hl : 2*L ≤ |U|)
    (he : 0 ≤ ε) (k : ℤ) :
    |U| * (∑ i ∈ S.filter (fun i => z i = k), C.width i) ≤ 4*ε := by
  let T := S.filter (fun i => z i = k)
  rcases T.eq_empty_or_nonempty with ht|ht
  · change |U| * (∑ i ∈ T, C.width i) ≤ _
    rw [ht,sum_empty,mul_zero]
    positivity
  obtain ⟨i,hi,hm⟩ := T.exists_max_image C.right ht
  obtain ⟨j,hj,hs⟩ := T.exists_min_image C.left ht
  obtain ⟨hi',hzi⟩ := mem_filter.mp hi
  obtain ⟨hj',hzj⟩ := mem_filter.mp hj
  have hp := C.positive i (h.valid hi')
  have hji := (hs i hi).trans hp.le
  have hb := h.error i hi' j hj' (C.right i) ⟨hp.le,le_rfl⟩
  rw [hzi,hzj,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hji)] at hb
  have hc := C.capacity (S := T) ((filter_subset _ _).trans h.valid) hji hs hm
  apply (mul_le_mul_of_nonneg_left hc (abs_nonneg U)).trans
  linarith only [hb,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hji)]

theorem Drift.slow (h : Drift C S z U L ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ht : 24*ε < ∑ i ∈ S, C.width i) : |U| ≤ max 1 (2*L) := by
  by_contra! hf
  obtain ⟨hu,hl⟩ := max_lt_iff.mp hf
  have hn : S.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h',sum_empty] at ht
    linarith
  obtain ⟨Z,hZ,hz⟩ := h.labels hu.le hl.le he' hn
  have hb := sum_le_sum (s := Z) fun k _ => h.fiber hl.le he k
  rw [← mul_sum,sum_fiberwise_of_maps_to hz,sum_const,nsmul_eq_mul] at hb
  linarith only [hb,mul_lt_mul_of_pos_left ht (by linarith : 0 < |U|),
    mul_le_mul_of_nonneg_right hZ he]

end
end Liouville.Collision
