import Liouville.ScalarOperators
namespace Liouville
open Filter Windows Topology Residues Finset
noncomputable section

theorem Windows.sequence (W : Windows) {I : Type} [Countable I] (f : I → W.rows) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ i, Tendsto (fun n => W.energy (f i).val (φ n)) atTop (𝓝 (‖W.space.inc (f i)‖^2)) := by
  let F (n : ℕ) (i : I) := W.energy (f i).val n
  let q (i : I) := ‖W.space.inc (f i)‖^2
  have ht : Tendsto F (along : Filter ℕ) (𝓝 q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    unfold q
    rw [W.space.square]
    exact (W.reads _ _).congr fun n => by simp only [F,energy,pair,sq]
  let L := (atTop : Filter ℕ) ⊓ comap F (𝓝 q)
  have hl : (along : Filter ℕ) ≤ L :=
    le_inf (Ultrafilter.of_le atTop) (tendsto_iff_comap.mp ht)
  haveI : L.NeBot := neBot_of_le hl
  obtain ⟨φ,hφ⟩ := L.exists_seq_tendsto
  have hc : Tendsto F L (𝓝 q) := tendsto_iff_comap.mpr inf_le_right
  exact ⟨φ,hφ.mono_right inf_le_left,tendsto_pi_nhds.mp (hc.comp hφ)⟩

namespace ScalarData
variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V) (hm : MertensInput)
  {K : ℕ} {x : (D.slices hm).S.H} (hx : x ∈ (D.A hm).G)
  (c : ∀ n, Band D.a (D.W.X n) → Fin K)
  (hc : ∀ i, Tendsto (fun n => groupMass (bin (c n) i)) atTop (𝓝 (Real.log 2/K)))

include hx hc in
theorem portion_mem (i : Fin K) :
    (fun n => groupLift (bin (c n) i) ((D.A hm).v x n)) ∈ D.W.rows := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht := (size_over_mass D.small).comp D.grows
  have h := ((((bandMass_limit hm D.pos).comp D.grows).inv₀ hp.ne').pow 2).mul
    (((hc i).mul (((D.A hm).norm x hx).add (ht.const_mul 2))).add
      (((hc i).pow 2).mul ((ht.const_mul 4).const_add 1)))
  have aux {u : ℕ → ℝ} {b : ℝ} (h : Tendsto u atTop (𝓝 b)) :
      ∃ C, ∀ᶠ n in atTop, u n ≤ C :=
    ⟨b+1,(h.eventually (gt_mem_nhds (by linarith : b < b+1))).mono fun _ hn => le_of_lt hn⟩
  obtain ⟨C,hC⟩ := aux h
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  apply le_trans _ hn
  simp only [energy,groupLift,mul_pow,neg_sq,mean_mul,Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (group_square_bound (bin (c n) i) (D.W.large n)
    ((D.A hm).bounded x hx n)) (sq_nonneg _)

include hx hc in
def portion (i : Fin K) : D.W.rows := ⟨_,D.portion_mem hm hx c hc i⟩

include hx hc in
theorem portion_sum :
    D.raw hm x = ∑ i, D.W.space.inc (D.portion hm hx c hc i) := by
  have he := D.raw_inc hm ((D.slices hm).reps.pick x)
  rw [(D.slices hm).reps.right x hx] at he
  rw [he,← map_sum]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext n t
  rw [Finset.sum_apply,Finset.sum_apply]
  exact (sum_group_lift (c n) ((D.A hm).v x n) t).symm

end ScalarData
end
end Liouville
