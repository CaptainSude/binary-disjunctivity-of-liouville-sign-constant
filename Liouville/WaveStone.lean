import Liouville.WaveSum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
namespace Liouville.Abelian
open Finset
noncomputable section

variable {b : ℕ}

def waveAlg (b : ℕ) : Subalgebra ℝ C(Point b, ℝ) where
  carrier := {f | Waves f}
  mul_mem' := fun hf hg => Waves.mul hf hg
  add_mem' := fun hf hg => Waves.add hf hg
  algebraMap_mem' := fun c => const_wave c
  zero_mem' := const_wave 0
  one_mem' := const_wave 1

theorem wave_separates : (waveAlg b).SeparatesPoints := by
  intro x y hxy
  by_contra hn
  apply hxy
  ext i
  · let f : C(Point b, ℝ) := ⟨fun a => (a i).1,by fun_prop⟩
    have hf : f ∈ waveAlg b := by
      apply one_wave (f := f) ⟨1,Pi.single i 1,0⟩
      intro a
      simp [f,wrap,Wave.val,single_dotProduct]
    exact of_not_not (fun h => hn ⟨f,⟨f,hf,rfl⟩,h⟩)
  · let f : C(Point b, ℝ) := ⟨fun a => (a i).2,by fun_prop⟩
    have hf : f ∈ waveAlg b := by
      apply one_wave (f := f) ⟨1,Pi.single i 1,-(Real.pi/2)⟩
      intro a
      simp [f,wrap,Wave.val,single_dotProduct,← sub_eq_add_neg,Real.cos_sub_pi_div_two]
    exact of_not_not (fun h => hn ⟨f,⟨f,hf,rfl⟩,h⟩)

theorem approximate (F : C(Point b, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (P : Fin m → Wave b), ∀ a,
      |F (wrap a) - ∑ i, (P i).val a| ≤ ε := by
  let box := Set.Icc (-1:ℝ) 1
  have hb : IsCompact (Set.univ.pi (fun _ : Fin b => box ×ˢ box)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)
  obtain ⟨g,hg,ha⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      wave_separates F hb he
  change Waves g at hg
  obtain ⟨I,hI,hi,P,hp⟩ := hg
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,Fintype.card_pos,fun i => P (e i),fun a => ?_⟩
  have hm : wrap a ∈ Set.univ.pi (fun _ : Fin b => box ×ˢ box) :=
    fun i _ => ⟨abs_le.mp (Real.abs_cos_le_one _),abs_le.mp (Real.abs_sin_le_one _)⟩
  rw [Equiv.sum_comp e (fun i => (P i).val a),← hp,abs_sub_comm]
  simpa only [Real.norm_eq_abs] using (ha _ hm).le

end
end Liouville.Abelian
