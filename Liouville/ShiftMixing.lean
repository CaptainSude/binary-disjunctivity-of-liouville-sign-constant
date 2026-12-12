import Liouville.ShiftIntervals
namespace Liouville.Collision.Graph
open Finset MeasureTheory Filter Topology
noncomputable section

variable {A : Mesh} (G : Graph A)

def tailError (Y : ℝ) (D : ℕ) := 1/(Y^D*Y^D*Y)

def ContinuousMix (D : ℕ) (K ε : ℝ) :=
  ∀ U V, SimpleSet A.Y D U → SimpleSet A.Y D V →
    (∑ k ∈ G.band ×ˢ G.band, volume.real {t : ℝ | t ∈ U ∧ t+shift A.Y k ∈ V}) /
      ((G.band.card:ℝ)^2*A.Y) ≤
        K*(volume.real U/A.Y*(volume.real V/A.Y)) +
        ε*Real.sqrt (volume.real U/A.Y*(volume.real V/A.Y)) + tailError A.Y D

structure Inputs (B d : ℕ) (K ρ κ ε : ℝ) : Prop where
  cells : Fine A B
  colors : (A.V:ℝ) ≤ A.Y^(B+1)
  compatible : G.Colored
  degree : A.Neighbors d
  supply : G.Supply ρ κ
  recorded : ∀ v ∈ A.pairs, A.overlap v = G.avg v
  mixing : G.ContinuousMix (B+1) K ε

variable {B d : ℕ} {K ρ κ ε : ℝ}

theorem upper (h : G.Inputs B d K ρ κ ε) (hy : 1 ≤ A.Y) (hm : A.mesh ≤ 1)
    (hk : 0 ≤ K) (he : 0 ≤ ε) :
    A.Estimates K ε (tailError A.Y (B+1)) := by
  intro e hmem
  rw [h.recorded e hmem]
  apply (h.mixing _ _ (G.simple_paint h.cells hy hm e.1) (G.simple_paint h.cells hy hm e.2)).trans
  have hp := mul_le_mul (G.paint_mass e.1) (G.paint_mass e.2)
    (div_nonneg measureReal_nonneg A.positive.le) (A.mass_nonneg _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hk)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) he)) le_rfl

theorem lower (h : G.Inputs B d K ρ κ ε) (hy : 1 ≤ A.Y)
    (hr : 0 < ρ) (hc : 0 < κ) : A.EdgeCover (ρ*κ/10) := by
  refine ⟨1,ρ*κ/10,fun _ => A.overlap,by simp,fun _ => ?_,?_⟩
  · rw [sum_congr rfl h.recorded]
    exact G.avg_lower h.compatible hr hc hy h.supply
  simp

theorem total_error {D : ℕ} (hc : (A.V:ℝ) ≤ A.Y^D) :
    A.pairs.card*tailError A.Y D ≤ 1/A.Y := by
  have hs := card_le_univ A.pairs
  rw [Fintype.card_prod,Fintype.card_fin] at hs
  have ht : (A.pairs.card:ℝ) ≤ (A.V:ℝ)*A.V := by exact_mod_cast hs
  have hy := A.positive
  have hu : (A.pairs.card:ℝ) ≤ A.Y^D*A.Y^D := ht.trans (by gcongr)
  unfold tailError
  apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/(A.Y^D*A.Y^D*A.Y))).trans
  exact le_of_eq (by field_simp)

def System (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B d : ℕ) (K ρ κ : ℝ) (ε : ℕ → ℝ), 0 < d ∧ 0 < K ∧ 0 < ρ ∧ 0 < κ ∧
    Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ ε i ∧
      ∃ G : Graph (M i), G.Inputs B d K ρ κ (ε i)

theorem System.sequence {M : ℕ → Mesh} (h : System M) : Mesh.MixingSequence M := by
  obtain ⟨hy,hm,B,d,K,ρ,κ,ε,hd,hk,hr,hc,he,hu⟩ := h
  refine ⟨⟨d,K,ρ*κ/10,ε,fun i => tailError (M i).Y (B+1),hd,hk,by positivity,he,?_,?_⟩,hy,hm⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (a := (1:ℝ)) hy)
    · filter_upwards with i
      have := (M i).positive
      unfold tailError
      positivity
    filter_upwards [hu] with i hi
    obtain ⟨_,G,hg⟩ := hi
    exact total_error hg.colors
  filter_upwards [hu,hy.eventually (eventually_ge_atTop 1),hm.eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with i hi hY hm'
  obtain ⟨hp,G,hg⟩ := hi
  exact ⟨hp,hg.degree,G.lower hg hY hr hc,G.upper hg hY hm'.le hk.le hp⟩

end
end Liouville.Collision.Graph
