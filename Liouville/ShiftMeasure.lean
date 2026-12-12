import Liouville.BucketDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
namespace Liouville.Collision.Graph
open Finset MeasureTheory
noncomputable section

variable {A : Mesh} (G : Graph A)

theorem paint_compact (v : Fin A.V) : IsCompact (G.paint v) :=
  A.S.finite_toSet.isCompact_biUnion fun x _ =>
    (A.pieces v x).finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)

theorem meet_compact (k : Pair) (v : Fin A.V × Fin A.V) : IsCompact (G.meet k v) :=
  (G.paint_compact v.1).inter_right ((G.paint_compact v.2).isClosed.preimage
    (continuous_id.add (continuous_const (y := shift A.Y k))))

theorem paint_mass (v : Fin A.V) :
    volume.real (G.paint v) / A.Y ≤ A.mass v := by
  apply div_le_div_of_nonneg_right _ A.positive.le
  apply (measureReal_biUnion_finset_le _ _).trans
  apply sum_le_sum
  intro x hx
  rw [A.length v x hx]
  apply (measureReal_biUnion_finset_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hp := (A.cells x).positive i (A.valid v x hx hi)
  unfold tile Cells.width
  rw [Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

theorem fixed_pair (hc : G.Colored) {k : Pair} (hk : k ∈ G.band ×ˢ G.band) :
    ((G.edges k).card:ℝ)/5 ≤ ∑ v ∈ A.pairs, volume.real (G.meet k v) := by
  have ht : IsCompact (⋃ v ∈ A.pairs, G.meet k v) :=
    A.pairs.finite_toSet.isCompact_biUnion fun v _ => G.meet_compact k v
  have hl := measureReal_mono (μ := volume) (G.cover hc hk) ht.measure_lt_top.ne
  apply le_trans _ (hl.trans (measureReal_biUnion_finset_le _ _))
  rw [measureReal_biUnion_finset (G.no_repeat hk) (fun _ _ => measurableSet_Icc)
    (fun _ _ => isCompact_Icc.measure_lt_top.ne)]
  have he (e : Pair) : volume.real (G.core e) = 1/5 := by
    unfold core
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp only [he,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

def avg (v : Fin A.V × Fin A.V) :=
  (∑ k ∈ G.band ×ˢ G.band, volume.real (G.meet k v))/((G.band.card:ℝ)^2*A.Y)

theorem avg_lower (hc : G.Colored) {ρ κ : ℝ} (hr : 0 < ρ) (hk : 0 < κ)
    (hy : 1 ≤ A.Y) (hs : G.Supply ρ κ) :
    ρ*κ/10 ≤ ∑ v ∈ A.pairs, G.avg v := by
  have hu := sum_le_sum (s := G.band ×ˢ G.band) fun _ h => G.fixed_pair hc h
  rw [← sum_div,sum_comm (s := G.band ×ˢ G.band) (t := A.pairs)] at hu
  have hm : 0 < G.band.card := card_pos.mpr G.populated
  have hp := A.positive
  unfold avg
  rw [← sum_div,le_div_iff₀ (by positivity)]
  apply le_trans _ hu
  change _ ≤ G.totalEdges/5
  linarith only [G.density hr hk hy hs]

end
end Liouville.Collision.Graph
