import Liouville.MalcevModel

namespace Liouville
open Filter Finset Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision
noncomputable section

def IndicatorSchedule.approx (D : IndicatorSchedule) : Approximation Malcev where
  A ε := D.chart ⌈1/ε⌉₊
  ok _ _ := D.model _
  paths _ _ := D.populated _
  K ε := D.bound ⌈1/ε⌉₊
  nonneg _ _ := D.nonnegative _

theorem IndicatorSchedule.allowed {D : IndicatorSchedule} {T : ℕ} {b : ℕ → Bool}
    (h : D.reads T b) : D.approx.allowed T b := by
  intro ε he
  let j := ⌈1/ε⌉₊
  have hj : 0 < (j:ℝ) := lt_of_lt_of_le (by positivity : 0 < 1/ε) (Nat.le_ceil _)
  have hh : 1/(j:ℝ) ≤ ε := by
    rw [div_le_iff₀ hj,mul_comm]
    exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  obtain ⟨g,hg,ht⟩ := h j (Nat.cast_pos.mp hj)
  exact ⟨g,hg,ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 2) (Nat.cast_nonneg T))⟩

theorem IndicatorInverse.charts {k : ℕ} (h : IndicatorInverse k) : ChartInverse k Malcev := by
  intro δ hd
  obtain ⟨c,hc,D,hD⟩ := h δ hd
  refine ⟨c,hc,D.approx,?_⟩
  filter_upwards [hD] with T ht
  intro N hn hp hl hu f hf h
  obtain ⟨b,hb,he⟩ := ht N hn hp hl hu f hf h
  exact ⟨b,IndicatorSchedule.allowed hb,he⟩

theorem disjunctive_of_malcev (odd : OddInput) (h : Prefix.FormulaInput)
    (dense : ∀ k ≥ 4, DenseInput k) (inverse : ∀ k ≥ 4, IndicatorInverse k)
    (geometry : LatticeSieveCatalogs (ChartClass Malcev)) :
    Disjunctive number :=
  disjunctive_of_formula_catalogs odd h fun k hk =>
    ⟨dense k hk,Malcev,(inverse k hk).charts,geometry⟩

end
end Liouville
