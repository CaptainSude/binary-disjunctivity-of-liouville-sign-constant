import Liouville.PrefixLow
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

open Explicit
variable {χ : DirichletCharacter ℂ q}

theorem Estimate.approx (h : Estimate χ) (hq : 0 < q) : Approximation χ := by
  obtain ⟨b,hb⟩ := h.zero hq
  refine ⟨‖b‖,?_⟩
  intro ε he
  obtain ⟨R,hR⟩ := eventually_atTop.1 (low hb (by positivity : 0 ≤ 8/ε) he)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.saving (half_pos he))
  refine ⟨R+T+1,?_⟩
  intro v
  rcases le_total |v| (8/ε) with hv|hv
  · exact ⟨b,le_rfl,fun y hy _ => hR y (by omega) v hv⟩
  refine ⟨0,by simp,?_⟩
  intro y hy hl
  have hn : 1 ≤ (y:ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have ht := hT y (by omega) v hl
  have hw : 1/(1+|v|) ≤ ε/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ he).mp hv]
  have hm : ‖pole χ * main ((y:ℝ)+1) v‖ ≤ ε/2*y := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pole_bound χ)).trans
    apply (main_norm (by positivity) v).trans
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*((y:ℝ)+1) by positivity),
      mul_le_mul_of_nonneg_right hn he.le]
  simp only [errorTerm,zero_mul,add_zero]
  have hg := norm_sub_le (partialSum (signed χ v) y + pole χ * main ((y:ℝ)+1) v)
    (pole χ * main ((y:ℝ)+1) v)
  rw [add_sub_cancel_right] at hg
  exact hg.trans ((add_le_add ht hm).trans (le_of_eq (by ring)))

theorem FormulaInput.cancellation (h : FormulaInput) : PrefixInput :=
  prefix_input (fun q hq χ => (h q hq χ).approx hq)
end
end Liouville.Prefix

namespace Liouville
open Filter Residues Residues.Cyclic OrbitPredictor Sliding Interval Collision

theorem disjunctive_of_formula_catalogs (odd : OddInput) (h : Prefix.FormulaInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ LatticeSieveCatalogs (ChartClass eligible)) :
    Disjunctive number :=
  disjunctive_of_dirichlet_catalogs odd h.trivial h.all h.cancellation inputs

end Liouville
