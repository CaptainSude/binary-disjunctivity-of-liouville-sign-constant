import Liouville.GridWeights
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x T q : ℕ} {a τ : ℝ} (s : Finset (Band a x)) (hx : 2 ≤ x)

theorem total_energy {T : ℕ} (hz : 0 < bandMass a x) (hq : 4 ≤ q)
    (f : Row) (hf : power x q f ≤ residualCost q)
    (hv : power x 2 (groupLift s (fun _ => 1)) ≤ powerCost 2) :
    ∑ j : Index x T, (layout hx T).μ j *
      ∑ i, weight s i * trace s hx (fun t => f t^2) (fun _ => 1) j i ≤ budget q := by
  simp_rw [trace_energy s hx hz]
  apply le_trans _ (weighted_energy hx hq _ _ hf hv)
  exact (layout hx T).dominated _ (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))

theorem total_response (hz : 0 < bandMass a x) (f g : Row) :
    |(layout hx T).integral (fun t => f t * groupLift s g t)| ≤
    ∑ j : Index x T, (layout hx T).μ j * ∑ i, weight s i * |trace s hx f g j i| := by
  unfold Layout.integral
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg ((layout hx T).pos j)]
  apply mul_le_mul_of_nonneg_left _ ((layout hx T).pos j)
  have he := trace_sum s hx f g j
  simp only [Layout.avg,sum_neg_distrib,neg_div] at he
  rw [← abs_neg,Layout.avg,← he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (weight_pos s hz i)]

theorem response_link (ht : 0 < T) (hz : 0 < bandMass a x) (hq : 4 ≤ q)
    (hτ : 0 < τ) (hw : T*(5*(budget q/τ)) ≤ ((x:ℝ)+1)*τ)
    (f g : Row) (hf : power x q f ≤ residualCost q)
    (hv : power x 4 (groupLift s g) ≤ powerCost 4) :
    |meanOn x (fun t => f t * groupLift s g t)| ≤ τ +
    ∑ j : Index x T, (layout hx T).μ j * ∑ i, weight s i * |trace s hx f g j i| := by
  have h := gap_product hx ht hq hτ hw f _ hf hv
  unfold Layout.gap at h
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans
    (add_le_add le_rfl (total_response s hx hz f g))

end
end Liouville.Interval
