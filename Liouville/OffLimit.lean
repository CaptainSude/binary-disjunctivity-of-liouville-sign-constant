import Liouville.OffDiagonal
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

theorem off_bound {a : ℝ} {x : ℕ} (hx : 2 ≤ x) (hr : 0 < radius a x) (j : ℕ)
    {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) {ε : ℝ} (he : 0 < ε)
    (hi : ∀ i l, |countMoment a j x (twoRow a x f i l) -
      independent a j x * meanOn x (twoRow a x f i l)| < ε) :
    |offMoment a x j f - independent a j x * offRow a x f| ≤
      (bandMass a x)^2 * (2*divisionCost a x + ε) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hpos : 0 ≤ divisionCost a x := by unfold divisionCost; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_weights a x)
    (by positivity : 0 ≤ 2*divisionCost a x+ε))
  unfold offMoment offRow
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro l hl
  have hil := (mem_erase.mp hl).1.symm
  have hw : 0 ≤ weightPair a x i l := by unfold weightPair; positivity
  have h := mul_le_mul_of_nonneg_left (hi i l).le hw
  rw [← abs_of_nonneg hw,← abs_mul,abs_of_nonneg hw,mul_sub,
    mul_left_comm _ (independent a j x)] at h
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (pair_change hx hr j hf hil) h)

theorem off_limit (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (j : ℕ)
    {g : ℕ → ℕ → ℝ} (hg : ∀ n t, |g n t| ≤ 1) (hs : StrideBlocks a X g) :
    Tendsto (fun n => offMoment a (X n) j (g n) -
      independent a j (X n)*offRow a (X n) (g n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,ht⟩ := uniform_independence hm ha hu j (by positivity : 0 < ε/2)
  filter_upwards [hx.eventually ht,hs (δ/2) (by positivity),hx.eventually (eventually_ge_atTop 2),
    ((radius_grows ha).comp hx).eventually (eventually_gt_atTop 0),
    (tendsto_order.mp ((bandMass_limit hm ha).comp hx)).2 1 (by linarith [log_two_bounds.2]),
    (tendsto_order.mp ((cost_vanishes ha hu).comp hx)).2 (ε/4) (by positivity)]
    with n hi hnet hX hr hZ hcost
  rw [Real.dist_eq,sub_zero]
  apply (off_bound hX hr j (hg n) (by positivity : 0 < ε/2)
    (fun i l => hi _ (two_unit (hg n) i l) ((hnet i).mul (hnet l) (fun _ => hg n _)))).trans_lt
  have hz : 0 ≤ bandMass a (X n) := by unfold bandMass reciprocal; exact sum_nonneg (fun _ _ => by positivity)
  have h₁ := pow_le_one₀ hz hZ.le (n := 2)
  change divisionCost a (X n) < ε/4 at hcost
  nlinarith [mul_le_mul_of_nonneg_left hcost.le (sq_nonneg (bandMass a (X n))),
    mul_le_mul_of_nonneg_right h₁ he.le]

end
end Liouville.Residues
