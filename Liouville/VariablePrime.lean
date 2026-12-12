import Liouville.DivisionOperator
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

abbrev Band (a : ℝ) (x : ℕ) := ↥(logBand (radius a x))

def divided (a : ℝ) (x j : ℕ) (F : Band a x → ℕ → ℝ) :=
  ∑ i, meanOn x (oneTerm (bandPrimes (radius a x)) i j (F i))

def weightedRow (a : ℝ) (x : ℕ) (F : Band a x → ℕ → ℝ) :=
  ∑ i, 1/(i.val:ℝ) * meanOn x (F i)

theorem variable_bound {a : ℝ} {x : ℕ} (hx : 2 ≤ x) (hr : 0 < radius a x)
    (j : ℕ) {F : Band a x → ℕ → ℝ} (hf : ∀ i t, |F i t| ≤ 1) {ε : ℝ}
    (hi : ∀ i, |countMoment a j x (F i) - independent a j x * meanOn x (F i)| < ε) :
    |divided a x j F - independent a j x * weightedRow a x F| ≤
      bandMass a x * (divisionCost a x + ε) := by
  unfold divided weightedRow bandMass reciprocal
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (hi i).le (by positivity : 0 ≤ 1/(i.val:ℝ))
  rw [← abs_of_nonneg (by positivity : 0 ≤ 1/(i.val:ℝ)),← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1/(i.val:ℝ)),mul_sub,mul_left_comm _ (independent a j x)] at h
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (prime_change hx hr i j (hf i)) h)

variable {a : ℝ} {X : ℕ → ℕ}

theorem variable_limit (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (j : ℕ) (F : ∀ n, Band a (X n) → ℕ → ℝ)
    (hf : ∀ n i t, |F n i t| ≤ 1)
    (hn : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i, NetAt (blockLen a (X n)) (F n i) δ) :
    Tendsto (fun n => divided a (X n) j (F n) -
      independent a j (X n) * weightedRow a (X n) (F n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,ht⟩ := uniform_independence hm ha hu j (by positivity : 0 < ε/2)
  filter_upwards [hx.eventually ht,hn δ hd,hx.eventually (eventually_ge_atTop 2),
    ((radius_grows ha).comp hx).eventually (eventually_gt_atTop 0),
    ((bandMass_limit hm ha).comp hx).eventually (gt_mem_nhds (by linarith [log_two_bounds.2] :
      Real.log 2 < 1)),(tendsto_order.mp ((cost_vanishes ha hu).comp hx)).2 (ε/2) (by positivity)]
    with n hi hnet hX hr hZ hcost
  rw [Real.dist_eq,sub_zero]
  apply (variable_bound hX hr j (hf n) (fun i => hi _ (hf n i) (hnet i))).trans_lt
  have hpos : 0 ≤ bandMass a (X n) := by unfold bandMass reciprocal; exact sum_nonneg (fun _ _ => by positivity)
  change bandMass a (X n) < 1 at hZ
  change divisionCost a (X n) < ε/2 at hcost
  nlinarith [mul_le_mul_of_nonneg_left hcost.le hpos]

end
end Liouville.Residues
