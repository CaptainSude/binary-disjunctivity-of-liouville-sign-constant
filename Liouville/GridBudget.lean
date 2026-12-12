import Liouville.EdgeMass
namespace Liouville.Interval
open Fit Finset Residues Filter
noncomputable section
variable {x T q : ℕ} {a τ : ℝ}

def budget (q : ℕ) := 1 + |residualCost q| + |powerCost 2| + |powerCost 4|

theorem budget_pos (q : ℕ) : 0 < budget q := by unfold budget; positivity

theorem fourth (hq : 4 ≤ q) (u : ℝ) : u^4 ≤ 1 + |u|^q := by
  rw [← show |u|^4 = u^4 from by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,pow_mul]]
  rcases le_total |u| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hq).trans (le_add_of_nonneg_left zero_le_one)

theorem weighted_energy (hx : 2 ≤ x) (hq : 4 ≤ q) (f v : Row)
    (hf : power x q f ≤ residualCost q) (hv : power x 2 v ≤ powerCost 2) :
    meanOn x (fun t => f t ^ 2 * |v t|) ≤ budget q := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  apply le_trans (b := 1 + power x q f + power x 2 v)
  · unfold power
    rw [← mean_const hp 1,← mean_add,← mean_add]
    apply mean_mono hp
    intro t _
    nlinarith [fourth hq (f t),sq_nonneg (f t^2-|v t|),sq_nonneg (f t^2),sq_nonneg |v t|]
  unfold budget
  linarith [le_abs_self (residualCost q),le_abs_self (powerCost 2),abs_nonneg (powerCost 4)]

theorem paired_energy (hx : 2 ≤ x) (hq : 4 ≤ q) (f v : Row)
    (hf : power x q f ≤ residualCost q) (hv : power x 4 v ≤ powerCost 4) :
    meanOn x (fun t => (f t * v t)^2) ≤ budget q := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  apply le_trans (b := 1 + power x q f + power x 4 v)
  · unfold power
    rw [← mean_const hp 1,← mean_add,← mean_add]
    apply mean_mono hp
    intro t _
    have e : |v t|^4 = v t^4 := by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,pow_mul]
    rw [e]
    nlinarith [fourth hq (f t),sq_nonneg (f t^2-v t^2),sq_nonneg (f t^2),sq_nonneg (v t^2)]
  unfold budget
  linarith [le_abs_self (residualCost q),le_abs_self (powerCost 4),abs_nonneg (powerCost 2)]

theorem gap_product (hx : 2 ≤ x) (ht : 0 < T) (hq : 4 ≤ q) (hτ : 0 < τ)
    (hw : T*(5*(budget q/τ)) ≤ ((x:ℝ)+1)*τ)
    (f v : Row) (hf : power x q f ≤ residualCost q) (hv : power x 4 v ≤ powerCost 4) :
    |(layout hx T).gap (fun t => f t * v t)| ≤ τ := by
  let R := budget q / τ
  have hr : 0 < R := div_pos (budget_pos _) hτ
  have hg := gap_one hx ht (show 0 ≤ τ/(5*R) by positivity)
    (by rw [← mul_div_assoc,le_div_iff₀ (by positivity)]; exact hw)
  have he : R^2*(5*(τ/(5*R))) = budget q := by
    rw [show R^2*(5*(τ/(5*R))) = R*τ by field_simp]
    exact div_mul_cancel₀ _ hτ.ne'
  apply le_of_mul_le_mul_left _ (show 0 < 2*R by positivity)
  apply ((layout hx T).gap_abs _ R).trans
  have hb := mul_le_mul_of_nonneg_left hg (sq_nonneg R)
  rw [he] at hb
  rw [mul_assoc,show R*τ = budget q from div_mul_cancel₀ _ hτ.ne']
  linarith [paired_energy hx hq f v hf hv]

end
end Liouville.Interval
