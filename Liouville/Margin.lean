import Liouville.Progressions
import Liouville.Robust
import Liouville.Threshold

namespace Liouville.Residues
open Filter Topology Finset Classical
noncomputable section

def forecast (η p : ℝ) : Label := if p < η then 2 else if 1-p < η then 1 else 0

/-- p is the estimated probability of sign +1. -/
def risk (η p : ℝ) := if p < η then p else if 1-p < η then 1-p else 0

def predictions (A : ℕ → ℕ → ℝ) (η : ℝ) : Marks := fun n j => forecast η (A n j)

def expectedRisk (x : ℕ) (η : ℝ) (a : ℕ → ℝ) :=
  weightedSum x (x^2) (fun j => risk η (a j)) / mass x (x^2)

theorem risk_bound {x : ℕ} (hp : 0 < mass x (x^2)) {η : ℝ} (he : 0 < η) (a : ℕ → ℝ) :
    expectedRisk x η a ≤ η := by
  apply (div_le_iff₀ hp).mpr
  unfold weightedSum mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm η]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [risk]
  split_ifs <;> linarith

variable {X : ℕ → ℕ}

def Honest.allowance (S : StableWindows X) {d : Honest X}
    (hd : Honest.value S d = Honest.best S) {ε : ℝ} (he : 0 < ε) :=
  (Honest.robust S hd he).choose

theorem calibrated_leakage (S : StableWindows X) {d : Honest X}
    (hd : Honest.value S d = Honest.best S) {ε : ℝ} (he : 0 < ε)
    {η : ℝ} (hp : 0 < η) (hs : η < Honest.allowance S hd he)
    (A : ℕ → ℕ → ℝ) (ha : PastApprox X (predictions A η))
    (hc : Tendsto (fun n => errors X (predictions A η) n -
      expectedRisk (X n) η (A n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, leakage (X n) (predictions A η n) (d.tape n) < ε := by
  apply (Honest.robust S hd he).choose_spec.2 _ ha
  filter_upwards [S.positive,(tendsto_order.mp hc).2 _ (sub_pos.mpr hs)] with n hn h
  change errors X (predictions A η) n ≤ Honest.allowance S hd he
  linarith [risk_bound hn hp (A n)]

def orient (b : Bool) (d : Label) : Option Bool :=
  if d = 0 then none else if d = 1 then some b else some (!b)

theorem oriented_loss (b : Bool) (d : Label) (p η : ℝ) (hs : η < 1/2) :
    flag ((if b then p else 1-p) < η ∧ orient b d ≠ some false) +
    flag (1 - (if b then p else 1-p) < η ∧ orient b d ≠ some true) =
    omitted (forecast η p) d := by
  cases b <;> fin_cases d <;>
    norm_num [orient,flag,omitted,forecast,Label] <;>
    split_ifs <;> first | norm_num1; done | grind

end
end Liouville.Residues
