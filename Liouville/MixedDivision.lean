import Liouville.VariablePrime
namespace Liouville.Residues
open Filter Finset Topology
noncomputable section
variable {a : ℝ} {x : ℕ}

def crossRow (a : ℝ) (x : ℕ) (g h : ℕ → ℝ) (i : Band a x) (t : ℕ) :=
  g t * h (i.val*t)

def mixedMean (a : ℝ) (x : ℕ) (g h : ℕ → ℝ) :=
  jointMean (bandPrimes (radius a x)) x (x^2) (fun k l => g k * h l)

theorem mixed_row (hx : 2 ≤ x) (hz : 0 < bandMass a x) (g h : ℕ → ℝ) :
    weightedRow a x (crossRow a x g h) = bandMass a x * mixedMean a x g h := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  unfold weightedRow mixedMean jointMean meanOn
  simp_rw [← mul_div_assoc,← sum_div]
  unfold bandMass at hz ⊢
  rw [mul_div_mul_left _ _ hz.ne']
  rfl

theorem mixed_divided (a : ℝ) (x j : ℕ) (g h : ℕ → ℝ) :
    divided a x j (crossRow a x g h) =
    ((j:ℝ)+1)*countMoment a (j+1) x (fun t => down a x j g t * h t) := by
  rw [countMoment,← mean_mul]
  unfold divided meanOn weightedSum
  simp only [← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← mul_sum]
  congr 1
  unfold down downSum
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0),sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  unfold oneTerm liftDiv crossRow bandPrimes
  split
  · rename_i hd
    rw [Nat.mul_div_cancel' hd]
  · simp

variable {X : ℕ → ℕ} {g h : ℕ → ℕ → ℝ}

def StrideBlocks (a : ℝ) (X : ℕ → ℕ) (h : ℕ → ℕ → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i : Band a (X n),
    NetAt (blockLen a (X n)) (fun t => h n (i.val*t)) δ

theorem mixed_limit (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (j : ℕ) (hg : ∀ n t, |g n t| ≤ 1)
    (hh : ∀ n t, |h n t| ≤ 1) (ng : ShortBlocks a X g) (nh : StrideBlocks a X h)
    {b : ℝ} (hl : Tendsto (fun n => mixedMean a (X n) (g n) (h n)) atTop (𝓝 b)) :
    Tendsto (fun n => conditional a (j+1) (X n)
      (fun t => lowerOp a (X n) j (g n) t * h n t)) atTop (𝓝 (-b)) := by
  let F := fun n => crossRow a (X n) (g n) (h n)
  have hf (n : ℕ) (i : Band a (X n)) (t : ℕ) : |F n i t| ≤ 1 := by
    unfold F crossRow
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh n _)).trans (hg n t)
  have hn (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ n in atTop, ∀ i, NetAt (blockLen a (X n)) (F n i) δ := by
    filter_upwards [ng (δ/2) (by positivity),nh (δ/2) (by positivity)] with n h₁ h₂
    exact fun i => h₁.mul (h₂ i) (fun t => hh n _)
  have hz := (bandMass_limit hm ha).comp hx
  have ht := (variable_limit hm ha hu hx j F hf hn).add
    (((independent_limit hm ha j).comp hx).mul (hz.mul hl))
  have hv := (ht.div_const ((j:ℝ)+1)).neg
  apply (conditional_iff hm ha hu hx).mpr
  rw [zero_add] at hv
  rw [poisson_step,show Real.log 2 * poisson (Real.log 2) j / ((j:ℝ)+1) * -b =
    -(poisson (Real.log 2) j * (Real.log 2 * b) / ((j:ℝ)+1)) by ring]
  apply hv.congr'
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    (tendsto_order.mp hz).1 0 (Real.log_pos (by norm_num))] with n hX hZ
  simp only [Function.comp_apply] at hZ
  simp only [Function.comp_apply,F,mixed_row hX hZ,
    sub_add_cancel,mixed_divided]
  rw [mul_div_cancel_left₀ _ (by positivity : (j:ℝ)+1 ≠ 0)]
  simp only [countMoment,meanOn,weightedSum,lowerOp,neg_mul,mul_neg,sum_neg_distrib,neg_div]

end
end Liouville.Residues
