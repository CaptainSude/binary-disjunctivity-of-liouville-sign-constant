import Liouville.OrdinaryPair
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def rawLift (a : ℝ) (x : ℕ) (g : ℕ → ℝ) (t : ℕ) :=
  -(bandMass a x)⁻¹ * downSum (bandPrimes (radius a x)) g t

theorem ordinary_expansion (a : ℝ) (x : ℕ) (g : ℕ → ℝ) :
    meanOn x (fun t => (rawLift a x g t)^2) = ((bandMass a x)⁻¹)^2 *
      (meanOn x (downSum (bandPrimes (radius a x)) (fun m => g m ^ 2)) + ordinaryOff a x g) := by
  simp only [rawLift,mul_pow,neg_sq]
  rw [mean_mul]
  have he (t : ℕ) : (downSum (bandPrimes (radius a x)) g t)^2 =
      downSum (bandPrimes (radius a x)) (fun m => g m ^ 2) t +
      ∑ i : Band a x, ∑ l ∈ univ.erase i, twoLift a x g i l t := by
    unfold downSum
    rw [expand_square]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold liftDiv
    split <;> simp
  simp_rw [he,mean_add,mean_finset]
  rfl

variable {a : ℝ} {X : ℕ → ℕ} {g h : ℕ → ℕ → ℝ}

theorem raw_cross_error (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1) (hh : ∀ n t, |h n t| ≤ 1) :
    Tendsto (fun n => meanOn (X n) (fun t => downSum (bandPrimes (radius a (X n))) (g n) t * h n t) -
      weightedRow a (X n) (crossRow a (X n) (g n) (h n))) atTop (𝓝 0) := by
  have ht := ((bandMass_limit hm ha).mul ((size_over_mass hu).const_mul 2)).comp hx
  rw [mul_zero,mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => abs_nonneg _
  filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
  exact raw_cross a hn (hg n) (hh n)

theorem raw_mixed_limit (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1) (hh : ∀ n t, |h n t| ≤ 1)
    {b : ℝ} (hl : Tendsto (fun n => mixedMean a (X n) (g n) (h n)) atTop (𝓝 b)) :
    Tendsto (fun n => meanOn (X n) (fun t => rawLift a (X n) (g n) t * h n t)) atTop (𝓝 (-b)) := by
  have hz := (bandMass_limit hm ha).comp hx
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht := (hz.inv₀ hp.ne').neg.mul ((raw_cross_error hm ha hu hx hg hh).add (hz.mul hl))
  rw [zero_add,neg_mul,inv_mul_cancel_left₀ hp.ne'] at ht
  apply ht.congr'
  filter_upwards [hx.eventually (eventually_ge_atTop 2),(tendsto_order.mp hz).1 0 hp]
    with n hn hZ
  simp only [Function.comp_apply] at hZ
  simp only [Function.comp_apply,mixed_row hn hZ,sub_add_cancel,rawLift,mul_assoc,mean_mul]

theorem raw_diag_limit (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1)
    {b : ℝ} (hl : Tendsto (fun n => meanOn (X n) (g n)) atTop (𝓝 b)) :
    Tendsto (fun n => meanOn (X n) (downSum (bandPrimes (radius a (X n))) (g n))) atTop
      (𝓝 (Real.log 2*b)) := by
  have ht := (raw_cross_error hm ha hu hx hg (h := fun _ _ => 1) (by simp)).add
    (((bandMass_limit hm ha).comp hx).mul hl)
  rw [zero_add] at ht
  apply ht.congr
  intro n
  have he (i : Band a (X n)) : crossRow a (X n) (g n) (fun _ => 1) i = g n := by
    funext t; simp [crossRow]
  simp only [Function.comp_apply,weightedRow,he,mul_one,bandMass,reciprocal,
    bandPrimes,← sum_mul,sub_add_cancel]

end
end Liouville.Residues
