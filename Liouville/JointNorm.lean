import Liouville.ArrayExtension
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section
variable {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ}

theorem row_one (a : ℝ) (x : ℕ) (f : ℕ → ℝ) :
    divided a x 0 (fun i t => f (i.val*t)) = countMoment a 1 x f := by
  unfold divided countMoment meanOn weightedSum
  simp only [← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← mul_sum]
  congr 1
  unfold oneTerm
  rw [← sum_mul,indicator_eq]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    have hd := (mem_filter.mp (show i ∈ _ from hi.symm ▸ mem_singleton_self i)).2
    unfold liftDiv
    rw [← sum_filter,hi,sum_singleton]
    unfold bandPrimes at *
    dsimp only
    rw [Nat.mul_div_cancel' hd]
  · simp

theorem weighted_joint {x : ℕ} (hz : 0 < bandMass a x) (f : ℕ → ℝ) :
    weightedRow a x (fun i t => f (i.val*t)) = bandMass a x *
      jointMean (bandPrimes (radius a x)) x (x^2) (fun _ t => f t) := by
  unfold weightedRow jointMean meanOn
  simp_rw [← mul_div_assoc,← sum_div]
  unfold bandMass at hz ⊢
  rw [mul_div_mul_left _ _ hz.ne']
  rfl

theorem joint_right (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1)
    (ng : ShortBlocks a X g) (nh : StrideBlocks a X g)
    {b : ℝ} (hl : Tendsto (fun n => meanOn (X n) (g n)) atTop (𝓝 b)) :
    Tendsto (fun n => jointMean (bandPrimes (radius a (X n))) (X n) (X n^2) (fun _ t => g n t))
      atTop (𝓝 b) := by
  have h₀ := (independent_limit hm ha 0).comp hx
  have hz := (bandMass_limit hm ha).comp hx
  have h₁ := (conditional_iff hm ha hu hx).mp (ng.condition hm ha hu hx hg 1 hl)
  have hv := variable_limit hm ha hu hx 0 (fun n i t => g n (i.val*t))
    (fun n i t => hg _ _) nh
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht := (h₁.sub hv).div (h₀.mul hz) (mul_pos (poisson_pos 0) hp).ne'
  have he : poisson (Real.log 2) 1 * b / (poisson (Real.log 2) 0 * Real.log 2) = b := by
    have h := poisson_pos 0
    rw [poisson_step _ 0,Nat.cast_zero,zero_add,div_one]
    field_simp
  rw [sub_zero,he] at ht
  apply ht.congr'
  filter_upwards [(tendsto_order.mp h₀).1 0 (poisson_pos 0),(tendsto_order.mp hz).1 0 hp]
    with n hn hZ
  simp only [Function.comp_apply] at hn hZ
  simp only [Function.comp_apply,Pi.div_apply,row_one,weighted_joint hZ,sub_sub_cancel]
  field_simp

theorem joint_left (hm : MertensInput) (ha : 0 < a) (hx : Tendsto X atTop atTop)
    {b : ℝ} (hl : Tendsto (fun n => meanOn (X n) (g n)) atTop (𝓝 b)) :
    Tendsto (fun n => jointMean (bandPrimes (radius a (X n))) (X n) (X n^2) (fun t _ => g n t))
      atTop (𝓝 b) := by
  apply hl.congr'
  filter_upwards [(tendsto_order.mp ((bandMass_limit hm ha).comp hx)).1 0
    (Real.log_pos (by norm_num))] with n hn
  simp only [Function.comp_apply,bandMass,reciprocal] at hn
  unfold jointMean meanOn reciprocal
  rw [← sum_mul,mul_div_mul_left _ _ hn.ne']

end
end Liouville.Residues
