import Liouville.MaskedClip
namespace Liouville.Sample
open Residues Finset Filter Topology
noncomputable section
variable {x : ℕ} {δ : ℝ}

theorem mean_bound (hx : 2 ≤ x) {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ δ) :
    |meanOn x f| ≤ δ := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  exact (mean_abs hp _).trans ((mean_mono hp (fun t _ => hf t)).trans_eq (mean_const hp δ))

theorem observe_diff (hx : 2 ≤ x) (a : ℝ) {f g : ℕ → ℝ} (hd : 0 ≤ δ)
    (h : ∀ t, |f t-g t| ≤ δ) (j : Option ℕ) :
    |observe a x f j - observe a x g j| ≤ δ := by
  cases j with
  | none =>
    simp only [observe,← mean_sub]
    exact mean_bound hx h
  | some j =>
    have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
    have hz : 0 ≤ fraction a j x :=
      (abs_nonneg _).trans (moment_bound (a := a) (j := j) hx (f := fun _ => 0) (by simp))
    simp only [observe,conditional,countMoment,← sub_div,← mean_sub]
    rcases hz.eq_or_lt with he|he
    · rw [← he,div_zero,abs_zero]; exact hd
    rw [abs_div,abs_of_pos he,div_le_iff₀ he,fraction,← mean_mul]
    apply (mean_abs hp _).trans
    apply mean_mono hp
    intro t _
    rw [indicator_eq]
    split <;> simp [h]

theorem product_diff {u v w z : ℝ} (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hu : |u-w| ≤ δ) (hz : |v-z| ≤ δ) : |u*v-w*z| ≤ 2*δ := by
  rw [show u*v-w*z = (u-w)*v+w*(v-z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hu)
    ((mul_le_of_le_one_left (abs_nonneg _) hw).trans hz)

theorem joint_bound {I : Type} [Fintype I] (p : I → ℕ) (hx : 2 ≤ x)
    {f : ℕ → ℕ → ℝ} (hd : 0 ≤ δ) (hf : ∀ t u, |f t u| ≤ δ) :
    |jointMean p x (x^2) f| ≤ δ := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hr : 0 ≤ reciprocal p := sum_nonneg fun _ _ => by positivity
  unfold jointMean
  rcases hr.eq_or_lt with he|he
  · rw [← he,zero_mul,div_zero,abs_zero]; exact hd
  rw [abs_div,abs_of_pos (mul_pos he hp),div_le_iff₀ (mul_pos he hp)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [reciprocal,sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  have h := mean_bound hx (f := fun t => f t (p i*t)) (fun t => hf _ _)
  rw [meanOn,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(p i:ℝ)),mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem mixed_diff (a : ℝ) (hx : 2 ≤ x) {f g u v : ℕ → ℝ} (hd : 0 ≤ δ)
    (hg : ∀ t, |g t| ≤ 1) (hu : ∀ t, |u t| ≤ 1)
    (hf : ∀ t, |f t-u t| ≤ δ) (hv : ∀ t, |g t-v t| ≤ δ) :
    |mixedMean a x f g - mixedMean a x u v| ≤ 2*δ := by
  have h := joint_bound (bandPrimes (radius a x)) hx (f := fun t l => f t*g l-u t*v l)
    (by positivity : 0 ≤ 2*δ) (fun t l => product_diff (hg l) (hu t) (hf t) (hv l))
  simpa only [mixedMean,jointMean,weightedSum,mul_sub,sum_sub_distrib,sub_div] using h

theorem lower_diff {f g : ℕ → ℝ} (hf : ∀ t, |f t-g t| ≤ δ) (a : ℝ) (j t : ℕ)
    (h : (univ.filter fun i => bandPrimes (radius a x) i ∣ t).card = j+1) :
    |lowerOp a x j f t-lowerOp a x j g t| ≤ δ := by
  rw [lowerOp,lowerOp,neg_sub_neg,abs_sub_comm]
  simp only [down,← sub_div,downSum,liftDiv,← sum_filter]
  rw [abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+1),div_le_iff₀ (by positivity),
    ← sum_sub_distrib,mul_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [h,nsmul_eq_mul,Nat.cast_succ] using
    (sum_le_card_nsmul (univ.filter fun i => bandPrimes (radius a x) i ∣ t)
      (fun i => |f (t / bandPrimes (radius a x) i) - g (t / bandPrimes (radius a x) i)|)
      δ (fun i _ => hf _))
end
end Liouville.Sample
