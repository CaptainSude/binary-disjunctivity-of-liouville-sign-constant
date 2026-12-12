import Liouville.OneDivision
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

def lowerOp (a : ℝ) (x j : ℕ) (g : ℕ → ℝ) (t : ℕ) := -down a x j g t

theorem lower_sign (a : ℝ) (x j : ℕ) (g : ℕ → ℝ) {t : ℕ} (ht : 0 < t) :
    sign t * lowerOp a x j g t = down a x j (fun m => sign m * g m) t := by
  unfold lowerOp down downSum
  rw [← neg_div,← mul_div_assoc,mul_neg,mul_sum,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  let p := bandPrimes (radius a x) i
  have hp : Nat.Prime p := (logBand_mem.mp i.property).1
  unfold liftDiv
  by_cases hd : p ∣ t
  · have hq := Nat.div_pos (Nat.le_of_dvd ht hd) hp.pos
    have he := sign_prime_mul hp hq.ne'
    rw [Nat.mul_div_cancel' hd] at he
    rw [if_pos hd,if_pos hd,he,neg_mul,neg_neg]
  · rw [if_neg hd,if_neg hd,mul_zero,neg_zero]

theorem lower_square (a : ℝ) (x j : ℕ) (g : ℕ → ℝ) (t : ℕ) :
    (lowerOp a x j g t)^2 * indicator (bandPrimes (radius a x)) (j+1) t ≤
      down a x j (fun m => g m ^ 2) t * indicator (bandPrimes (radius a x)) (j+1) t := by
  rw [indicator_eq]
  split
  · rename_i h
    let p := bandPrimes (radius a x)
    let s := univ.filter (fun i => p i ∣ t)
    have hh := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => g (t / p i))
    have he : s.card = j+1 := h
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he,Nat.cast_succ] at hh
    rw [mul_one,mul_one,lowerOp,neg_sq,down,down,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    unfold downSum liftDiv
    simp only [← sum_filter]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (j:ℝ)+1)).trans_eq
      (by unfold s p; ring)
  · simp

variable {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ}

theorem lower_sign_limit (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1) {j : ℕ} {b : ℝ}
    (hl : Tendsto (fun n => conditional a j (X n) (fun t => sign t * g n t)) atTop (𝓝 b)) :
    Tendsto (fun n => conditional a (j+1) (X n)
      (fun t => sign t * lowerOp a (X n) j (g n) t)) atTop (𝓝 b) := by
  have hf (n t : ℕ) : |sign t * g n t| ≤ 1 := by rw [abs_mul,sign_abs,one_mul]; exact hg n t
  apply (down_limit hm ha hu hx hf hl).congr
  intro n
  unfold conditional countMoment meanOn weightedSum
  simp_rw [lower_sign a (X n) j (g n) (Nat.succ_pos _)]

theorem lower_square_bound (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1) {j : ℕ} {b : ℝ}
    (hl : Tendsto (fun n => conditional a j (X n) (fun t => g n t ^ 2)) atTop (𝓝 b))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, conditional a (j+1) (X n)
      (fun t => (lowerOp a (X n) j (g n) t)^2) < b + ε := by
  have hf (n t : ℕ) : |g n t ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hg n t)
  have ht := down_limit hm ha hu hx hf hl
  filter_upwards [(tendsto_order.mp ht).2 (b+ε) (by linarith),
    hx.eventually (eventually_ge_atTop 2),
    (tendsto_order.mp ((fraction_limit hm ha hu (j+1)).comp hx)).1 0 (poisson_pos _)]
    with n hn hX hp
  apply lt_of_le_of_lt _ hn
  exact div_le_div_of_nonneg_right (mean_mono (by linarith [harm_lower hX])
    (fun t _ => lower_square a (X n) j (g n) t)) hp.le

end
end Liouville.Residues
