import Liouville.CountFrequency
namespace Liouville.Residues
open Filter Topology
noncomputable section

def countMoment (a : ℝ) (j x : ℕ) (f : ℕ → ℝ) :=
  meanOn x (fun t => f t * indicator (bandPrimes (radius a x)) j t)

def conditional (a : ℝ) (j x : ℕ) (f : ℕ → ℝ) :=
  countMoment a j x f / fraction a j x

theorem poisson_pos (j : ℕ) : 0 < poisson (Real.log 2) j := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold poisson
  positivity

theorem moment_bound {a : ℝ} {j x : ℕ} (hx : 2 ≤ x) {f : ℕ → ℝ}
    (hf : ∀ t, |f t| ≤ 1) : |countMoment a j x f| ≤ fraction a j x := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  apply (mean_abs hp _).trans
  apply mean_mono hp
  intro t _
  rw [abs_mul]
  unfold indicator event flag
  split <;> simp [hf]

theorem conditional_bound {a : ℝ} {j x : ℕ} (hx : 2 ≤ x) {f : ℕ → ℝ}
    (hf : ∀ t, |f t| ≤ 1) : |conditional a j x f| ≤ 1 := by
  have h := moment_bound (a := a) (j := j) hx hf
  have hp := (abs_nonneg _).trans h
  unfold conditional
  rcases hp.eq_or_lt with he|he
  · simp [← he]
  rw [abs_div,abs_of_pos he,div_le_iff₀ he,one_mul]
  exact h

variable {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ} {j : ℕ} {c : ℝ}

theorem conditional_iff (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) :
    Tendsto (fun n => conditional a j (X n) (g n)) atTop (𝓝 c) ↔
    Tendsto (fun n => countMoment a j (X n) (g n)) atTop (𝓝 (poisson (Real.log 2) j*c)) := by
  have ht := (fraction_limit hm ha hu j).comp hx
  have hp := poisson_pos j
  constructor
  · intro h
    apply (ht.mul h).congr'
    filter_upwards [(tendsto_order.mp ht).1 0 hp] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  · intro h
    simpa only [mul_div_cancel_left₀ _ hp.ne'] using h.div ht hp.ne'

theorem slice_iff (hm : MertensInput) (ha : 0 < a) (hx : Tendsto X atTop atTop) :
    Tendsto (fun n => sliceValue a j (X n) (g n)) atTop (𝓝 c) ↔
    Tendsto (fun n => countMoment a j (X n) (fun t => sign t * g n t)) atTop
      (𝓝 (poisson (Real.log 2) j*c)) := by
  have ht := (independent_limit hm ha j).comp hx
  have hp := poisson_pos j
  constructor
  · intro h
    apply (ht.mul h).congr'
    filter_upwards [(tendsto_order.mp ht).1 0 hp] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  · intro h
    simpa only [mul_div_cancel_left₀ _ hp.ne'] using h.div ht hp.ne'

theorem slice_conditional (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) :
    Tendsto (fun n => sliceValue a j (X n) (g n)) atTop (𝓝 c) ↔
    Tendsto (fun n => conditional a j (X n) (fun t => sign t * g n t)) atTop (𝓝 c) :=
  (slice_iff hm ha hx).trans (conditional_iff hm ha hu hx).symm

end
end Liouville.Residues
