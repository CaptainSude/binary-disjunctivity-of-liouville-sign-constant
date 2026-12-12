import Liouville.GridBudget
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x T : ℕ} {a : ℝ} (s : Finset (Band a x))

def prime (i : s) : ℕ := i.val.val
def weight (i : s) := (bandMass a x)⁻¹ * (1/(prime s i:ℝ))

theorem prime_pos (i : s) : 0 < prime s i := (logBand_mem.mp i.val.property).1.pos

theorem weight_pos (hz : 0 < bandMass a x) (i : s) : 0 ≤ weight s i := by
  unfold weight
  positivity

theorem weight_sum (hz : 0 < bandMass a x) : ∑ i, weight s i ≤ 1 := by
  unfold weight prime
  rw [← mul_sum,inv_mul_le_iff₀ hz,mul_one]
  apply (sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) (fun i => 1/(i.val:ℝ))).symm.le.trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => by positivity)

variable (hx : 2 ≤ x)
def trace (f g : Row) (j : Index x T) (i : s) :=
  (prime s i:ℝ) * (layout hx T).avg j (fun t => f t * liftDiv (prime s i) g t)

theorem trace_sum (f g : Row) (j : Index x T) :
    ∑ i, weight s i * trace s hx f g j i =
      (layout hx T).avg j (fun t => -(f t * groupLift s g t)) := by
  have h (i : s) : weight s i * (prime s i:ℝ) = (bandMass a x)⁻¹ := by
    have hp : (0:ℝ) < prime s i := by exact_mod_cast prime_pos s i
    rw [weight,mul_assoc,one_div,inv_mul_cancel₀ hp.ne',mul_one]
  unfold trace
  simp_rw [← mul_assoc (weight s _) (prime s _:ℝ),h]
  unfold Layout.avg
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mul_sum,← mul_sum]
  unfold prime
  have hsum : (∑ i : s, liftDiv i.val.val g (t+1)) = groupSum s g (t+1) :=
    (sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) (fun i => liftDiv i.val g (t+1))).symm
  rw [hsum,groupLift]
  ring

theorem count_sign (hz : 0 < bandMass a x) (t : ℕ) :
    -(groupLift s (fun _ => 1) t) = |groupLift s (fun _ => 1) t| := by
  symm
  apply abs_of_nonpos
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hz.le))
  exact sum_nonneg fun _ _ => by unfold liftDiv; split <;> norm_num

theorem trace_energy (hz : 0 < bandMass a x) (f : Row) (j : Index x T) :
    ∑ i, weight s i * trace s hx (fun t => f t^2) (fun _ => 1) j i =
      (layout hx T).avg j (fun t => f t^2 * |groupLift s (fun _ => 1) t|) := by
  rw [trace_sum]
  simp only [← count_sign s hz,mul_neg]

end
end Liouville.Interval
