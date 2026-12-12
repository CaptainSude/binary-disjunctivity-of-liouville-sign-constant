import Liouville.StrideTrace
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {a ε C : ℝ} {x T d : ℕ}

def SmoothDirect (d L : ℕ) (g : Row) (ε C : ℝ) :=
  ∀ f : Fin L → ℝ, |corr f g| ≤ ε * ((∑ i, |f i|)/(L:ℝ)) + C * gauge d f

def Direct (d L : ℕ) (g : Row) (ε C : ℝ) :=
  ∀ f : Fin L → ℝ, |corr f g| ≤ ε * (1 + (∑ i, f i^2)/(L:ℝ)) + C * gauge d f

theorem abs_energy {L : ℕ} (f : Fin L → ℝ) :
    ((∑ i, |f i|)/(L:ℝ)) ≤ 1 + ((∑ i, f i ^ 2)/(L:ℝ)) := by
  by_cases h : L = 0
  · simp [h]
  have hn : (0:ℝ) < L := by positivity
  rw [← div_self hn.ne',← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  have he (i : Fin L) : |f i| ≤ 1 + f i^2 := by nlinarith [sq_abs (f i),sq_nonneg (|f i|-1)]
  simpa [sum_add_distrib] using sum_le_sum (s := univ) fun i _ => he i

def gridNorm (d : ℕ) (j : Index x T) (p : ℕ) (f : Row) := gauge d (subrow j p f)

theorem direct_trace (s : Finset (Band a x)) (hx : 2 ≤ x) (hd : 0 < d)
    (he : 0 < ε) (hc : 0 ≤ C) (j : Index x T) (i : s) (hpt : prime s i ≤ T)
    (f g : Row) (h : Direct d (size j (prime s i)) (shiftRow j (prime s i) g) (ε/2) C) :
    |trace s hx f g j i| ≤ ε * (1 + trace s hx (fun t => f t^2) (fun _ => 1) j i) +
      (2*C)*gridNorm d j (prime s i) f := by
  let p := prime s i
  let v := subrow j p f
  let E := (∑ n, v n ^ 2)/(size j p:ℝ)
  have hE : 0 ≤ E := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hr : 0 ≤ ratio j p := by unfold ratio; positivity
  have hb : ratio j p ≤ 2 := ratio_le (prime_pos s i) hpt j
  have heq : trace s hx (fun t => f t^2) (fun _ => 1) j i = ratio j p * E := by
    rw [trace_eq]
    simp [corr,shiftRow,subrow,E,v,p]
  rw [heq,trace_eq,abs_mul,abs_of_nonneg hr]
  apply (mul_le_mul_of_nonneg_left (h v) hr).trans
  rw [mul_add]
  apply add_le_add
  · change ratio j p * (ε/2 * (1+E)) ≤ _
    nlinarith [mul_nonneg hr hE,mul_nonneg he.le (mul_nonneg hr hE)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hc) (gauge_pos hd _)

end
end Liouville.Interval
