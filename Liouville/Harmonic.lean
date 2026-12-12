import Liouville.Product

namespace Liouville.Residues
open Finset
variable {P : ℕ} {f : ℕ → ℝ}

theorem shifted_period (hf : ∀ i, f (i+P) = f i) (x : ℕ) :
    ∑ i ∈ range P, f (x+i) = ∑ i ∈ range P, f i := by
  have h := sum_range_add f P x
  simp_rw [Nat.add_comm P _,hf] at h
  rw [sum_range_add] at h
  linarith

theorem prefix_bound (hp : 0 < P) (hf : ∀ i, f (i+P) = f i)
    (hz : ∑ i ∈ range P, f i = 0) (hb : ∀ i, |f i| ≤ 1) (n : ℕ) :
    |∑ i ∈ range n, f i| ≤ P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < P
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      exact (sum_le_sum (s := range n) (fun i _ => hb i)).trans
        (by simpa using (Nat.cast_le.mpr h.le : (n:ℝ) ≤ P))
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [sum_range_add,hz,zero_add]
      simp_rw [Nat.add_comm P _,hf]
      exact ih m (by omega)

theorem weighted (w : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (h : ∀ n, |∑ i ∈ range n, f i| ≤ P) (n : ℕ) :
    |∑ i ∈ range n, w i * f i| ≤ w 0 * P := by
  have eq := sum_range_by_parts w f n
  simp only [smul_eq_mul] at eq
  rw [eq,sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (hn _)]
  have ht := mul_le_mul_of_nonneg_left (h n) (hn (n-1))
  refine (add_le_add ht (abs_sum_le_sum_abs _ _)).trans ?_
  have hs := sum_le_sum (s := range (n-1)) (fun i _ =>
    mul_le_mul_of_nonneg_left (h (i+1)) (sub_nonneg.mpr (hw (Nat.le_succ i))))
  have ha (i : ℕ) : |w (i+1) - w i| = w i - w (i+1) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ i)))]
  simp_rw [abs_mul,ha]
  refine (add_le_add le_rfl hs).trans ?_
  rw [← sum_mul]
  have htel := sum_range_sub w (n-1)
  rw [sum_sub_distrib] at htel
  rw [sum_sub_distrib]
  apply le_of_eq
  linear_combination -(P:ℝ) * htel

/-- For a periodic event, take m to be its complete-period probability.
This bound holds uniformly over all such events, hence controls total variation. -/
theorem harmonic_window (hp : 0 < P) (hf : ∀ i, f (i+P) = f i)
    (m : ℝ) (hz : ∑ i ∈ range P, f i = P * m) (hb : ∀ i, |f i - m| ≤ 1)
    (X Y : ℕ) :
    |(∑ i ∈ Ico X Y, (1/((i:ℝ)+1))*f (i+1)) -
      (∑ i ∈ Ico X Y, 1/((i:ℝ)+1))*m| ≤ (1/((X:ℝ)+1))*P := by
  let w (i : ℕ) := 1/(((X+i:ℕ):ℝ)+1)
  let g (i : ℕ) := f (X+i+1) - m
  have hw : Antitone w := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hab X) 1
  have hg (i : ℕ) : g (i+P) = g i := by
    unfold g
    rw [show X+(i+P)+1 = X+i+1+P by omega,hf]
  have hzero : ∑ i ∈ range P, g i = 0 := by
    unfold g
    rw [sum_sub_distrib]
    simp_rw [show ∀ i, X+i+1 = (X+1)+i from fun i => by omega]
    rw [shifted_period hf,hz,sum_const,card_range,nsmul_eq_mul,sub_self]
  have h := weighted w hw (fun i => by unfold w; positivity)
    (prefix_bound hp hg hzero (fun i => hb _)) (Y-X)
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Finset.sum_mul,← sum_sub_distrib]
  simp_rw [← mul_sub]
  simpa only [w,g,Nat.add_zero] using h

end Liouville.Residues
