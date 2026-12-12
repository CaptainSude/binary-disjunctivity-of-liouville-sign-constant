import Liouville.Corrections

namespace Liouville.Residues
open Finset
noncomputable section
variable {X Y a m : ℕ}

def labels (d : ℕ → Label) (a n : ℕ) : Block a := fun i => d (n+i.val)

def chunks (m a : ℕ) : Block (m*a) ≃ (Fin m → Block a) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Label)).trans
    (Equiv.curry (Fin m) (Fin a) Label)

theorem chunks_labels (d : ℕ → Label) (n : ℕ) (i : Fin m) :
    chunks m a (labels d (m*a) n) i = labels d a (n+a*i.val) := by
  funext j
  change d (n + (j.val + a*i.val)) = d (n + a*i.val + j.val)
  rw [Nat.add_comm j.val, Nat.add_assoc]

theorem chunk_prior (h : 0 < mass X Y) (d : ℕ → Label) (q : Block a → ℝ)
    (hp : ∀ w, 0 < q w) (ht : ∑ w, q w = 1) (m : ℕ) :
    mass X Y * entropy X Y (labels d (m*a)) ≤
      ∑ i : Fin m, weightedSum X Y (fun n => -Real.log (q (labels d a (n+a*i.val)))) := by
  let prior := fun w => ∏ i, q (chunks m a w i)
  have pos (w) : 0 < prior w := prod_pos fun i _ => hp _
  have total : ∑ w, prior w = 1 := by
    unfold prior
    rw [(chunks m a).sum_comp (fun z => ∏ i, q (z i)),
      ← Fintype.prod_sum (κ := fun _ : Fin m => Block a) (fun _ w => q w)]
    simp [ht]
  refine (entropy_prior h _ prior pos total).trans_eq ?_
  unfold weightedSum prior
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [Real.log_prod _ _ (fun _ _ => (hp _).ne'), ← sum_neg_distrib,mul_sum]
  simp_rw [chunks_labels]

theorem chunk_cost (h : 0 < mass X Y) (d : ℕ → Label) (a n : ℕ) :
    |-Real.log (smooth X Y (labels d a) (labels d a n))| ≤
      Real.log 2 + a * Real.log 3 := by
  let w := labels d a
  have hp := smooth_pos X Y w h (w n)
  have hu : smooth X Y w (w n) ≤ 1 :=
    (single_le_sum (f := smooth X Y w) (fun z _ => (smooth_pos X Y w h z).le)
      (mem_univ (w n))).trans_eq (smooth_total X Y w h)
  have hl : ((3:ℝ)^a)⁻¹ / 2 ≤ smooth X Y w (w n) := by
    unfold smooth
    simp only [Block,Label,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    linarith [law_nonneg X Y w h (w n)]
  have hs := Real.log_le_log (by positivity) hl
  rw [Real.log_div (by positivity) (by norm_num),Real.log_inv,Real.log_pow] at hs
  rw [abs_neg, abs_of_nonpos (Real.log_nonpos hp.le hu)]
  change -Real.log (smooth X Y w (w n)) ≤ _
  linarith

theorem shifted_cost {f : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hf : ∀ n, |f n| ≤ C)
    (X Y r B : ℕ) (hr : r ≤ B) :
    weightedSum X Y (fun n => f (n+r)) ≤ weightedSum X Y f +
      (1/((X:ℝ)+1)) * ((2*B:ℕ):ℝ) * C := by
  have h := shift_bound (fun n => f n / C) (fun n => by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    exact hf n) X Y r
  unfold weightedSum at *
  simp only [← mul_div_assoc,← sum_div,← sub_div,abs_div,abs_of_pos hc] at h
  have le := (le_abs_self _).trans ((div_le_iff₀ hc).mp h)
  have hi : ((2*r:ℕ):ℝ) ≤ ((2*B:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hr
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/((X:ℝ)+1))) hc.le
  linarith

/-- A fixed short-block entropy bound controls every multiple of its length.
No stationarity is assumed for the sampled labels. -/
theorem chunk_entropy (h : 0 < mass X Y) (d : ℕ → Label) (a m : ℕ) :
    mass X Y * entropy X Y (labels d (m*a)) ≤
      m * (mass X Y * (entropy X Y (labels d a) + Real.log 2) +
        1/((X:ℝ)+1) * ((2*(m*a):ℕ):ℝ) * (Real.log 2 + a * Real.log 3)) := by
  let w := labels d a
  let f := fun n => -Real.log (smooth X Y w (w n))
  have hc : 0 < Real.log 2 + a * Real.log 3 :=
    add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have hs := smooth_cost X Y w h 1
  simp only [Nat.cast_one,div_one] at hs
  refine (chunk_prior h d _ (smooth_pos X Y w h) (smooth_total X Y w h) m).trans ?_
  have hcst (z : ℝ) : (m:ℝ) * z = ∑ _ : Fin m, z := by simp
  rw [hcst]
  apply sum_le_sum
  intro i _
  have hr : a*i.val ≤ m*a := by rw [Nat.mul_comm a]; exact Nat.mul_le_mul_right a i.isLt.le
  exact (shifted_cost (f := f) hc (chunk_cost h d a) X Y _ _ hr).trans
    (add_le_add_right hs _)

def chunkBound (X Y : ℕ) (d : ℕ → Label) (a m : ℕ) :=
  (m:ℝ) * (entropy X Y (labels d a) + Real.log 2 +
    (1/((X:ℝ)+1) * ((2*(m*a):ℕ):ℝ) * (Real.log 2 + a * Real.log 3)) / mass X Y)

theorem chunks_bound (h : 0 < mass X Y) (d : ℕ → Label) {B a m : ℕ} (he : B = m*a) :
    entropy X Y (labels d B) ≤ chunkBound X Y d a m := by
  subst B
  apply le_of_mul_le_mul_left _ h
  refine (chunk_entropy h d a m).trans_eq ?_
  unfold chunkBound
  conv_rhs => rw [mul_left_comm (mass X Y),mul_add (mass X Y),mul_div_cancel₀ _ h.ne']

end
end Liouville.Residues
