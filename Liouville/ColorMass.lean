import Liouville.ModeBridge
namespace Liouville.Collision
open Finset
noncomputable section

variable {V : ℕ} {E : Finset (Fin V × Fin V)} {m : Fin V → ℝ} {D : ℝ}

theorem marginal (hm : ∀ v, 0 ≤ m v) (ht : ∑ v, m v ≤ 1) (hd : 0 ≤ D)
    (hg : ∀ v, ((E.filter fun e => e.1 = v).card : ℝ) ≤ D) :
    ∑ e ∈ E, m e.1 ≤ D := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := Prod.fst) (fun _ _ => mem_univ _)]
  apply le_trans _ (mul_le_of_le_one_right hd ht)
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  calc
    _ = ∑ _e ∈ E.filter (fun e => e.1 = v), m v :=
      sum_congr rfl fun _ he => congrArg m (mem_filter.mp he).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hg v) (hm v)

theorem root_sum (hm : ∀ v, 0 ≤ m v) (ht : ∑ v, m v ≤ 1) (hd : 0 ≤ D)
    (hg : ∀ v, ((E.filter fun e => e.1 = v).card : ℝ) ≤ D)
    (hs : ∀ e ∈ E, e.swap ∈ E) :
    ∑ e ∈ E, Real.sqrt (m e.1 * m e.2) ≤ D := by
  have he : ∑ e ∈ E, m e.2 = ∑ e ∈ E, m e.1 :=
    sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) hs hs
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hb : ∀ e ∈ E, 2*Real.sqrt (m e.1*m e.2) ≤ m e.1+m e.2 := by
    intro e _
    rw [Real.sqrt_mul (hm _)]
    nlinarith [Real.sq_sqrt (hm e.1),Real.sq_sqrt (hm e.2),
      sq_nonneg (Real.sqrt (m e.1) - Real.sqrt (m e.2))]
  have hu := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,he] at hu
  linarith only [hu,marginal hm ht hd hg]

theorem large_color {K ε r τ : ℝ} {a : Fin V × Fin V → ℝ}
    (hm : ∀ v, 0 ≤ m v) (ht : ∑ v, m v ≤ 1) (hd : 0 ≤ D)
    (hg : ∀ v, ((E.filter fun e => e.1 = v).card : ℝ) ≤ D)
    (hs : ∀ e ∈ E, e.swap ∈ E) (hk : 0 ≤ K) (he : 0 ≤ ε) (hp : 0 ≤ τ)
    (mix : ∀ e ∈ E, a e ≤ K*(m e.1*m e.2)+ε*Real.sqrt (m e.1*m e.2)+r)
    (mass : K*(D*τ)+ε*D+E.card*r < ∑ e ∈ E, a e) : ∃ v, τ < m v := by
  by_contra! hn
  have hu := sum_le_sum mix
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hu
  apply mass.not_ge
  apply hu.trans
  apply add_le_add_right
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hk
    apply le_trans _ (mul_le_mul_of_nonneg_right (marginal hm ht hd hg) hp)
    rw [sum_mul]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hn _) (hm _)
  exact mul_le_mul_of_nonneg_left (root_sum hm ht hd hg hs) he

end
end Liouville.Collision
