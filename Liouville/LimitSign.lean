import Liouville.LimitOperator
namespace Liouville
open Filter Topology Residues Finset
noncomputable section

theorem sign_mean_square {X : ℕ} (hx : 2 ≤ X) (g : ℕ → ℝ) :
    meanOn X (fun t => sign t * g t) ^ 2 ≤ meanOn X (fun t => g t * g t) := by
  let c := meanOn X (fun t => sign t * g t)
  have hp : 0 < mass X (X^2) := by linarith [harm_lower hx]
  have hc : c * mass X (X^2) = weightedSum X (X^2) (fun t => sign t * g t) :=
    div_mul_cancel₀ _ hp.ne'
  change c^2 ≤ _ / _
  rw [le_div_iff₀ hp]
  have he : 2*c * weightedSum X (X^2) (fun t => sign t * g t) ≤
      weightedSum X (X^2) (fun t => g t*g t) + c^2 * mass X (X^2) := by
    unfold weightedSum mass
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hs : sign (i+1)^2 = 1 := by rw [← sq_abs]; simp [sign,abs_pow]
    have h := sq_nonneg (g (i+1)-c*sign (i+1))
    rw [sub_sq,mul_pow,hs] at h
    linarith [mul_nonneg (show 0 ≤ 1/((i:ℝ)+1) by positivity) h]
  rw [← hc] at he
  linarith

namespace LimitSpace
variable {V : Type} [AddCommGroup V] [Module ℝ V] {q : V → V → ℝ}
    (S : LimitSpace V q) {X : ℕ → ℕ} {v : V →ₗ[ℝ] (ℕ → ℕ → ℝ)}

theorem correlation (hx : ∀ n, 2 ≤ X n)
    (h : ∀ x y, Tendsto (gram X v x y) atTop (𝓝 (q x y)))
    (c : V → ℝ) (hc : ∀ x, Tendsto (fun n => meanOn (X n)
      (fun t => sign t * v x n t)) atTop (𝓝 (c x))) :
    ∃ L : S.H →L[ℝ] ℝ, (∀ x, L (S.inc x) = c x) ∧ ∀ y, |L y| ≤ ‖y‖ := by
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := c
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hc _)
        simpa only [meanOn,weightedSum,map_add,Pi.add_apply,mul_add,
          sum_add_distrib,add_div] using (hc x).add (hc y)
      map_smul' := by
        intro r x
        change c (r • x) = r * c x
        apply tendsto_nhds_unique (hc _)
        convert (hc x).const_mul r using 1
        funext n
        simp only [meanOn,weightedSum,map_smul,Pi.smul_apply,smul_eq_mul,
          ← mul_div_assoc,mul_sum]
        congr 1
        apply sum_congr rfl
        intros
        ring }
  have hb (x : V) : |c x| ≤ ‖S.inc x‖ := by
    have he := le_of_tendsto_of_tendsto' ((hc x).pow 2) (h x x)
      (fun n => sign_mean_square (hx n) (v x n))
    rw [← S.square] at he
    nlinarith [sq_abs (c x),norm_nonneg (S.inc x)]
  obtain ⟨L,hL,_⟩ := S.extend f 1 (fun x => by rw [Real.norm_eq_abs,one_mul]; exact hb x)
  refine ⟨L,hL,fun y => S.dense.induction_on y ?_ ?_⟩
  · exact isClosed_le L.continuous.abs continuous_norm
  · intro x
    rw [hL]
    exact hb x

end LimitSpace
end
end Liouville
