import Liouville.Fixed

namespace Liouville
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Splitting the prime band into disjoint groups leaves only the same-prime
contribution d to the residual energy. The group errors are orthogonal. -/
def SplitBound (r : E) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (u : Fin k → E) (budget : Fin k → ℝ),
    r = ∑ i, u i ∧
    (∀ i j, i ≠ j → ⟪u i, u j⟫ = 0) ∧
    (∀ i, ‖u i‖ ^ 2 ≤ budget i) ∧
    (∑ i, budget i) ≤ d + ε

theorem SplitBound.energy {r : E} {d : ℝ} (h : SplitBound r d) : ‖r‖^2 ≤ d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k,u,b,rfl,orth,small,total⟩ := h ε hε
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine le_trans (Finset.sum_le_sum ?_) total
  intro i _
  rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
  · exact small i
  · intro j _ hji
    exact orth i j hji.symm
  · simp

/-- If S has energy d+B and this projection leaves a splittable residual,
the mixed moment M captures the entire off-diagonal contribution B. -/
theorem split_capture {S y : E} {d B M : ℝ}
    (e : ‖S‖^2 = d + B) (hm : ⟪S,y⟫ = M) (hr : SplitBound (S-y) d) :
    B ≤ 2 * M - ‖y‖^2 := by
  have h := hr.energy
  rw [norm_sub_sq_real,e,hm] at h
  linarith

end Liouville

namespace Liouville
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- K groups of equal limiting reciprocal prime mass. The squared norm of
each group is bounded by d/K + c/K², with c independent of K. -/
def PrimeGroups (s y : E) (d : ℝ) : Prop :=
  ∃ c : ℝ, ∀ K : ℕ, 0 < K → ∃ a p : Fin K → E,
    s = ∑ i, a i ∧ y = ∑ i, p i ∧
    (∀ i j, ⟪a i - p i, p j⟫ = 0) ∧
    (∀ i j, i ≠ j → ⟪a i - p i, a j⟫ = 0) ∧
    (∀ i, ‖a i‖^2 * K ≤ d + c/K)

theorem PrimeGroups.split {s y : E} {d : ℝ} (h : PrimeGroups s y d) :
    SplitBound (s-y) d := by
  obtain ⟨c,hc⟩ := h
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (c/ε))
  have hp := lt_of_le_of_lt (le_max_left _ _) hK
  have hb := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hK)
  obtain ⟨a,p,rfl,rfl,proj,cross,size⟩ := hc K (by exact_mod_cast hp)
  refine ⟨K,fun i => a i - p i,fun _ => (d+c/K)/K,
    (Finset.sum_sub_distrib a p).symm,?_,?_,?_⟩
  · intro i j hij
    rw [inner_sub_right, cross i j hij, proj, sub_zero]
  · intro i
    have hi := proj i i
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at hi
    apply (le_div_iff₀ hp).mpr
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) (size i)
    rw [norm_sub_sq_real]
    linarith [sq_nonneg ‖p i‖]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hp.ne']
    have hl : c / (K:ℝ) ≤ ε := (div_le_iff₀ hp).mpr (by linarith)
    linarith
end Liouville
