import Liouville.Translation

namespace Liouville.Subgrid
open Finset
noncomputable section
variable {k d : ℕ}

def intPoly (a : Index k d → ℤ) (z : Fin k → ℤ) :=
  ∑ m, a m * ∏ i, (z i)^(m.val i).val

theorem periodic {M : ℤ} (a : Index k d → ℤ) {x y : Fin k → ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD M]) : intPoly a x ≡ intPoly a y [ZMOD M] := by
  have hm (m : Index k d) (s : Finset (Fin k)) :
      (∏ i ∈ s, (x i)^(m.val i).val) ≡ (∏ i ∈ s, (y i)^(m.val i).val) [ZMOD M] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      exact ((h i).pow _).mul ih
  unfold intPoly
  generalize (univ : Finset (Index k d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm' ih =>
    rw [sum_insert hm',sum_insert hm']
    exact ((Int.ModEq.refl _).mul (hm m univ)).add ih

theorem unit_prod {I : Type} (s : Finset I) {f : I → ℝ}
    (hf : ∀ i, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  rw [abs_prod]
  simpa using prod_le_prod (s := s) (fun i _ => abs_nonneg (f i)) (fun i _ => hf i)

theorem unit_change {I : Type} (s : Finset I) {f g : I → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    let a := ∏ j ∈ s, f j
    let b := ∏ j ∈ s, g j
    change |f i*a - g i*b| ≤ _
    rw [show f i*a-g i*b = (f i-g i)*a+g i*(a-b) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (unit_prod s hf)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih

theorem unit_monomial {x y : Fin k → ℝ} {t : ℝ} (hx : ∀ i, |x i| ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) (ht : ∀ i, |x i-y i| ≤ t) (a : Multi k d) :
    |monomial a x - monomial a y| ≤ t * deg a := by
  have h (z : Fin k → ℝ) (hz : ∀ i, |z i| ≤ 1) (i : Fin k) :
      |z i ^ (a i).val| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hz i)
  refine (unit_change univ (h x hx) (h y hy)).trans ?_
  unfold deg
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i _
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hx i) (hy i))))
  exact mul_le_mul_of_nonneg_right (ht i) (by positivity)

theorem rescale (x : Index k d → ℝ) {N : ℝ} (hn : 0 < N) (z : Fin k → ℝ) :
    poly x z = poly (fun i => x i * N^order i) (fun i => z i / N) := by
  unfold poly monomial
  apply sum_congr rfl
  intro m _
  simp_rw [div_pow,prod_div_distrib,prod_pow_eq_pow_sum]
  unfold order deg
  field_simp

theorem poly_size {x : Index k d → ℝ} {M : ℝ} (h : ∀ a, |x a| ≤ M)
    {z : Fin k → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |poly x z| ≤ Fintype.card (Index k d) * M := by
  unfold poly
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (a : Index k d) : |x a * monomial a.val z| ≤ M := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (unit_prod univ ?_)).trans (h a)
    intro i
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hz i)
  simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ _ (fun i _ => he i)

theorem poly_change {x : Index k d → ℝ} {M t : ℝ} (h : ∀ a, |x a| ≤ M)
    (ht : 0 ≤ t) {u v : Fin k → ℝ} (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (close : ∀ i, |u i - v i| ≤ t) :
    |poly x u - poly x v| ≤ Fintype.card (Index k d) * (M * (t * (k*d:ℕ))) := by
  unfold poly
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (a : Index k d) :
      |x a * monomial a.val u - x a * monomial a.val v| ≤ M * (t * (k*d:ℕ)) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (h a) ((unit_monomial hu hv close a.val).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (degree_le _)) ht))
      (abs_nonneg _) ((abs_nonneg _).trans (h a))
  simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ _ (fun i _ => he i)

/-- Round after clearing denominators. The integer part preserves all
congruences, while the remainder is expressed on the rescaled unit box.
The constant coefficient may be handled separately by a fixed translation. -/
theorem split_poly {N L : ℝ} (hn : 0 < N) (hl : 0 ≤ L)
    (x : Index k d → ℝ) (h : ∀ i, Near (x i) (radius (k*d) N L (scale k d) order i)) :
    ∃ (a : Index k d → ℤ) (v : Index k d → ℝ),
      (∀ i, |v i| ≤ L*(scale k d)^(k*d)) ∧
      ∀ z : Fin k → ℤ, poly x (fun i => (z i:ℝ)) =
        (intPoly a z:ℝ) + poly v (fun i => (z i:ℝ)/N) := by
  unfold Near at h
  choose a ha using h
  let u := fun i => x i - (a i:ℝ)
  refine ⟨a,fun i => u i * N^order i,?_,?_⟩
  · intro i
    rw [abs_mul,abs_of_pos (pow_pos hn _)]
    have hi := (le_div_iff₀ (pow_pos hn (order i))).mp (ha i)
    exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by unfold scale; exact le_add_of_nonneg_right (by positivity)) (Nat.sub_le _ _)) hl)
  · intro z
    rw [← rescale u hn]
    unfold intPoly poly monomial
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold u
    ring
end
end Liouville.Subgrid
