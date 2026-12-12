import Liouville.CoeffNormalize
namespace Liouville.Tile
open Finset Filter Polynomial
noncomputable section

/-- The derivative with respect to the logarithm of the time variable. -/
def euler (p : Polynomial ℝ) := X * p.derivative

theorem coeff_euler (p : Polynomial ℝ) (j : ℕ) :
    (euler p).coeff j = (j:ℝ)*p.coeff j := by
  cases j with
  | zero => rw [euler,coeff_X_mul_zero,Nat.cast_zero,zero_mul]
  | succ j => rw [euler,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem natDegree_euler_le (p : Polynomial ℝ) : (euler p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_euler,coeff_eq_zero_of_natDegree_lt hj,mul_zero]

theorem degree_euler {p : Polynomial ℝ} {d : ℕ} (hp : p.natDegree ≤ d) :
    (euler p).natDegree ≤ d :=
  (natDegree_euler_le p).trans hp

variable {Y R : ℕ → ℕ} {α : Type} {V : ℕ → Finset α} {a : Coeff.Field α} {d : ℕ}

theorem level_euler (hl : Coeff.Level V d a) :
    Coeff.Level V d (fun i x => euler (a i x)) := by
  filter_upwards [hl] with i hi x hx
  exact degree_euler (hi x hx)

theorem controlled_euler (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hc : Coeff.Controlled Y R V a) :
    Coeff.Controlled Y R V (fun i x => euler (a i x)) := by
  intro j
  exact ((hc j).const_mul j hy).congr (Eventually.of_forall fun _ _ _ => (coeff_euler _ _).symm)

/-- The power of R in the evaluation range cancels the denominator of
the coefficient, regardless of the size of R. -/
theorem term_bound {j B : ℕ} {c y r : ℝ} (hy : 16 ≤ y) (hr : 0 < r)
    (hc : |c| ≤ y^B/r^j) :
    |c| *(16*r*y)^j ≤ y^(B+2*j) := by
  have hp : 0 < y := by linarith
  have hm : 16*r*y ≤ r*y^2 := by
    linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ r*y by positivity)]
  calc
    _ ≤ y^B/r^j*(r*y^2)^j :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity),pow_add,pow_mul]

theorem eval_growth (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : Coeff.Huge Y R) (hl : Coeff.Level V d a) (hc : Coeff.Controlled Y R V a) :
    ∃ B : ℕ, ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ t : ℝ, |t| ≤ 16*(R i:ℝ)*Y i →
      |(a i x).eval t| ≤ (Y i:ℝ)^B := by
  let f := fun (j i : ℕ) (x : α) => |(a i x).coeff j| *(16*(R i:ℝ)*Y i)^j
  have ht (j) (_ : j ∈ range (d+1)) : Coeff.Small Y R 0 V (f j) := by
    obtain ⟨B,hB⟩ := hc j
    refine ⟨B+2*j,?_⟩
    filter_upwards [hB,hy.eventually (eventually_ge_atTop 16),hr 0] with i hi hy' hr' x hx
    have hp : 0 < (R i:ℝ) := Nat.cast_pos.mpr (by simpa using hr')
    have hn : 0 ≤ f j i x := by unfold f; positivity
    rw [abs_of_nonneg hn,pow_zero,div_one]
    exact term_bound hy' hp (hi x hx)
  obtain ⟨B,hB⟩ := Coeff.Small.sum (range (d+1)) f ht hy
  refine ⟨B,?_⟩
  filter_upwards [hl,hB] with i hi hbound x hx t ht
  have hu := hbound x hx
  rw [pow_zero,div_one] at hu
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hi x hx))]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum ?_) ((le_abs_self _).trans hu)
  intro j hj
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (abs_nonneg _)

theorem growth (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : Coeff.Huge Y R) (hl : Coeff.Level V d a) (hc : Coeff.Controlled Y R V a) :
    ∃ B : ℕ, ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ t : ℝ, |t| ≤ 16*(R i:ℝ)*Y i →
      |(a i x).eval t| ≤ (Y i:ℝ)^B ∧ |(euler (a i x)).eval t| ≤ (Y i:ℝ)^B ∧
      |(euler (euler (a i x))).eval t| ≤ (Y i:ℝ)^B := by
  obtain ⟨B,hB⟩ := eval_growth hy hr hl hc
  obtain ⟨C,hC⟩ := eval_growth hy hr (level_euler hl) (controlled_euler hy hc)
  obtain ⟨D,hD⟩ := eval_growth hy hr (level_euler (level_euler hl))
    (controlled_euler hy (controlled_euler hy hc))
  refine ⟨max B (max C D),?_⟩
  filter_upwards [hB,hC,hD,hy.eventually (eventually_ge_atTop 1)] with i hb hc hd hy' x hx t ht
  exact ⟨(hb x hx t ht).trans (pow_le_pow_right₀ hy' (le_max_left _ _)),
    (hc x hx t ht).trans (pow_le_pow_right₀ hy' (le_max_of_le_right (le_max_left _ _))),
    (hd x hx t ht).trans (pow_le_pow_right₀ hy' (le_max_of_le_right (le_max_right _ _)))⟩

end
end Liouville.Tile
