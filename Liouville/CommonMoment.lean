import Liouville.ExpandCount
import Liouville.ArrayModel
namespace Liouville.Residues
open Filter Topology
noncomputable section

theorem poisson_algebra (j : ℕ) (r b : ℝ) :
    ((((j+1:ℕ):ℝ)+1)^2 * (poisson (Real.log 2) (j+2)*r) -
    (((j+1:ℕ):ℝ)+1) * (poisson (Real.log 2) (j+2)*b)) / poisson (Real.log 2) j =
    (Real.log 2)^2 * ((((j+1:ℕ):ℝ)+1)*r-b) / ((j:ℝ)+1) := by
  have hp := poisson_pos j
  rw [poisson_step _ (j+1),poisson_step _ j]
  field_simp

theorem off_row_limit (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (j : ℕ)
    {g : ℕ → ℕ → ℝ} (hg : ∀ n t, |g n t| ≤ 1) (hs : StrideBlocks a X g)
    {r b : ℝ}
    (hr : Tendsto (fun n => conditional a (j+2) (X n)
      (fun t => (lowerOp a (X n) (j+1) (g n) t)^2)) atTop (𝓝 r))
    (hb : Tendsto (fun n => conditional a (j+1) (X n)
      (fun t => (g n t)^2)) atTop (𝓝 b)) :
    Tendsto (fun n => offRow a (X n) (g n)) atTop
      (𝓝 ((Real.log 2)^2 * ((((j+1:ℕ):ℝ)+1)*r-b) / ((j:ℝ)+1))) := by
  have hf (n t : ℕ) : |g n t ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hg n t)
  have h₁ := (conditional_iff hm ha hu hx).mp hr
  have h₂ := (conditional_iff hm ha hu hx).mp (down_limit hm ha hu hx hf hb)
  let c : ℝ := ((j+1:ℕ):ℝ)+1
  have ht := (h₁.const_mul (c^2)).sub (h₂.const_mul c)
  have hi := (independent_limit hm ha j).comp hx
  have hv := (ht.sub (off_limit hm ha hu hx j hg hs)).div hi (poisson_pos j).ne'
  rw [sub_zero] at hv
  rw [← poisson_algebra]
  apply hv.congr'
  filter_upwards [(tendsto_order.mp hi).1 0 (poisson_pos j)] with n hn
  simp only [Pi.div_apply,Function.comp_apply,c,← count_expansion,sub_sub_cancel]
  exact mul_div_cancel_left₀ _ hn.ne'

end
end Liouville.Residues

namespace Liouville.ArrayModel
open Filter Topology Residues
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : ArrayModel H E)

def quadratic (x : H) := 2*‖A.R 1 x‖^2 - ‖x‖^2

theorem generator_second (hm : MertensInput) {x : H} (hx : x ∈ A.G) (j : ℕ) :
    ‖A.R j x‖^2 * ((j:ℝ)+1) = ‖x‖^2 + j * A.quadratic x := by
  cases j with
  | zero => simp [A.first_iso hm]
  | succ j =>
    have ht (k : ℕ) := off_row_limit hm A.pos A.small A.grows k (A.bounded x hx)
      (A.stride x hx) (A.normR x hx (k+1)) (A.square hm hx (k+1))
    have he := tendsto_nhds_unique (ht j) (ht 0)
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    norm_num only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add,div_one] at he
    rw [div_eq_iff (by positivity : (j:ℝ)+1 ≠ 0),mul_assoc] at he
    have hh := mul_left_cancel₀ (by positivity : (Real.log 2)^2 ≠ 0) he
    unfold quadratic
    rw [Nat.cast_succ]
    linarith

theorem full_second (hm : MertensInput) (j : ℕ) (x : H) :
    ‖A.R j x‖^2 * ((j:ℝ)+1) = ‖x‖^2 + j * A.quadratic x := by
  have hc : Continuous A.quadratic :=
    (continuous_const.mul ((A.R 1).continuous.norm.pow 2)).sub (continuous_norm.pow 2)
  apply A.dense_test (s := {y | ‖A.R j y‖^2 * ((j:ℝ)+1) = ‖y‖^2 + j * A.quadratic y})
    (isClosed_eq (((A.R j).continuous.norm.pow 2).mul continuous_const)
      ((continuous_norm.pow 2).add (continuous_const.mul hc))) _ x
  intro y hy r
  have h := A.generator_second hm hy j
  unfold quadratic at *
  simp only [Set.mem_setOf_eq,map_smul,norm_smul,mul_pow]
  linear_combination ‖r‖^2 * h

end
end Liouville.ArrayModel
