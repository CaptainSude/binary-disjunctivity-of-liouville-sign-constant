import Liouville.LocalTower

namespace Liouville.Coeff
open Filter Topology
noncomputable section

theorem error_bound {Y R u k b : ℝ} {B j : ℕ} (hy : 2 ≤ Y) (hr : 0 < R)
    (hu : 0 ≤ u) (hu' : u ≤ Y^3) (hk : 0 ≤ k) (hk' : k ≤ Y^3)
    (hb : 0 ≤ b) (hb' : b ≤ Y) :
    2*u^j*(k*u^j*(b*(Y^B/R))) ≤ Y^(B+6*j+5)/R := by
  have hY : 0 < Y := by linarith
  have h₁ : u^j ≤ Y^(3*j) := by rw [pow_mul]; exact pow_le_pow_left₀ hu hu' _
  have h₂ : 2*u^j ≤ Y^(1+3*j) := by
    rw [pow_add,pow_one]
    exact mul_le_mul hy h₁ (by positivity) hY.le
  have h₃ : k*u^j ≤ Y^(3+3*j) := by
    rw [pow_add]
    exact mul_le_mul hk' h₁ (by positivity) (by positivity)
  have h₄ : b*Y^B ≤ Y^(1+B) := by
    rw [pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hr.le
  refine (mul_le_mul h₂ (mul_le_mul h₃ h₄ (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact le_of_eq (congrArg (Y^·) (by omega))

theorem residual_bound {Y R P F Z b : ℝ} {B j : ℕ} (hy : 2 ≤ Y)
    (hr : Y^(B+19*j+10) ≤ R) (hp : 0 ≤ P) (hp' : P ≤ Y)
    (hb : b ≤ Y) (hf : 0 ≤ F) (hf' : F ≤ Y^(B+6*j+5)/R)
    (hz : 0 ≤ Z) (hz' : Z ≤ Y^(6*j+1)) :
    (b*(Y^B/R) + 2*P^j*F)*Z^2 < 1 := by
  have hY : 1 < Y := by linarith
  have h₀ : 0 < Y := by linarith
  have hR : 0 < R := (pow_pos h₀ _).trans_le hr
  have h₁ : b*(Y^B/R) ≤ Y^(B+7*j+6)/R := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hR.le
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ Y^B)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hY.le (by omega)
  have h₂ : 2*P^j*F ≤ Y^(B+7*j+6)/R := by
    refine (mul_le_mul (mul_le_mul hy (pow_le_pow_left₀ hp hp' j) (by positivity) h₀.le)
      hf' hf (by positivity)).trans ?_
    rw [← mul_div_assoc,← pow_succ',← pow_add]
    exact le_of_eq (by rw [show j+1+(B+6*j+5) = B+7*j+6 by omega])
  have h₃ : b*(Y^B/R)+2*P^j*F ≤ Y^(B+7*j+6+1)/R := by
    refine (add_le_add h₁ h₂).trans ?_
    rw [← two_mul,pow_succ' Y (B+7*j+6),mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  refine (mul_le_mul h₃ (pow_le_pow_left₀ hz hz' 2) (by positivity)
    (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div,← pow_mul,← pow_add,div_lt_one hR]
  exact (pow_lt_pow_right₀ hY (by omega : B+7*j+6+1+(6*j+1)*2 < B+19*j+10)).trans_le hr
/-- The approximation error from two walks has polynomial numerator, and
the scaled residual is small enough for exact denominator transport. -/
theorem tiny {Y R : ℕ → ℕ} (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : ∀ s : ℕ, ∀ᶠ i in atTop, (Y i)^s ≤ R i)
    (b B : ℕ) {j : ℕ} (hj : 0 < j) :
    ∃ B' : ℕ, ∀ᶠ i in atTop, ∀ P₀ k : ℕ, P₀ ≤ Y i → P₀^k ≤ (Y i)^3 → k ≤ (Y i)^3 →
      let ε := (Y i:ℝ)^B/(R i:ℝ)^j
      let F := 2*((P₀:ℝ)^k)^j*((k:ℝ)*(P₀:ℝ)^(k*j)*(b*ε))
      let Z := (P₀^k)^(2*j)*2
      (b*ε + 2*(P₀:ℝ)^j*F)*(Z:ℝ)^2 < 1 ∧ F ≤ (Y i:ℝ)^B'/(R i:ℝ)^j := by
  refine ⟨B+6*j+5,?_⟩
  filter_upwards [hy.eventually (eventually_ge_atTop 2),
    hy.eventually (eventually_ge_atTop (b:ℝ)),hr (B+19*j+10)] with i hY hb hR
  intro P₀ k hp hu hk
  have hpos : 0 < (Y i:ℝ) := by linarith
  have hr' : (Y i:ℝ)^(B+19*j+10) ≤ (R i:ℝ) := by exact_mod_cast hR
  have hr₁ : 1 ≤ (R i:ℝ) := (one_le_pow₀ (by linarith : 1 ≤ (Y i:ℝ))).trans hr'
  have hr₂ : (Y i:ℝ)^(B+19*j+10) ≤ (R i:ℝ)^j :=
    hr'.trans (by simpa using pow_le_pow_right₀ hr₁ hj)
  have hu' : (P₀:ℝ)^k ≤ (Y i:ℝ)^3 := by exact_mod_cast hu
  have hf := error_bound (B:=B) (j:=j) hY (pow_pos (by linarith : 0 < (R i:ℝ)) j)
    (by positivity) hu' (Nat.cast_nonneg (α:=ℝ) k) (by exact_mod_cast hk)
    (Nat.cast_nonneg b) hb
  dsimp only
  rw [pow_mul (P₀:ℝ) k j]
  refine ⟨residual_bound hY hr₂ (Nat.cast_nonneg _) (Nat.cast_le.mpr hp) hb
    (by positivity) hf (Nat.cast_nonneg _) ?_,hf⟩
  push_cast
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hu' (2*j)) hY
    (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_succ,show 3*(2*j) = 6*j by ring]

end
end Liouville.Coeff
