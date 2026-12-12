import Liouville.MellinCount
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

def weight (w : ℝ) := 1/(1+|w|)
def cost := 2+1/spacing

theorem weights (v : ℝ) (S : Finset ℤ) :
    ∑ k ∈ S, weight (v-spacing*k)^2 ≤ cost^2 * 4 := by
  let i := ⌊v/spacing⌋
  have hp := spacing_pos
  have h₁ := (le_div_iff₀ hp).mp (show (i:ℝ) ≤ v/spacing from Int.floor_le _)
  have h₂ := (div_lt_iff₀ hp).mp (show v/spacing < (i:ℝ)+1 from Int.lt_floor_add_one _)
  have h (k : ℤ) : weight (v-spacing*k)^2 ≤ cost^2 * decay (k-i) := by
    have ha : |(k:ℝ)-i| ≤ 1+|v-spacing*k|/spacing := by
      rw [abs_le]
      constructor <;> apply le_of_mul_le_mul_right _ hp <;>
        simp only [neg_mul,add_mul,div_mul_cancel₀ _ hp.ne'] <;>
        linarith [le_abs_self (v-spacing*k),neg_le_abs (v-spacing*k)]
    have hb : den (k-i) ≤ cost*(1+|v-spacing*k|) := by
      rw [den,Int.cast_natAbs,Int.cast_abs,Int.cast_sub,cost]
      rw [div_eq_mul_inv] at ha
      simp only [div_eq_mul_inv]
      linarith [abs_nonneg (v-spacing*k),show 0 ≤ spacing⁻¹ by positivity]
    unfold decay weight
    have hd := den_pos (k-i)
    have ht : 1/(1+|v-spacing*k|) ≤ cost/den (k-i) := by
      rw [div_le_div_iff₀ (by positivity) hd,one_mul]
      exact hb
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans (le_of_eq (by ring))
  apply (sum_le_sum (fun k _ => h k)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := series_int (S.image fun k => k-i) 0 (fun k _ => Nat.zero_le _)
  rw [sum_image (by intro a _ b _ h; exact sub_left_inj.mp h)] at he
  simpa using he

theorem single_sum (χ : DirichletCharacter ℂ q) (v : ℝ) {J : ℕ}
    (hx : 0 < X) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 < J) (hhj : J ≤ H) (S : Finset ℤ) :
    ∑ k ∈ S, term χ v {1} X H J u k ≤ (5*(H:ℝ)/J)^2 := by
  have hs : Summable (term χ v {1} X H J u) := by
    apply summable_of_sum_le (c:=64*(X:ℝ)^2*((({1} : Finset ℕ).card:ℝ))^2*4)
      (by intro k; simp only [Pi.zero_apply,term]; positivity)
    intro T
    apply (sum_le_sum (fun k _ => term_bound χ v {1} J hh hu k)).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using series_int T 0 (fun k _ => Nat.zero_le _)
  exact (hs.sum_le_tsum S (fun _ _ => by unfold term; positivity)).trans
    (singleton_bound χ v hx hh hu hj hhj)

end
end Liouville.Mellin
