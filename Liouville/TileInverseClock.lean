import Liouville.TileFrame
import Liouville.HorizontalExclusion

namespace Liouville.Tile
open Finset Filter Tower Collision Polynomial
open scoped Classical
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {C : Coeff.Chart M}
  {b d n h : ℕ} {x y L Y t : ℝ}

theorem log_ratio (hY : 2 ≤ Y) (hx : Y ≤ x) (hy : |y-x| ≤ 1) :
    |Y * Real.log (y/x)| ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h₁ : 0 < Y := by linarith
  have h₂ : 0 < x := h₁.trans_le hx
  have h₃ : 0 < y := by linarith
  have h (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : a-c ≤ 1) (hr : Y ≤ 2*c) :
      Y*Real.log (a/c) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hc)) h₁.le).trans ?_
    rw [div_sub_one hc.ne',← mul_div_assoc,div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hd h₁.le,hr]
  have hv := h x y h₂ h₃ (by linarith) (by linarith)
  rw [← inv_div,Real.log_inv,mul_neg] at hv
  exact abs_le.mpr ⟨by linarith only [hv],h y x h₃ h₂ hu (by linarith)⟩

/-- Undo the logarithmic time change throughout the original physical window. -/
theorem clock_window (hL : 0 < L) (hY : 2 ≤ Y) (hx : Y ≤ x)
    (ht : t ∈ Priming.window x L) (r : ℝ) :
    ∃ s : ℝ, |s| ≤ 2 ∧ clock (r*L) x Y s = r*t := by
  change |t/L-x| ≤ 1 at ht
  have hp : 0 < Y := by linarith
  have hq : 0 < x := hp.trans_le hx
  have hu : 0 < t/L := by linarith [(abs_le.mp ht).1]
  refine ⟨_,log_ratio hY hx ht,?_⟩
  rw [clock,mul_div_cancel_left₀ _ hp.ne',Real.exp_log (div_pos hu hq)]
  field_simp

theorem fixed_eval {α : Type} {V : ℕ → Finset α} {a : Coeff.Field α}
    (hl : Coeff.Level V d a) (hf : Coeff.Fixed b V a) :
    ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ z : ℤ, Coeff.Near b 0 ((a i x).eval (z:ℝ)) := by
  have hv : ∀ᶠ i in atTop, ∀ j ∈ range (d+1), ∀ x ∈ V i,
      Coeff.Near b 0 ((a i x).coeff j) :=
    (eventually_all_finset _).mpr (fun j _ => hf j)
  filter_upwards [hl,hv] with i hi hj x hx z
  have hk (j : ℕ) (he : j ∈ range (d+1)) :=
    Coeff.near_zero_iff.mp (hj j he x hx)
  choose! k hk using hk
  apply Coeff.near_zero_iff.mpr
  refine ⟨∑ j ∈ range (d+1), k j*z^j,?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hi x hx)),mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j he
  rw [← mul_assoc,hk j he,Int.cast_mul,Int.cast_pow]

end
end Liouville.Tile
