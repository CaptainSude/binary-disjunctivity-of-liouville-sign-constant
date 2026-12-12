import Liouville.MellinEndpoints
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open Filter
def PrefixInput := ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q,
  ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ N : ℕ in atTop,
    ∀ w : ℝ, |w| ≤ (N:ℝ)^D → ‖poly χ (Ioc 0 N) w‖ ≤ δ*N

theorem PrefixInput.long (h : PrefixInput) : LongInput := by
  intro q hq χ D δ hd
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h q hq χ (4*D) (δ/8) (by positivity))
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop (L^4)] with X hx hl
  intro J hj hjx w hw
  let M := (X-1)/(2*J)
  let N := 4*X/J
  have hm : X ≤ M^4 := end_size hx hj hjx
  have hmn : M ≤ N := Nat.div_le_div (by omega) (by omega) hj.ne'
  have hc (n : ℕ) (hn : M ≤ n) : ‖poly χ (Ioc 0 n) w‖ ≤ δ/8*n := by
    have hh := hm.trans (Nat.pow_le_pow_left hn 4)
    apply hL n ((Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (hl.trans hh))
    rw [pow_mul]
    exact hw.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _)
  have he : poly χ (mids X J) w = poly χ (Ioc 0 N) w - poly χ (Ioc 0 M) w := by
    rw [mid_eq (by omega) hj,eq_sub_iff_add_eq,add_comm]
    exact sum_Ioc_consecutive (mode χ w) (Nat.zero_le M) hmn
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hc N hmn) (hc M le_rfl)).trans
  have hn : (N:ℝ)*J ≤ 4*X := by exact_mod_cast Nat.div_mul_le_self (4*X) J
  rw [le_div_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hmn) (Nat.cast_nonneg (α:=ℝ) J)
  linarith only [mul_le_mul_of_nonneg_left hn hd.le,mul_le_mul_of_nonneg_left hb hd.le]

end
end Liouville.Mellin
