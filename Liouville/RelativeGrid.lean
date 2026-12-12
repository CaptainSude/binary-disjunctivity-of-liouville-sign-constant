import Liouville.CharacterBridge
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

def width (X H x : ℕ) (u : ℝ) := ⌊(x:ℝ)*u*(H/X:ℝ)⌋₊

theorem grid {X H x k : ℕ} (hx : x ∈ Ico X (2*X)) (hk : 0 < k)
    (hh : k ≤ H) : ∃ j ∈ range (k+1),
      width X H x (j/(k:ℝ)) ≤ H ∧
      ((H:ℝ) - width X H x (j/(k:ℝ))) ≤ 3*H/k := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have ha : (X:ℝ) ≤ x := by exact_mod_cast hl
  have hb : (x:ℝ) < 2*X := by exact_mod_cast hu
  have hc := hp.trans_le ha
  have hd : (0:ℝ) < k := by exact_mod_cast hk
  let j := ⌊(X:ℝ)*k/x⌋₊
  have h₁ : (j:ℝ)*x ≤ X*k :=
    (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
  have h₂ : (X:ℝ)*k < (j+1:ℝ)*x :=
    (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  have hj : (j:ℝ) ≤ k := le_of_mul_le_mul_right
    (h₁.trans (by nlinarith)) hc
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hj)),?_,?_⟩
  · apply Nat.floor_le_of_le
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) H)]
  have hg : (x:ℝ)*(j/(k:ℝ))*(H/X:ℝ) < width X H x (j/(k:ℝ)) + (1:ℝ) :=
    Nat.lt_floor_add_one _
  have ht : (H:ℝ)-2*H/k ≤ (x:ℝ)*(j/(k:ℝ))*(H/X:ℝ) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (show (X:ℝ)*k - 2*X ≤ x*j by linarith)
      (Nat.cast_nonneg (α := ℝ) H)]
  have hv : 1 ≤ (H:ℝ)/k := (one_le_div hd).mpr (by exact_mod_cast hh)
  rw [mul_div_assoc] at ht ⊢
  linarith

end
end Liouville.Characters
