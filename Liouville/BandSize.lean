import Liouville.Occupancy
namespace Liouville.Residues
open Finset
noncomputable section

structure BandSize {I : Type} [Fintype I] (p : I → ℕ) (B j : ℕ) : Prop where
  length : 2 ≤ B
  count : 4*j ≤ B
  large : ∀ i, B^3 ≤ p i
  lo : 1/2 ≤ reciprocal p
  hi : reciprocal p ≤ 3/4

namespace BandSize
variable {I : Type} [Fintype I] {p : I → ℕ} {B j : ℕ} (h : BandSize p B j)
include h

theorem short (i : I) : B ≤ p i :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) B).trans (h.large i)

theorem pos (i : I) : 0 < p i := lt_of_lt_of_le (by have := h.length; omega) (h.short i)

theorem product : 2*B ≤ ∏ i, p i := by
  have hn : Nonempty I := by
    by_contra! he
    have hl := h.lo
    simp [reciprocal] at hl
    linarith
  obtain ⟨i⟩ := hn
  have hb : 2*B ≤ B^3 := by
    rw [show B^3 = B^2*B by ring]
    exact Nat.mul_le_mul_right B (h.length.trans (Nat.le_self_pow (by decide) _))
  exact (hb.trans (h.large i)).trans
    (Nat.le_of_dvd (prod_pos (fun k _ => h.pos k)) (dvd_prod_of_mem p (mem_univ i)))

theorem collision : loss p B ≤ 1/(B:ℝ) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by have := h.length; omega)
  calc
    _ ≤ ∑ i, 1/(B:ℝ) * (1/(p i:ℝ)) := by
      apply sum_le_sum
      intro i _
      have hi : 0 < (p i:ℝ) := by exact_mod_cast h.pos i
      have he : (B:ℝ)^3 ≤ p i := by exact_mod_cast h.large i
      field_simp
      nlinarith [sq_nonneg (B:ℝ)]
    _ = 1/(B:ℝ)*reciprocal p := by rw [← mul_sum]; rfl
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [h.hi])

variable [DecidableEq I]
theorem lower : floorMass j ≤ rowMean p j 0 :=
  fixed_lower h.pos h.lo h.hi j (fun i => h.count.trans (h.short i))
end BandSize
end
end Liouville.Residues
