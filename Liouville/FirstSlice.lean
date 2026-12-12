import Liouville.MixedDivision
import Liouville.SeedLimits
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

theorem single_divisor_square (a : ℝ) (x : ℕ) (f : ℕ → ℝ) (t : ℕ) :
    (lowerOp a x 0 f t)^2 * indicator (bandPrimes (radius a x)) 1 t =
      down a x 0 (fun m => f m ^ 2) t * indicator (bandPrimes (radius a x)) 1 t := by
  rw [indicator_eq]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    simp only [lowerOp,down,downSum,liftDiv,← sum_filter,hi,sum_singleton,
      Nat.cast_zero,zero_add,div_one,neg_sq]
  · simp

theorem first_slice_limit {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ}
    (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (hg : ∀ n t, |g n t| ≤ 1) {b : ℝ}
    (hl : Tendsto (fun n => conditional a 0 (X n) (fun t => g n t ^ 2)) atTop (𝓝 b)) :
    Tendsto (fun n => conditional a 1 (X n)
      (fun t => (lowerOp a (X n) 0 (g n) t)^2)) atTop (𝓝 b) := by
  have hf (n t : ℕ) : |g n t ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hg n t)
  apply (down_limit hm ha hu hx hf hl).congr
  intro n
  simp only [conditional,countMoment,single_divisor_square]

end
end Liouville.Residues

namespace Liouville.SeedLimits
open Filter Topology Residues
noncomputable section
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : TilePredictor k X Q} (S : SeedLimits P)

def image (j n : ℕ) := lowerOp P.a (X (S.φ n)) j (P.g (S.φ n))

theorem image_sign (hm : MertensInput) (hx : Tendsto X atTop atTop) (j : ℕ) :
    Tendsto (fun n => conditional P.a (j+1) (X (S.φ n))
      (fun t => sign t * S.image j n t)) atTop (𝓝 (S.L j)) :=
  lower_sign_limit hm P.pos P.small (hx.comp S.mono.tendsto_atTop)
    (fun n => P.bound (S.φ n)) (S.sign_slice j)

theorem image_bound (hm : MertensInput) (hx : Tendsto X atTop atTop)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, conditional P.a (j+1) (X (S.φ n))
      (fun t => (S.image j n t)^2) < S.square+ε :=
  lower_square_bound hm P.pos P.small (hx.comp S.mono.tendsto_atTop)
    (fun n => P.bound (S.φ n)) (S.second_slice j) he

theorem image_first (hm : MertensInput) (hx : Tendsto X atTop atTop) :
    Tendsto (fun n => conditional P.a 1 (X (S.φ n))
      (fun t => (S.image 0 n t)^2)) atTop (𝓝 S.square) :=
  first_slice_limit hm P.pos P.small (hx.comp S.mono.tendsto_atTop)
    (fun n => P.bound (S.φ n)) (S.second_slice 0)

end
end Liouville.SeedLimits
