import Liouville.WaveVariation
namespace Liouville.Abelian
open Finset Sliding Fit Collision
noncomputable section

variable {b q x H : ℕ} {Y R L U : ℝ}

def clock (Y c : ℝ) (x : ℕ) : Row := fun i => Y * Real.log (x+1+i : ℕ) + c

theorem clock_mono (hY : 0 ≤ Y) (c : ℝ) (x : ℕ) : Monotone (clock Y c x) := by
  intro i j hij
  unfold clock
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast
    (show x+1+i ≤ x+1+j by omega))) hY

def TracksAt (a : ℝ → Fin b → ℝ) (w : Fin b → ℝ) (R L : ℝ) :=
  ∀ t u : ℝ, |t| ≤ R → |u| ≤ R →
    ∀ j, |(a t - a u - (t-u) • w) j| ≤ L*|t-u|

def Wave.rate (P : Wave b) (Y : ℝ) (w : Fin b → ℝ) := Y*(P.freq ⬝ᵥ w)

def Wave.phase (P : Wave b) (Y c : ℝ) (w : Fin b → ℝ) (a : ℝ → Fin b → ℝ)
    (x : ℕ) : Row := fun i =>
  P.freq ⬝ᵥ a (clock Y c x i) + P.angle - P.rate Y w * Real.log (x+1+i : ℕ)

theorem Wave.phase_change {a : ℝ → Fin b → ℝ} {w : Fin b → ℝ} {c : ℝ} {P : Wave b}
    (hp : ∀ j, |P.freq j| ≤ U) (ha : TracksAt a w R L)
    (hs : ∀ i < H, |clock Y c x i| ≤ R) (i : ℕ) (hi : i < H) (j : ℕ) (hj : j < H) :
    |P.phase Y c w a x i-P.phase Y c w a x j| ≤ b*(U*L)*|clock Y c x i-clock Y c x j| := by
  have hu := pair_bound hp (ha _ _ (hs i hi) (hs j hj))
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hu
  apply le_trans _ (hu.trans (le_of_eq (by ring)))
  unfold phase rate clock
  exact le_of_eq (by congr 1; ring)

def Wave.tone (P : Wave b) (Y : ℝ) (w : Fin b → ℝ) (r : Fin q) (e : Bool) :
    Tone q := ⟨r,P.rate Y w,-offset e⟩

def Wave.weight (P : Wave b) (Y c : ℝ) (w : Fin b → ℝ) (a : ℝ → Fin b → ℝ)
    (x : ℕ) (e : Bool) : Row := fun i =>
  P.amp*Real.cos (P.phase Y c w a x i + offset e)

theorem Wave.cost {a : ℝ → Fin b → ℝ} {w : Fin b → ℝ} {c : ℝ} {P : Wave b}
    (hY : 0 ≤ Y) (hH : 0 < H) (hL : 0 ≤ L) (hc : |P.amp| ≤ U)
    (hp : ∀ j, |P.freq j| ≤ U) (ha : TracksAt a w R L)
    (hs : ∀ i < H, |clock Y c x i| ≤ R) (e : Bool) :
    variationCost (P.weight Y c w a x e) H ≤ U+U*(b*(U*L))*(2*R) :=
  cos_variation _ _ hc (by have := (abs_nonneg _).trans hc; positivity) hH hs
    (clock_mono hY c x) (Wave.phase_change hp ha hs)

end
end Liouville.Abelian
