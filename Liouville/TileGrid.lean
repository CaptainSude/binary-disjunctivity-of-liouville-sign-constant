import Liouville.TileTransfer
namespace Liouville.Fit
open Residues Subgrid Finset
noncomputable section
attribute [local instance] Tiles.fj

theorem residual_power {x q : ℕ} (hx : 0 < mass x (x^2)) (u w : Row) :
    power x q (u-w) ≤ 2^q * (power x q u + power x q w) := by
  unfold power
  rw [← mean_add,← mean_mul]
  apply mean_mono hx
  intro t _
  have h : |u t-w t| ≤ 2*max |u t| |w t| := by
    linarith [abs_sub (u t) (w t),le_max_left |u t| |w t|,le_max_right |u t| |w t|]
  apply (pow_le_pow_left₀ (abs_nonneg _) h q).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |u t| |w t| with he|he
  · rw [max_eq_right he]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left he]
  exact le_add_of_nonneg_right (by positivity)

def residualCost (q : ℕ) := 2^q * (powerCost q + (1+2^q * powerCost q))

structure Grid {m : ℕ} (S : Tiles (m+1)) (f : Row) (b ε C τ B : ℝ) where
  I : Type
  [fi : Fintype I]
  p : I → ℕ
  w : I → ℝ
  hw : ∀ i, 0 ≤ w i
  wp : ∑ i, w i ≤ 1
  restricted : S.J → I → ℝ
  pos : ∀ j i, 0 ≤ restricted j i
  compare : ∀ j, Comparison p w
    (fun i => |restricted j i ^ (m+1) - S.base j f ^ (m+1)|) (τ ^ (m+1))
  energy : S.J → I → ℝ
  bound : ∑ j, S.μ j * ∑ i, w i * energy j i ≤ B
  response : S.J → I → ℝ
  direct : ∀ j i, |response j i| ≤ ε * (1 + energy j i) + C * restricted j i
  link : |b| ≤ τ + ∑ j, S.μ j * ∑ i, w i * |response j i|

def Grid.sample {m : ℕ} {S : Tiles (m+1)} {f : Row} {b ε C τ B : ℝ}
    (G : Grid S f b ε C τ B) (hs : S.total f ≤ τ^(m+1)) : LiftSample b ε C τ B where
  I := G.I
  J := S.J
  fi := G.fi
  fj := S.fj
  p := G.p
  w := G.w
  μ := S.μ
  hw := G.hw
  hμ := S.nonneg
  wp := G.wp
  wt := S.mass
  m := m
  base j := S.base j f
  base_pos j := S.pos j f
  restricted := G.restricted
  pos := G.pos
  small := hs
  compare := G.compare
  energy := G.energy
  bound := G.bound
  response := G.response
  direct := G.direct
  link := G.link

end
end Liouville.Fit
