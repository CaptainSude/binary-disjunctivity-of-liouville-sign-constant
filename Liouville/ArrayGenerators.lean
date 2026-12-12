import Liouville.JointNorm
namespace Liouville
open Filter Topology Residues
noncomputable section
variable {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ}

theorem Residues.StrideBlocks.square (h : StrideBlocks a X g) (hb : ∀ n t, |g n t| ≤ 1) :
    StrideBlocks a X (fun n t => g n t ^ 2) := by
  intro δ hd
  filter_upwards [h (δ/2) (by positivity)] with n hn
  intro i
  simp only [sq]
  exact (hn i).mul (hn i) (fun t => hb n _)

namespace ArrayModel
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : ArrayModel H E)

theorem right (hm : MertensInput) {x : H} (hx : x ∈ A.G) :
    Tendsto (fun n => jointMean (bandPrimes (radius A.a (A.X n))) (A.X n) (A.X n^2)
      (fun _ t => (A.v x n t)^2)) atTop (𝓝 (‖x‖^2)) := by
  apply joint_right (g := fun n t => A.v x n t ^ 2) hm A.pos A.small A.grows _ _
    ((A.stride x hx).square (A.bounded x hx)) (A.norm x hx)
  · intro n t
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (A.bounded x hx n t)
  · simp only [sq]
    exact (A.short x hx).mul (A.short x hx) (A.bounded x hx)

structure OrdinaryData (D : Set H) where
  large : ∀ n, 2 ≤ A.X n
  dense : D ⊆ closure A.G
  corr : H →ₗ[ℝ] ℝ
  bound : ∀ x, |corr x| ≤ ‖x‖
  ordinary : ∀ x ∈ A.G, Tendsto (fun n => meanOn (A.X n) (fun t => sign t * A.v x n t))
    atTop (𝓝 (corr x))
  distance : ∀ x ∈ A.G, ∀ y ∈ A.G, Tendsto (fun n => meanOn (A.X n)
    (fun t => (A.v x n t - A.v y n t)^2)) atTop (𝓝 (‖x-y‖^2))

variable {A} {D : Set H}

def Extension.generators [CompleteSpace H] (T : Extension A) (hm : MertensInput) (O : OrdinaryData A D) :
    Generators (T.counts hm) D where
  F := logFamily hm A.pos A.grows
  X := A.X
  Y := fun n => A.X n^2
  positive n := by linarith [harm_lower (O.large n)]
  coprime _ := band_coprime _
  negligible := relative_period A.small A.grows
  G := A.G
  dense := O.dense
  corr := O.corr
  bound := O.bound
  v := A.v
  bounded := A.bounded
  ordinary := O.ordinary
  slice x hx j := (conditional_iff hm A.pos A.small A.grows).mp (A.slice x hx j)
  left x hx := joint_left (g := fun n t => A.v x n t ^ 2) hm A.pos A.grows (A.norm x hx)
  right _ hx := A.right hm hx
  mixed := A.joint
  distance := O.distance

end ArrayModel
end
end Liouville
