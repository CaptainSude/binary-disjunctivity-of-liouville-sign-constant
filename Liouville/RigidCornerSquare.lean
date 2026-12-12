import Liouville.RigidCornerTriangle

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

open Closure
variable {x y t v : ℝ} {s q : ℕ} {E F U : ℝ → G} {a e f : Point}

def Original (X : State D P Γ) (coord : G → Fin k → ℝ) (N : ℕ) (b p L : ℝ) :=
  ∀ i ∈ X.A.links, OnWindows coord N b p L
    (D.src i*L/D.q i) (D.dst i*L/D.p i) (D.left i)

theorem square (geo : Window X.A.verts Q p Y)
    (hl : 0 < L) (hb : 0 ≤ b) (hc : C ≤ H*p)
    (π : Projection R coord) (atlas : Atlas X coord N) (hd : N ≤ d)
    (chart : CornerChart coord (enlarged b (2*(2+H)) N) B)
    (mem : ∀ i ∈ X.A.links, D.p i ∈ Q ∧ D.q i ∈ Q)
    (hn : Narrow X C) (net : Original X coord N b p L)
    {i j : I} (hi : i ∈ X.A.links) (hj : j ∈ X.A.links) (hp : parallel D i j)
    (ha : Trajectory X Q coord N b p L C (D.src i,r) (D.src j,s) U)
    (he : Trajectory X Q coord N b p L C (D.dst i,r) (D.dst j,s) E) :
    R.Small d (s*D.q i) B (L*D.src i) L
      (scale (D.q i) U * scale r (D.left j) * (scale (D.p i) E)⁻¹ * (scale s (D.left i))⁻¹) := by
  have hr : 0 < r := ha.2.2.2.2.1
  have hs : 0 < s := ha.2.2.2.2.2.1
  have h₁ := X.good i hi
  have h₂ := X.good j hj
  have m₁ := atlas.error (X.A.endpoints i hi).1 (X.A.endpoints i hi).2 h₁
  have m₂ := atlas.error (X.A.endpoints j hj).1 (X.A.endpoints j hj).2 h₂
  have hm := P.mul_mem (P.mul_mem
    (P.mul_mem (scale_mem atlas (ha.polynomial atlas) h₁.2.1) (scale_mem atlas m₂ hr))
    (P.inv_mem (scale_mem atlas (he.polynomial atlas) h₁.1)))
    (P.inv_mem (scale_mem atlas m₁ hs))
  apply π.small atlas hd (mul_pos hs h₁.2.1) hl hm
  intro t ht
  have hr' := (geo.band r (mem_product.mp ha.1).2).2
  have hs' := (geo.band s (mem_product.mp ha.2.1).2).1
  have hp' := (geo.band _ (mem i hi).1).2
  have hq' := (geo.band _ (mem i hi).2).1
  obtain ⟨hA,hI⟩ := product_window hl ht
  have hJ := across geo.positive hs' hr' hl hA (ha.2.2.1.trans hc)
  have hE := across geo.positive hq' hp' hl hI ((hn i hi).trans hc)
  have hw := net j hj
  rw [← hp.2] at hw
  exact chart.square (U (D.q i*t)) (E (D.p i*t)) (D.left j (r*t)) (D.left i (s*t))
    (root_box geo.positive hs' hl hb ha.2.2.2.1 hA)
    (corner_box geo.positive hs' hl hb he.2.2.2.1 hE)
    (corner_box geo.positive hq' hl hb hw hJ)
    (root_box geo.positive hq' hl hb (net i hi) hI)

end
end Liouville.Tower.Priming
