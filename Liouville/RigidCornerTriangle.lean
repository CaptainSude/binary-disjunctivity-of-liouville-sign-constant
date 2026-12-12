import Liouville.RigidCornerChart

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

theorem triangle (geo : Window X.A.verts Q p Y)
    (hl : 0 < L) (hb : 0 ≤ b) (hc : C ≤ H*p)
    (π : Projection R coord) (atlas : Atlas X coord N) (hd : N ≤ d)
    (chart : CornerChart coord (enlarged b (2*(2+H)) N) B)
    (ha : Trajectory X Q coord N b p L C a e U)
    (he : Trajectory X Q coord N b p L C a f E)
    (hf : Trajectory X Q coord N b p L C e f F) :
    R.Small d (e.2*f.2) B (L*a.1) L (scale f.2 U * scale a.2 F * (scale e.2 E)⁻¹) := by
  have hr := ha.2.2.2.2.1
  have hs := ha.2.2.2.2.2.1
  have hq := he.2.2.2.2.2.1
  have hm := P.mul_mem (P.mul_mem (scale_mem atlas (ha.polynomial atlas) hq)
    (scale_mem atlas (hf.polynomial atlas) hr))
    (P.inv_mem (scale_mem atlas (he.polynomial atlas) hs))
  apply π.small atlas hd (mul_pos hs hq) hl hm
  intro t ht
  have hr' := (geo.band _ (mem_product.mp ha.1).2).2
  have hs' := (geo.band _ (mem_product.mp ha.2.1).2).1
  have hq' := (geo.band _ (mem_product.mp he.2.1).2).1
  obtain ⟨h₁,h₂⟩ := product_window hl ht
  have h₃ := across geo.positive hs' hr' hl h₁ (ha.2.2.1.trans hc)
  exact chart.triangle (U (f.2*t)) (E (e.2*t)) (F (a.2*t))
    (root_box geo.positive hs' hl hb ha.2.2.2.1 h₁)
    (root_box geo.positive hq' hl hb he.2.2.2.1 h₂)
    (corner_box geo.positive hq' hl hb hf.2.2.2.1 h₃)

end
end Liouville.Tower.Priming
