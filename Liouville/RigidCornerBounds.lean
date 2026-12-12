import Liouville.RigidCornerSquare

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

open Replicate

theorem Original.from_oriented {b₀ : ℝ} (hb : b₀ ≤ b)
    (net : ∀ i ∈ (both X.A).links, OnWindows coord N b₀ p L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i)) :
    Original X coord N b p L := by
  intro i hi
  have h := net (i,false) (mem_both.mpr hi)
  exact ⟨h.1,fun t ht j => (h.2 t ht j).trans hb⟩

theorem cornerBounds (geo : Window X.A.verts Q p Y)
    (hl : 0 < L) (hb : 0 ≤ b) (hc : C ≤ H*p)
    (π : Projection R coord) (atlas : Atlas X coord N) (hd : N ≤ d)
    (chart : CornerChart coord (enlarged b (2*(2+H)) N) B)
    (mem : ∀ i ∈ X.A.links, D.p i ∈ Q ∧ D.q i ∈ Q)
    (hn : Narrow X C) (net : Original X coord N b p L) :
    Corners X Q coord N b p L C R d B where
  triangle _ _ _ _ _ _ := triangle geo hl hb hc π atlas hd chart
  square _ hi _ hj hp _ _ _ _ := square geo hl hb hc π atlas hd chart mem hn net hi hj hp

theorem cornerBounds_oriented {b₀ : ℝ} (geo : Window X.A.verts Q p Y)
    (hl : 0 < L) (hb : 0 ≤ b) (hc : C ≤ H*p)
    (π : Projection R coord) (atlas : Atlas X coord N) (hd : N ≤ d)
    (chart : CornerChart coord (enlarged b (2*(2+H)) N) B)
    (mem : ∀ i ∈ X.A.links, D.p i ∈ Q ∧ D.q i ∈ Q)
    (hn : Narrow X C) (h₀ : b₀ ≤ b)
    (net : ∀ i ∈ (both X.A).links, OnWindows coord N b₀ p L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i)) :
    Corners X Q coord N b p L C R d B :=
  cornerBounds geo hl hb hc π atlas hd chart mem hn (Original.from_oriented h₀ net)

end
end Liouville.Tower.Priming
