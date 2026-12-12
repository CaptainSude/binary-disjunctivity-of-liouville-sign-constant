import Liouville.RigidCornerAddition
import Liouville.TowerModel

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

namespace Layer
variable {R : Layer Γ h z}

def Addition.step (ha : R.Addition) : TwoStep Γ R.coordinates 1 where
  horizontal := univ.image (Fin.castAdd z : Fin h → Fin (h+z))
  law := by
    intro i hi x y
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simpa only [coordinates,Fin.append_left] using ha.hor x y j
  central := by
    intro x y he
    apply ha.difference
    funext i
    have h := he _ (mem_image_of_mem _ (mem_univ i))
    simpa only [coordinates,Fin.append_left] using h
  gap := by
    intro x hx i hs
    obtain ⟨n,hn⟩ := integral (R:=R) hx i
    rw [hn] at hs ⊢
    have h : |n| < 1 := by exact_mod_cast hs
    have hn : n = 0 := by rw [abs_lt] at h; omega
    rw [hn,Int.cast_zero]

def Addition.model (ha : R.Addition) (sys : System P Γ)
    (horizontal : ∀ U ∈ P, R.Horizontal N U)
    (vertical : ∀ U ∈ P, Poly R.ver N U)
    (hg : Growth R.coordinates) : Model P Γ where
  w := h+z
  N := N
  h := h
  z := z
  ρ := 1
  coord := R.coordinates
  sys := sys
  poly U hu := R.polynomial (horizontal U hu) (vertical U hu)
  inj := R.projection.injective
  positive := one_pos
  step := ha.step
  growth := hg
  Z := R
  project := R.projection
end Layer

end
end Liouville.Tower.Priming
