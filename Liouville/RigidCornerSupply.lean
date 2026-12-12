import Liouville.RigidCornerRadii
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

theorem Growth.supply (hg : Growth coord) (N J H : ℕ) (b₀ : ℝ) :
    ∃ F : Ladder coord N J H b₀, ∃ M : ℕ, ∀ B : ℕ, M ≤ B →
      CornerChart coord (enlarged F.top (2*(2+H)) N) B := by
  obtain ⟨F⟩ := hg.ladder N J H b₀
  exact ⟨F,hg.corner _⟩

theorem Projection.horizontal_degree (π : Projection R coord) (hd : N ≤ d)
    (hu : Poly coord N U) : R.Horizontal d U := by
  intro i
  obtain ⟨f,hf,he⟩ := hu (π.hor i)
  exact ⟨f,hf.trans hd,fun t => (π.horizontal _ i).trans (he t)⟩

theorem Projection.injective (π : Projection R coord) : Function.Injective coord := by
  intro a b h
  apply R.separate
  · exact funext fun i => by rw [π.horizontal,π.horizontal,h]
  exact funext fun j => by rw [π.vertical,π.vertical,h]

namespace Layer
variable (R : Layer Γ h z)

def coordinates (a : G) := Fin.append (R.hor a) (R.ver a)

def projection : Projection R R.coordinates where
  hor := Fin.castAdd z
  ver := Fin.natAdd h
  horizontal _ _ := (Fin.append_left _ _ _).symm
  vertical _ _ := (Fin.append_right _ _ _).symm

theorem polynomial (hf : R.Horizontal N U) (hg : Poly R.ver N U) :
    Poly R.coordinates N U := by
  intro i
  refine Fin.addCases (m:=h) (n:=z) (fun j => ?_) (fun j => ?_) i
  · simpa only [coordinates,Fin.append_left] using hf j
  simpa only [coordinates,Fin.append_right] using hg j
end Layer

end
end Liouville.Tower.Priming
