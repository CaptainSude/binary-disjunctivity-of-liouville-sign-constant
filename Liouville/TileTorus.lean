import Liouville.TileConstruct
import Liouville.TileScene
import Liouville.WaveCoordinates
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D B n i q r : ℕ} {C : Coeff.Chart M} {δ : ℝ}
open Sliding Fit
variable {F : C(Abelian.Torus M.h, ℝ)} {η : ℝ}
  {U : Scales} {φ : ℕ → ℕ}


def radians (M : Model P Γ) (g : ℝ → G) (n : ℕ) : Vec M.h :=
  fun j => 2 * Real.pi * M.Z.hor (g n) j

def strong (M : Model P Γ) (g : ℝ → G) (F : C(Abelian.Torus M.h, ℝ))
    (η : ℝ) (x H : ℕ) (hq : 0 < q) :=
  ∃ p : Fin q → ℝ, (∀ j, |p j| ≤ 1) ∧ η*H <
    |localSum H x (fun i => p (Abelian.residue hq (x+1+i)) *
      F (Abelian.angles (radians M g (x+1+i))))|

theorem strong.multiple {g : ℝ → G} {x H : ℕ} {hq : 0 < q}
    (h : strong M g F η x H hq) (hr : 0 < r) (hd : q ∣ r) :
    strong M g F η x H hr := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨fun i => p (Abelian.residue hq i.val),fun i => hp _,?_⟩
  have hi (n : ℕ) :
      Abelian.residue hq (Abelian.residue hr n).val = Abelian.residue hq n :=
    Fin.ext (Nat.mod_mod_of_dvd n hd)
  simp only [hi]
  exact he

def Sampled (A : M.Sequence I) (X H i : ℕ) (F : C(Abelian.Torus M.h, ℝ))
    (η : ℝ) (hq : 0 < q) :=
  Spaced X H ((A.D i).vertices.image (label A i)) ∧
    (A.Y i:ℝ)*H ≤ X ∧ (X:ℝ) ≤ 100*A.Y i*H ∧
    ∀ x ∈ (A.D i).vertices, A.L i*x = label A i x ∧
      strong M ((A.D i).path x) F η (label A i x) H hq

/-- The original torus correlations at a fixed positive level and period.
The sampling map records the subsequence used to obtain the configurations. -/
def TorusData (A : M.Sequence I) (U : Scales) (φ : ℕ → ℕ) :=
  ∃ (σ : ℕ → ℕ) (F : C(Abelian.Torus M.h, ℝ)) (η : ℝ) (q : ℕ) (hq : 0 < q),
    Tendsto σ atTop atTop ∧ 0 < η ∧ ∀ᶠ i in atTop,
      Sampled A (U.X (φ (σ i))) (U.H (φ (σ i))) i F η hq

theorem ends_subset (he : E i ⊆ (A.D i).edges) :
    Coeff.ends A E i ⊆ (A.D i).vertices := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨e,hh,rfl⟩ := mem_image.mp h
    exact ((A.D i).inside _ (he hh)).1
  obtain ⟨e,hh,rfl⟩ := mem_image.mp h
  exact ((A.D i).inside _ (he hh)).2

theorem Fits.vertex {T : Block} (h : Fits A E i T) {x : ℕ} (hx : x ∈ T.S) :
    T.pos x ∈ Coeff.ends A E i ∧ label A i (T.pos x) = x := by
  rw [h.2.2.2.2.1] at hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [h.2.2.2.2.2.1 u hu]
  exact ⟨hu,rfl⟩
end
end Liouville.Tile
