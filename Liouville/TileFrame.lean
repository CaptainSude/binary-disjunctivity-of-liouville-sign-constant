import Liouville.TileInput
import Liouville.TilePaint
import Liouville.TileAxis
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}
variable {J : Fin b → Fin b → ℤ} {K H : ℝ}
variable {d m : ℕ} {R : ℕ → ℕ} {W : ℕ → ℝ}
  {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}
  {L : Fin b → Coeff.Field I} {Z : Coeff.Field I}


/-- One finite graph with all the information used by the obstruction
argument, including its embedding into the original vertices. -/
structure Frame (A : M.Sequence I) (E : ℕ → Finset I) (W : ℕ → ℝ)
    (d : ℕ) (J : Fin b → Fin b → ℤ) (a : Fin b → Coeff.Field ℝ) (z : Coeff.Field ℝ)
    (K : ℝ) (B D C i : ℕ) where
  T : Block
  fits : Fits A E i T
  n : ℕ
  pos : 0 < n
  fine : 1/T.Y^B ≤ (2:ℝ)/5/n
  small : (2:ℝ)/5/n ≤ 1/T.Y
  hor : ∀ x ∈ T.S, ∀ j, (a j i (T.pos x)).natDegree ≤ d
  ver : ∀ x ∈ T.S, (z i (T.pos x)).natDegree ≤ d+d
  regular : ∀ x ∈ T.S, Regular (T.Y^B) (observe W a z i T x)
  good : ∀ x ∈ T.S, Uniform J K n (observe W a z i T x)
  model : Models (b+1) D
  connect : T.Connect (grid n) (fun x => shade J n (observe W a z i T x)) model C
  pal : Palette T (grid n) (fun x => shade J n (observe W a z i T x))

namespace Frame
variable (F : Frame A E W d J a z K B D C i)
def mesh := F.pal.mesh F.model C F.pos
def velocity (v : Fin F.mesh.V) := tail (F.pal.code v)

theorem pos_mem {x : ℕ} (hx : x ∈ F.T.S) : F.T.pos x ∈ Coeff.ends A E i := by
  rw [F.fits.2.2.2.2.1] at hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [F.fits.2.2.2.2.2.1 u hu]
  exact hu

theorem piece {x : ℕ} (hx : x ∈ F.T.S) {j : ℕ} {v : Fin F.mesh.V}
    (hj : j ∈ F.mesh.pieces v x) {t : ℝ}
    (ht : t ∈ Set.Icc ((F.mesh.cells x).left j) ((F.mesh.cells x).right j)) :
    let f := observe W a z i F.T x
    Good J K (f t).a (f t).d (f t).z (offset F.n f j) (F.pal.code v) := by
  obtain ⟨hj,he⟩ := F.pal.mem_pieces.mp hj
  rw [← he]
  exact F.good x hx j hj t ht
end Frame
end
end Liouville.Tile
