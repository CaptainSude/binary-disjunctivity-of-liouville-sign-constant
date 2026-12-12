import Liouville.TileJet
import Liouville.TileSpeed
import Liouville.TileUniformGrid
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}

variable {J : Fin b → Fin b → ℤ} {K H : ℝ}


def point (W x Y : ℝ) (a : Fin b → Polynomial ℝ) (z : Polynomial ℝ) (t : ℝ) : Jet b :=
  ⟨fun j => (a j).eval (clock W x Y t),fun j => speed W x Y (a j) t,speed W x Y z t⟩

def Block.Links (T : Block) (J : Fin b → Fin b → ℤ) (m : ℕ) (K : ℝ)
    (F : ℕ → ℝ → Jet b) :=
  ∀ k ∈ T.Q ×ˢ T.Q, ∀ e ∈ T.edges k, ∀ u v : ℝ, |u| ≤ 1/5 → |v| ≤ 1/5 →
    center T.Y (T.pos e.1) + u + Collision.shift T.Y k = center T.Y (T.pos e.2) + v →
      Related J m K (F e.1 u) (F e.2 v)

def Regular (H : ℝ) (F : ℝ → Jet b) :=
  ∀ t s : ℝ, |t| ≤ 1/5 → |s| ≤ 1/5 →
    (∀ j, |(F t).a j| ≤ H) ∧ (∀ j, |(F t).d j| ≤ H) ∧
    (∀ j, |(F t).a j-(F s).a j| ≤ H*|t-s|) ∧
    (∀ j, |(F t).d j-(F s).d j| ≤ H*|t-s|) ∧
    |(F t).z-(F s).z| ≤ H*|t-s|

def offset (n : ℕ) (F : ℝ → Jet b) (i : ℕ) := corner (F ((grid n).left i)).a
def shade (J : Fin b → Fin b → ℤ) (n : ℕ) (F : ℝ → Jet b) (i : ℕ) :=
  let X := F ((grid n).left i)
  color X.d (rot J X.a X.d X.z (corner X.a))

def Uniform (J : Fin b → Fin b → ℤ) (K : ℝ) (n : ℕ) (F : ℝ → Jet b) :=
  ∀ i ∈ (grid n).ids, ∀ t ∈ Set.Icc ((grid n).left i) ((grid n).right i),
    Good J K (F t).a (F t).d (F t).z (offset n F i) (shade J n F i)
end
end Liouville.Tile
