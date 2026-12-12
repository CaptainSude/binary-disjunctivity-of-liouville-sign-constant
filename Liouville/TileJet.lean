import Liouville.TileBlock
import Liouville.TileLog
import Liouville.TileGrowth
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}

variable {J : Fin b → Fin b → ℤ} {K H : ℝ}

abbrev Vec (b : ℕ) := Fin b → ℝ

def speed (W x Y : ℝ) (p : Polynomial ℝ) (t : ℝ) :=
  (euler p).eval (clock W x Y t) / Y

def rot (J : Fin b → Fin b → ℤ) (a d : Vec b) (z : ℝ) (l : Key b) :=
  z - bracket J a d/2 - bracket J (liftZ l) d

def Skew (J : Fin b → Fin b → ℤ) :=
  ∀ a d : Vec b, bracket J a d = -bracket J d a

def corner (a : Vec b) : Key b := fun j => -⌊a j⌋
def color (d : Vec b) (u : ℝ) : Key (b+1) := Fin.cons ⌊u⌋ fun j => ⌊d j⌋
def tail (v : Key (b+1)) : Vec b := fun j => v j.succ
def head (v : Key (b+1)) : ℝ := v 0

def Good (J : Fin b → Fin b → ℤ) (K : ℝ) (a d : Vec b) (z : ℝ)
    (l : Key b) (v : Key (b+1)) :=
  (∀ j, |(a + liftZ l) j| ≤ K) ∧ (∀ j, |(d - tail v) j| ≤ K) ∧
    |rot J a d z l - head v| ≤ K

structure Jet (b : ℕ) where
  a : Vec b
  d : Vec b
  z : ℝ

def Related (J : Fin b → Fin b → ℤ) (m : ℕ) (K : ℝ) (X Y : Jet b) :=
  ∃ (a d g : Vec b) (z : ℝ), (∀ j, |a j| ≤ K) ∧ (∀ j, |d j| ≤ K) ∧
    (∀ j, Coeff.Near m 0 (g j)) ∧ |z| ≤ K ∧
    X.a = a + Y.a + g ∧ X.d = d + Y.d ∧
    X.z = z + Y.z + (bracket J d Y.a + bracket J a Y.d)/2 + bracket J X.d g/2

def Mark (J : Fin b → Fin b → ℤ) (K : ℝ) (X : Jet b) (v : Key (b+1)) :=
  ∃ l, Good J K X.a X.d X.z l v
end
end Liouville.Tile
