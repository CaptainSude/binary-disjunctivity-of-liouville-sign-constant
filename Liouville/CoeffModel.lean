import Liouville.CoeffLayer
import Liouville.CoeffBilinear
import Liouville.LocalTower
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}


/-- Rational multiplication in the two coordinate projections of the
local model. The matrix includes the factor one half in exponential coordinates. -/
structure Chart (M : Model P Γ) where
  J : Fin M.z → Fin M.h → Fin M.h → ℝ
  m : ℕ
  pos : 0 < m
  rat : ∀ v u w, Near m 0 (J v u w)
  hor : ∀ x y, M.Z.hor (x*y) = M.Z.hor x + M.Z.hor y
  ver : ∀ x y v, M.Z.ver (x*y) v = M.Z.ver x v + M.Z.ver y v +
    ∑ u, ∑ w, J v u w * (M.Z.hor x u * M.Z.hor y w)

structure Logs (M : Model P Γ) (V : ℕ → Finset α) (f : ℕ → α → ℝ → G) where
  x : Fin M.h → Field α
  z : Fin M.z → Field α
  hx : ∀ u, Level V M.N (x u)
  hz : ∀ v, Level V M.N (z v)
  hor : ∀ᶠ i in atTop, ∀ e ∈ V i, ∀ t u, (x u i e).eval t = M.Z.hor (f i e t) u
  ver : ∀ᶠ i in atTop, ∀ e ∈ V i, ∀ t v, (z v i e).eval t = M.Z.ver (f i e t) v

structure Rescaled (A : M.Sequence I) where
  E : ℕ → Finset I
  δ : ℝ
  many : Many A E δ
  m : ℕ → ℕ
  huge : Huge A.Y m
  η : ℕ → ℝ → ℝ → G
  integral : ∀ i x, η i x ∈ valid P Γ 1
  path : ℕ → ℝ → ℝ → G
  left : ℕ → I → ℝ → G
  right : ℕ → I → ℝ → G
  path_eq : ∀ i x, path i x = scale (1/(m i:ℝ)) ((A.D i).path x * η i x)
  left_eq : ∀ i e, left i e = scale (1/(m i:ℝ)) ((A.D i).left e)
  paths : ∀ᶠ i in atTop, ∀ x ∈ ends A E i, path i x ∈ P
  errors : ∀ᶠ i in atTop, ∀ e ∈ E i, left i e ∈ P
  right_mem : ∀ᶠ i in atTop, ∀ e ∈ E i, right i e ∈ valid P Γ 1
  law : ∀ᶠ i in atTop, ∀ e ∈ E i, ∀ t : ℝ,
    path i ((A.D i).src e) ((A.D i).q e*t) =
      left i e t * path i ((A.D i).dst e) ((A.D i).p e*t) * right i e t

namespace Rescaled
variable (D : Rescaled A)
def width (i : ℕ) := (D.m i:ℝ)*A.L i
def R (i : ℕ) := ⌊D.width i⌋₊
end Rescaled
end
end Liouville.Coeff
