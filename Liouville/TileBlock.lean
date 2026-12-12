import Liouville.CoeffPaint
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}


/-- Original coordinates for the logarithmic shift. -/
structure Block where
  S : Finset ℕ
  Y : ℝ
  positive : 0 < Y
  size : (S.card:ℝ) ≤ Y
  p : ℝ
  posP : 0 < p
  Q : Finset ℕ
  populated : Q.Nonempty
  dyadic : ∀ q ∈ Q, p ≤ q ∧ (q:ℝ) ≤ 2*p
  pos : ℕ → ℝ
  loc : ∀ x ∈ S, Y ≤ pos x ∧ pos x ≤ 2*Y
  apart : ∀ x ∈ S, ∀ y ∈ S, x < y → pos x+1 ≤ pos y
  edges : Pair → Finset Pair
  endpoints : ∀ k ∈ Q ×ˢ Q, ∀ e ∈ edges k, e.1 ∈ S ∧ e.2 ∈ S
  aligned : ∀ k ∈ Q ×ˢ Q, ∀ e ∈ edges k,
    bucket p (pos e.1) k.2 = bucket p (pos e.2) k.1

def label (A : M.Sequence I) (i : ℕ) (x : ℝ) := ⌊A.L i*x⌋₊

def Fits (A : M.Sequence I) (E : ℕ → Finset I) (i : ℕ) (T : Block) :=
  T.Q = A.Q i ∧ T.p = A.p i ∧ T.Y ≤ A.Y i ∧ (A.Y i:ℝ) ≤ 2*T.Y ∧
    T.S = (Coeff.ends A E i).image (label A i) ∧
    (∀ x ∈ Coeff.ends A E i, T.pos (label A i x) = x) ∧
    ∀ k e : Pair, e ∈ T.edges k ↔ ∃ l ∈ E i,
      k = ((A.D i).p l,(A.D i).q l) ∧
      e = (label A i ((A.D i).src l),label A i ((A.D i).dst l))

def Aligned (A : M.Sequence I) :=
  ∀ᶠ i in atTop, ∃ Y : ℝ, Y ≤ A.Y i ∧ (A.Y i:ℝ) ≤ 2*Y ∧
    (((A.D i).vertices.card:ℝ) ≤ Y) ∧
    (∀ x ∈ (A.D i).vertices, Y ≤ x ∧ x ≤ 2*Y) ∧
    ∀ e ∈ (A.D i).edges,
      bucket (A.p i) ((A.D i).src e) ((A.D i).q e) =
        bucket (A.p i) ((A.D i).dst e) ((A.D i).p e)

abbrev Key (b : ℕ) := Fin b → ℤ
abbrev Models (b D : ℕ) := Fin D → Key b → Fin b → ℝ

def matchesKey (f : Models b D) (C : ℕ) (u v : Key b) :=
  ∃ k, ∀ j, |(v j:ℝ) - f k u j| ≤ C

def matchBoth (f : Models b D) (C : ℕ) (u v : Key b) :=
  matchesKey f C u v ∧ matchesKey f C v u

def Block.Connect (T : Block) (L : Cells) (key : ℕ → ℕ → Key b) (f : Models b D) (C : ℕ) :=
  ∀ k ∈ T.Q ×ˢ T.Q, ∀ e ∈ T.edges k, ∀ i ∈ L.ids, ∀ j ∈ L.ids,
    ∀ u ∈ Set.Icc (L.left i) (L.right i), ∀ v ∈ Set.Icc (L.left j) (L.right j),
      center T.Y (T.pos e.1) + u + Collision.shift T.Y k = center T.Y (T.pos e.2) + v →
        matchBoth f C (key e.1 i) (key e.2 j)
end
end Liouville.Tile
