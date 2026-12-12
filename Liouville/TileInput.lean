import Liouville.TileProfile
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


def observe (W : ℕ → ℝ) (a : Fin b → Coeff.Field ℝ) (z : Coeff.Field ℝ)
    (i : ℕ) (T : Block) (x : ℕ) :=
  point (W i) (T.pos x) T.Y (fun j => a j i (T.pos x)) (z i (T.pos x))

def values {α : Type} (a : Fin b → Coeff.Field α) (i : ℕ) (x : α) (t : ℝ) : Vec b :=
  fun j => (a j i x).eval t

def Law (A : M.Sequence I) (E : ℕ → Finset I) (J : Fin b → Fin b → ℤ) (m : ℕ)
    (a : Fin b → Coeff.Field ℝ) (z : Coeff.Field ℝ)
    (L : Fin b → Coeff.Field I) (Z : Coeff.Field I) :=
  ∀ᶠ i in atTop, ∀ e ∈ E i, ∃ (g : Vec b) (c : ℝ), (∀ j, Coeff.Near m 0 (g j)) ∧
    ∀ t : ℝ,
      let x := (A.D i).src e
      let y := (A.D i).dst e
      let q := ((A.D i).q e:ℝ)
      let p := ((A.D i).p e:ℝ)
      let u := values L i e t
      let v := values a i y (p*t)
      values a i x (q*t) = u + v + g ∧
        (z i x).eval (q*t) = c + (Z i e).eval t + (z i y).eval (p*t) +
          bracket J u v/2 + bracket J (u+v) g/2

def Bounded (A : M.Sequence I) (E : ℕ → Finset I) (W : ℕ → ℝ)
    (d : ℕ) (L : Fin b → Coeff.Field I) (Z : Coeff.Field I) :=
  ∀ᶠ i in atTop, ∀ e ∈ E i, (∀ j, (L j i e).natDegree ≤ d) ∧
    (Z i e).natDegree ≤ d ∧ ∀ t : ℝ, |(A.D i).q e*t/W i - (A.D i).src e| ≤ 1 →
      (∀ j, |(L j i e).eval t| ≤ A.ε) ∧ |(Z i e).eval t| ≤ A.ε

structure Scene (A : M.Sequence I) (E : ℕ → Finset I) (W : ℕ → ℝ)
    (R : ℕ → ℕ) (d : ℕ) (J : Fin b → Fin b → ℤ)
    (a : Fin b → Coeff.Field ℝ) (z : Coeff.Field ℝ) : Prop where
  many : ∃ δ, Coeff.Many A E δ
  huge : Coeff.Huge A.Y R
  width : ∀ᶠ i in atTop, 0<W i ∧ W i ≤ 2*R i
  degree : ∀ j, Coeff.Level (Coeff.ends A E) d (a j)
  bound : ∀ j, Coeff.Controlled A.Y R (Coeff.ends A E) (a j)
  vertical : Coeff.Level (Coeff.ends A E) (d+d) z
  central : Coeff.Controlled A.Y R (Coeff.ends A E) z
  skew : Skew J
  edges : ∃ m L Z, 0 < m ∧ Law A E J m a z L Z ∧ Bounded A E W d L Z
end
end Liouville.Tile
