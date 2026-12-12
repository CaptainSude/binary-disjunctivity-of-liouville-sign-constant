import Liouville.CoeffRemoval
import Liouville.CoeffDiff
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}


abbrev Field (α : Type) := ℕ → α → Polynomial ℝ

def Level (V : ℕ → Finset α) (d : ℕ) (a : Field α) :=
  ∀ᶠ i in atTop, ∀ x ∈ V i, (a i x).natDegree ≤ d

def atOrd (a : Field α) (j : ℕ) := fun i x => (a i x).coeff j

def Controlled (Y R : ℕ → ℕ) (V : ℕ → Finset α) (a : Field α) :=
  ∀ j : ℕ, Small Y R j V (atOrd a j)

def Fixed (b : ℕ) (V : ℕ → Finset α) (a : Field α) :=
  ∀ j : ℕ, Rational b V (atOrd a j)

def Same (V : ℕ → Finset α) (a f : Field α) :=
  ∀ᶠ i in atTop, ∀ x ∈ V i, a i x = f i x

def src (A : M.Sequence I) : Field ℝ →+* Field I where
  toFun a := fun i e => (a i ((A.D i).src e)).comp (C ((A.D i).q e:ℝ)*X)
  map_zero' := by ext i e : 2; simp
  map_one' := by ext i e : 2; simp
  map_add' := by intros; ext i e : 2; simp
  map_mul' := by intros; ext i e : 2; simp

def dst (A : M.Sequence I) : Field ℝ →+* Field I where
  toFun a := fun i e => (a i ((A.D i).dst e)).comp (C ((A.D i).p e:ℝ)*X)
  map_zero' := by ext i e : 2; simp
  map_one' := by ext i e : 2; simp
  map_add' := by intros; ext i e : 2; simp
  map_mul' := by intros; ext i e : 2; simp

def change (A : M.Sequence I) (a : Field ℝ) := src A a - dst A a

def numberField (r : ℝ) : Field α := fun _ _ => C r
end
end Liouville.Coeff
