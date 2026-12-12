import Liouville.CoeffModel
import Liouville.CoeffReduce
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}
variable {x r : Fin h → Field ℝ} {l g : Fin h → Field I}
variable {J : Fin z → Fin h → Fin h → ℝ}
  {y s : Fin z → Field ℝ} {k f : Fin z → Field I}


def centralError (A : M.Sequence I) (J : Fin z → Fin h → Fin h → ℝ)
    (x : Fin h → Field ℝ) (l g : Fin h → Field I) (k : Fin z → Field I) :=
  fun v => k v + crossTerm (J v) l (dst A ∘ x) +
    crossTerm (J v) (l + dst A ∘ x) g

def vertical (J : Fin z → Fin h → Fin h → ℝ) (x r : Fin h → Field ℝ)
    (y : Fin z → Field ℝ) :=
  fun v => y v - crossTerm (J v) x r

def transported (A : M.Sequence I) (J : Fin z → Fin h → Fin h → ℝ)
    (r : Fin h → Field ℝ) (g : Fin h → Field I) (f : Fin z → Field I) :=
  fun v => f v + crossTerm (J v) (dst A ∘ r) (adjusted A g r) -
    crossTerm (J v) g (src A ∘ r)

structure Coupled (A : M.Sequence I) (E : ℕ → Finset I) (R : ℕ → ℕ) (d b : ℕ)
    (J : Fin z → Fin h → Fin h → ℝ) (x : Fin h → Field ℝ) (l g : Fin h → Field I)
    (y : Fin z → Field ℝ) (k f : Fin z → Field I) : Prop where
  base : Split A E R d b x l g
  degree : ∀ v, Level (ends A E) d (y v)
  correction : ∀ v, Level E d (f v)
  fixed : ∀ v, Fixed b E (f v)
  error : ∀ v, Controlled A.Y R E (k v)
  law : ∀ v, Same E (change A (y v)) (f v + centralError A J x l g k v)
end
end Liouville.Coeff
