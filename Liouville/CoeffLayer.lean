import Liouville.CoeffSame
import Liouville.CoeffDegree
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}
variable {x r : Fin h → Field ℝ} {l g : Fin h → Field I}


structure Split (A : M.Sequence I) (E : ℕ → Finset I) (R : ℕ → ℕ) (d b : ℕ)
    (x : Fin h → Field ℝ) (l g : Fin h → Field I) : Prop where
  den : 0 < b
  degree : ∀ u, Level (ends A E) d (x u)
  correction : ∀ u, Level E d (g u)
  fixed : ∀ u, Fixed b E (g u)
  error : ∀ u, Controlled A.Y R E (l u)
  law : ∀ u, Same E (change A (x u)) (g u + l u)

def adjusted (A : M.Sequence I) (g : Fin h → Field I) (r : Fin h → Field ℝ) :=
  fun u => g u - change A (r u)

structure Reduced (A : M.Sequence I) (E : ℕ → Finset I) (R : ℕ → ℕ) (d b : ℕ)
    (x r : Fin h → Field ℝ) (l g : Fin h → Field I) : Prop where
  den : 0 < b
  degR : ∀ u, Level (ends A E) d (r u)
  fixedR : ∀ u, Fixed b (ends A E) (r u)
  degree : ∀ u, Level (ends A E) d ((x-r) u)
  bound : ∀ u, Controlled A.Y R (ends A E) ((x-r) u)
  constant : ∀ u, Level E 0 (adjusted A g r u)
  fixed : ∀ u, Fixed b E (adjusted A g r u)
  size : ∀ u, Controlled A.Y R E (adjusted A g r u)
  law : ∀ u, Same E (change A ((x-r) u)) (adjusted A g r u + l u)

theorem Reduced.mono (hr : Reduced A E R d b x r l g) (hs : ∀ᶠ i in atTop, U i ⊆ E i) :
    Reduced A U R d b x r l g :=
  ⟨hr.den,fun u => (hr.degR u).mono (ends_mono hs A),
    fun u => (hr.fixedR u).mono (ends_mono hs A),
    fun u => (hr.degree u).mono (ends_mono hs A),
    fun u => (hr.bound u).mono (ends_mono hs A),
    fun u => (hr.constant u).mono hs,fun u => (hr.fixed u).mono hs,
    fun u => (hr.size u).mono hs,fun u => (hr.law u).mono hs⟩
end
end Liouville.Coeff
