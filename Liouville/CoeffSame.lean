import Liouville.CoeffField
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}
variable {a f g : Field α}


theorem Controlled.mono (h : Controlled Y R V a) (hs : ∀ᶠ i in atTop, W i ⊆ V i) :
    Controlled Y R W a := fun j => (h j).mono hs

theorem Fixed.mono (h : Fixed b V a) (hs : ∀ᶠ i in atTop, W i ⊆ V i) :
    Fixed b W a := fun j => (h j).mono hs

theorem Fixed.multiple (h : Fixed b V a) (hd : b ∣ c) : Fixed c V a :=
  fun j => (h j).multiple hd

theorem Same.mono (h : Same V a f) (hs : ∀ᶠ i in atTop, W i ⊆ V i) :
    Same W a f := (h.and hs).mono fun _ hi x hx => hi.1 x (hi.2 hx)

theorem Controlled.congr (h : Controlled Y R V a) (hs : Same V a f) :
    Controlled Y R V f := by
  intro j
  apply (h j).congr
  filter_upwards [hs] with i hi x hx
  simp only [atOrd,hi x hx]

theorem Fixed.congr (h : Fixed b V a) (hs : Same V a f) : Fixed b V f := by
  intro j
  filter_upwards [h j,hs] with i hi he x hx
  simpa only [atOrd,he x hx] using hi x hx

theorem Same.symm (h : Same V a f) : Same V f a :=
  Eventually.mono h fun _ hi x hx => (hi x hx).symm

theorem Same.trans (h : Same V a f) (h' : Same V f g) : Same V a g :=
  (h.and h').mono fun _ hi x hx => (hi.1 x hx).trans (hi.2 x hx)

theorem Same.sub (h : Same V a f) (g : Field α) : Same V (a-g) (f-g) := by
  filter_upwards [h] with i hi x hx
  simp only [Pi.sub_apply,hi x hx]

theorem Same.refl (V : ℕ → Finset α) (a : Field α) : Same V a a :=
  Eventually.of_forall (fun _ _ _ => rfl)
end
end Liouville.Coeff
