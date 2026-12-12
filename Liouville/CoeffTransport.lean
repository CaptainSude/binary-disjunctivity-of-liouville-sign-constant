import Liouville.CoeffCoupled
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


private theorem replace_first (s : Split A E R d b x l g)
    (J : Fin h → Fin h → ℝ) (w : Fin h → Field I) :
    Same E (crossTerm J (src A ∘ x) w) (crossTerm J (l + dst A ∘ x + g) w) := by
  have hh : ∀ᶠ i in atTop, ∀ u, ∀ e ∈ E i, change A (x u) i e = (g u + l u) i e :=
    eventually_all.mpr s.law
  filter_upwards [hh] with i hi e he
  have hl (u : Fin h) :
      (src A ∘ x) u i e = (l + dst A ∘ x + g) u i e := by
    have ht := hi u e he
    simp only [change,Pi.sub_apply,Pi.add_apply,Function.comp_apply] at ht ⊢
    rw [sub_eq_iff_eq_add.mp ht]
    abel
  simp only [crossTerm,sum_apply,Pi.mul_apply,hl]

private theorem transport_identity (A : M.Sequence I)
    (J : Fin z → Fin h → Fin h → ℝ) (x r : Fin h → Field ℝ)
    (l g : Fin h → Field I) (k f : Fin z → Field I) (v : Fin z) :
    f v + centralError A J x l g k v -
      (crossTerm (J v) (l + dst A ∘ x + g) (src A ∘ r) -
        crossTerm (J v) (dst A ∘ x) (dst A ∘ r)) =
      transported A J r g f v + centralError A J (x-r) l (adjusted A g r) k v := by
  have hg : adjusted A g r = g - (src A ∘ r - dst A ∘ r) := rfl
  have hd : dst A ∘ (x-r) = dst A ∘ x - dst A ∘ r := by
    funext u
    simp
  simp only [transported,centralError,hd,hg,crossTerm_add_left,
    crossTerm_sub_left,crossTerm_sub_right]
  abel

theorem Coupled.transport (s : Coupled A E R d b J x l g y k f)
    (r : Fin h → Field ℝ) (v : Fin z) :
    Same E (change A (vertical J x r y v))
      (transported A J r g f v + centralError A J (x-r) l (adjusted A g r) k v) := by
  rw [← transport_identity,vertical,change,map_sub,map_sub,src_crossTerm,dst_crossTerm]
  have hh := replace_first s.base (J v) (src A ∘ r)
  filter_upwards [hh,s.law v] with i hi he e hu
  have hx := he e hu
  simp only [change,Pi.sub_apply] at hx ⊢
  rw [hi e hu,← hx]
  abel
end
end Liouville.Coeff
