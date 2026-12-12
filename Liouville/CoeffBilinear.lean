import Liouville.CoeffFieldAlgebra
import Liouville.CoeffDegree
namespace Liouville.Coeff
open Finset Tower Filter
noncomputable section

variable {α β : Type} {h b c d : ℕ} {Y R : ℕ → ℕ} {V : ℕ → Finset α}
  {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)} {M : Model P Γ}

/-- A scalar component of a bilinear operation in fixed coordinates. -/
def crossTerm (J : Fin h → Fin h → ℝ) (x y : Fin h → Field α) : Field α :=
  ∑ u, ∑ v, numberField (J u v) * (x u * y v)

theorem crossTerm_add_left (J : Fin h → Fin h → ℝ) (x y z : Fin h → Field α) :
    crossTerm J (x+y) z = crossTerm J x z + crossTerm J y z := by
  simp only [crossTerm,Pi.add_apply,add_mul,mul_add,sum_add_distrib]

theorem crossTerm_add_right (J : Fin h → Fin h → ℝ) (x y z : Fin h → Field α) :
    crossTerm J x (y+z) = crossTerm J x y + crossTerm J x z := by
  simp only [crossTerm,Pi.add_apply,mul_add,sum_add_distrib]

theorem crossTerm_sub_left (J : Fin h → Fin h → ℝ) (x y z : Fin h → Field α) :
    crossTerm J (x-y) z = crossTerm J x z - crossTerm J y z := by
  simp only [crossTerm,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]

theorem crossTerm_sub_right (J : Fin h → Fin h → ℝ) (x y z : Fin h → Field α) :
    crossTerm J x (y-z) = crossTerm J x y - crossTerm J x z := by
  simp only [crossTerm,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem map_crossTerm (f : Field α →+* Field β)
    (hf : ∀ r : ℝ, f (numberField r) = numberField r)
    (J : Fin h → Fin h → ℝ) (x y : Fin h → Field α) :
    f (crossTerm J x y) = crossTerm J (f ∘ x) (f ∘ y) := by
  simp only [crossTerm,map_sum,map_mul,hf,Function.comp_apply]

theorem src_crossTerm (A : M.Sequence I) (J : Fin h → Fin h → ℝ) (x y : Fin h → Field ℝ) :
    src A (crossTerm J x y) = crossTerm J (src A ∘ x) (src A ∘ y) := by
  apply map_crossTerm
  intro r
  ext i e : 2
  simp [src,numberField]

theorem dst_crossTerm (A : M.Sequence I) (J : Fin h → Fin h → ℝ) (x y : Fin h → Field ℝ) :
    dst A (crossTerm J x y) = crossTerm J (dst A ∘ x) (dst A ∘ y) := by
  apply map_crossTerm
  intro r
  ext i e : 2
  simp [dst,numberField]

variable {x y : Fin h → Field α}

theorem Controlled.crossTerm (J : Fin h → Fin h → ℝ)
    (hx : ∀ u, Controlled Y R V (x u)) (hy : ∀ v, Controlled Y R V (y v))
    (hg : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Controlled Y R V (Coeff.crossTerm J x y) := by
  unfold Coeff.crossTerm
  refine Controlled.sum univ _ (fun u _ => ?_) hg
  refine Controlled.sum univ _ (fun v _ => ?_) hg
  exact (Controlled.numberField (J u v) hg).mul ((hx u).mul (hy v) hg) hg

theorem Fixed.crossTerm {J : Fin h → Fin h → ℝ}
    (hJ : ∀ u v, Near b 0 (J u v))
    (hx : ∀ u, Fixed c V (x u)) (hy : ∀ v, Fixed d V (y v)) :
    Fixed (b*(c*d)) V (Coeff.crossTerm J x y) := by
  unfold Coeff.crossTerm
  refine Fixed.sum univ _ (fun u _ => ?_)
  refine Fixed.sum univ _ (fun v _ => ?_)
  exact (Fixed.numberField (hJ u v)).mul ((hx u).mul (hy v))

theorem Level.crossTerm (J : Fin h → Fin h → ℝ)
    (hx : ∀ u, Level V c (x u)) (hy : ∀ v, Level V d (y v)) :
    Level V (c+d) (Coeff.crossTerm J x y) := by
  unfold Coeff.crossTerm
  refine Level.sum univ _ (fun u _ => ?_)
  refine Level.sum univ _ (fun v _ => ?_)
  exact (Level.numberField.mul ((hx u).mul (hy v))).weaken (Nat.zero_add _).le

end
end Liouville.Coeff
