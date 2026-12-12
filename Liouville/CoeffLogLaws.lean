import Liouville.CoeffCoupled
namespace Liouville.Coeff
open Finset Tower Filter Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I}

private theorem eval_source (A : M.Sequence I) (f : Field ℝ) (i : ℕ) (e : I) (t : ℝ) :
    (src A f i e).eval t = (f i ((A.D i).src e)).eval ((A.D i).q e*t) := by
  change ((f i ((A.D i).src e)).comp (C ((A.D i).q e:ℝ)*X)).eval t = _
  rw [eval_comp,eval_mul,eval_C,eval_X]

private theorem eval_target (A : M.Sequence I) (f : Field ℝ) (i : ℕ) (e : I) (t : ℝ) :
    (dst A f i e).eval t = (f i ((A.D i).dst e)).eval ((A.D i).p e*t) := by
  change ((f i ((A.D i).dst e)).comp (C ((A.D i).p e:ℝ)*X)).eval t = _
  rw [eval_comp,eval_mul,eval_C,eval_X]

/-- The multiplicative edge equation gives an additive horizontal equation
and a vertical equation with the two bilinear correction terms. -/
theorem log_laws (C : Chart M) (D : Rescaled A)
    (X : Logs M (ends A D.E) D.path) (L : Logs M D.E D.left) (F : Logs M D.E D.right) :
    (∀ u, Same D.E (change A (X.x u)) (F.x u + L.x u)) ∧
    (∀ v, Same D.E (change A (X.z v)) (F.z v + centralError A C.J X.x L.x F.x L.z v)) := by
  constructor
  · intro u
    filter_upwards [X.hor,L.hor,F.hor,D.law] with i hx hl hf hd e he
    have hs : (A.D i).src e ∈ ends A D.E i :=
      mem_union_left _ (mem_image_of_mem _ he)
    have ht : (A.D i).dst e ∈ ends A D.E i :=
      mem_union_right _ (mem_image_of_mem _ he)
    apply Polynomial.funext
    intro t
    simp only [change,Pi.sub_apply,Pi.add_apply,eval_sub,eval_add,eval_source,eval_target,
      hx _ hs,hx _ ht,hl _ he,hf _ he,hd _ he,C.hor]
    ring
  intro v
  filter_upwards [X.hor,L.hor,F.hor,X.ver,L.ver,F.ver,D.law] with
    i hx hl hf hx' hl' hf' hd e he
  have hs : (A.D i).src e ∈ ends A D.E i :=
    mem_union_left _ (mem_image_of_mem _ he)
  have ht : (A.D i).dst e ∈ ends A D.E i :=
    mem_union_right _ (mem_image_of_mem _ he)
  apply Polynomial.funext
  intro t
  simp only [change,centralError,crossTerm,numberField,Function.comp_apply,
    Pi.sub_apply,Pi.add_apply,Pi.mul_apply,sum_apply,eval_sub,eval_add,eval_mul,eval_C,
    eval_finset_sum,eval_source,eval_target,hx _ ht,hl _ he,hf _ he,
    hx' _ hs,hx' _ ht,hl' _ he,hf' _ he,hd _ he,C.ver,C.hor]
  ring
end
end Liouville.Coeff
