import Mathlib.Analysis.Normed.Operator.Completeness
import Liouville.LimitSpace

namespace Liouville.LimitSpace
open scoped RealInnerProductSpace
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {q : V → V → ℝ}
    (S : LimitSpace V q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem square (x : V) : ‖S.inc x‖ ^ 2 = q x x := by
  rw [← S.read,real_inner_self_eq_norm_sq]

theorem extend (f : V →ₗ[ℝ] E) (C : ℝ) (hf : ∀ x, ‖f x‖ ≤ C * ‖S.inc x‖) :
    ∃! T : S.H →L[ℝ] E, ∀ x, T (S.inc x) = f x := by
  have well {x y : V} (h : S.inc x = S.inc y) : f x = f y := by
    have hb := hf (x-y)
    rw [map_sub,map_sub,h,sub_self,norm_zero,mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  let R := LinearMap.range S.inc
  let g : R → E := fun z => f (Classical.choose z.property)
  have eq (z : R) (x : V) (h : S.inc x = z.val) : g z = f x :=
    well ((Classical.choose_spec z.property).trans h.symm)
  let L : R →ₗ[ℝ] E :=
    { toFun := g
      map_add' := by
        rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
        rw [eq _ (x+y) (map_add S.inc x y),eq _ x rfl,eq _ y rfl,map_add]
      map_smul' := by
        rintro r ⟨_,x,rfl⟩
        rw [eq _ (r • x) (map_smul S.inc r x),eq _ x rfl,map_smul]
        rfl }
  have bound : ∀ z, ‖L z‖ ≤ C * ‖z‖ := by
    rintro ⟨_,x,rfl⟩
    exact (congrArg norm (eq _ x rfl)).le.trans (hf x)
  have hd : DenseRange R.subtypeL := by
    apply S.dense.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨S.inc.rangeRestrict x,rfl⟩
  have hi : Isometry R.subtypeL := fun _ _ => rfl
  let T := (L.mkContinuous C bound).extend R.subtypeL hd hi.isUniformInducing
  have ht (x : V) : T (S.inc x) = f x := by
    exact ((L.mkContinuous C bound).extend_eq R.subtypeL hd hi.isUniformInducing
      (S.inc.rangeRestrict x)).trans (eq _ x rfl)
  refine ⟨T,ht,fun U hu => ContinuousLinearMap.coeFn_injective ?_⟩
  exact S.dense.equalizer U.continuous T.continuous (funext fun x => (hu x).trans (ht x).symm)

end
end Liouville.LimitSpace
