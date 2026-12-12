import Liouville.LaunchLocal
import Liouville.LaunchPeriods
namespace Liouville.Launch
open Fit Tower NilCatalog Polynomial
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {q : ℕ}

theorem dilated {g : ℝ → m.H} (hg : Closure.Poly m.coord m.degree g) (u : ℝ) :
    Closure.Poly m.coord m.degree (fun t => g (u*t)) := by
  intro i
  obtain ⟨p,hp,he⟩ := hg i
  refine ⟨p.comp (C u * X),?_,fun t => ?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ X)).trans (by simpa using hp)
  rw [he,eval_comp,eval_mul,eval_C,eval_X]

/-- Put both the polynomial and the periodic mask in the absolute
coordinates of the interval beginning at x+1. -/
theorem present {y : Row} (x : ℕ) (hq : 0 < q) (hy : y ∈ masked B f q) :
    ∃ g : ℝ → m.H, Closure.Poly m.coord m.degree g ∧ ∃ v : ℕ → ℝ,
      (∀ j, |v j| ≤ 1) ∧ ∀ j, y j = v ((x+1+j)%q)*sample m f g (x+1+j) := by
  obtain ⟨u,hu,v,hv,he⟩ := rows (x:=x) hq hy
  obtain ⟨a,rfl,ha⟩ := m.paths u hu
  choose p hp hf using ha
  let g := fun t : ℝ => m.coord.symm (fun i => (p i).eval (t - (x+1:ℕ)))
  have hg : Closure.Poly m.coord m.degree g := by
    intro i
    refine ⟨(p i).comp (X - C ((x+1:ℕ):ℝ)),?_,fun t => ?_⟩
    · rw [natDegree_comp,natDegree_X_sub_C,mul_one]
      exact hp i
    simp only [g,Equiv.apply_symm_apply,eval_comp,eval_sub,eval_X,eval_C]
  refine ⟨g,hg,v,hv,fun j => ?_⟩
  have hj : g (x+1+j:ℕ) = a j := by
    apply m.coord.injective
    funext i
    rw [hf]
    simp only [g,Equiv.apply_symm_apply,Nat.cast_add,add_sub_cancel_left]
  rw [he,sample,hj]
  rfl
end
end Liouville.Launch
