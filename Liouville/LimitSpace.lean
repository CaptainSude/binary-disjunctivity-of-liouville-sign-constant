import Mathlib.Analysis.InnerProductSpace.Completion
import Liouville.Forecast

namespace Liouville
open Filter Topology Residues UniformSpace Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Realize a positive semidefinite form with dense image in a complete space.
The map need not be injective. -/
structure LimitSpace (V : Type) [AddCommGroup V] [Module ℝ V] (q : V → V → ℝ) where
  H : Type
  [group : NormedAddCommGroup H]
  [ip : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  inc : V →ₗ[ℝ] H
  dense : DenseRange inc
  read : ∀ x y, ⟪inc x, inc y⟫ = q x y

attribute [instance] LimitSpace.group LimitSpace.ip LimitSpace.complete

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def realizeCore (c : PreInnerProductSpace.Core ℝ V) : LimitSpace V c.inner := by
  letI := c
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : NormedSpace ℝ V := InnerProductSpace.Core.toNormedSpace
  letI : InnerProductSpace ℝ V :=
    { c with
      norm_sq_eq_re_inner := fun x => by
        change (Real.sqrt (c.inner x x))^2 = c.inner x x
        exact Real.sq_sqrt (c.re_inner_nonneg x) }
  exact { H := Completion V
          inc := Completion.toComplₗᵢ.toLinearMap
          dense := Completion.denseRange_coe
          read := fun x y => Completion.inner_coe x y }

def gram (X : ℕ → ℕ) (v : V →ₗ[ℝ] (ℕ → ℕ → ℝ)) (x y : V) (n : ℕ) :=
  meanOn (X n) (fun t => v x n t * v y n t)

variable {X : ℕ → ℕ} {v : V →ₗ[ℝ] (ℕ → ℕ → ℝ)} {q : V → V → ℝ}

def gramCore (h : ∀ x y, Tendsto (gram X v x y) atTop (𝓝 (q x y))) :
    PreInnerProductSpace.Core ℝ V where
  inner := q
  conj_inner_symm x y := by
    simp only [starRingEnd_apply,star_trivial]
    apply tendsto_nhds_unique (h y x)
    convert h x y using 1
    funext n
    simp only [gram,mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ q x x
    apply ge_of_tendsto (h x x)
    refine Eventually.of_forall fun n => ?_
    unfold gram meanOn weightedSum mass
    apply div_nonneg _ (sum_nonneg fun i _ => by positivity)
    exact sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_self_nonneg _)
  add_left x y z := by
    apply tendsto_nhds_unique (h _ _)
    change Tendsto (fun n => gram X v (x+y) z n) _ _
    simpa only [gram,meanOn,weightedSum,map_add,Pi.add_apply,add_mul,mul_add,
      sum_add_distrib,add_div] using (h x z).add (h y z)
  smul_left x y r := by
    simp only [starRingEnd_apply,star_trivial]
    apply tendsto_nhds_unique (h _ _)
    have he : gram X v (r • x) y = fun n => r * gram X v x y n := by
      funext n
      simp only [gram,meanOn,weightedSum,map_smul,Pi.smul_apply,smul_eq_mul,
        ← mul_div_assoc,mul_sum]
      congr 1
      apply sum_congr rfl
      intros
      ring
    rw [he]
    exact (h x y).const_mul r

def realizeGram (h : ∀ x y, Tendsto (gram X v x y) atTop (𝓝 (q x y))) :
    LimitSpace V q := realizeCore (gramCore h)

end
end Liouville
