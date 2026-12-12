import Liouville.DistinctWeights
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x L T : ℕ} {a : ℝ} (s : Finset (Band a x)) (g w : Row) (z : ℚ)

def atomValue (t : ℕ) (v : Option s) : ℝ := match v with
  | none => -(z:ℝ)*w t
  | some i => -(bandMass a x)⁻¹ * liftDiv (prime s i) g t

theorem atom_sum (t : ℕ) :
    ∑ v, atomValue s g w z t v = (groupLift s g - (z:ℝ) • w) t := by
  rw [Fintype.sum_option]
  simp only [atomValue,← mul_sum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have he : ∑ i : s, liftDiv (prime s i) g t = groupSum s g t :=
    (sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) (fun i => liftDiv i.val g t)).symm
  rw [he,groupLift]
  ring

abbrev Assignment (s : Finset (Band a x)) (d : ℕ) := Fin (2^d) → Option s

def partMean (d : ℕ) (y : Fin L → ℕ) (f : Assignment s d) :=
  (∑ b : Box d L, ∏ A, atomValue s g w z (y (atV b A)) (f (vertexEquiv d A))) /
    (Fintype.card (Box d L):ℝ)

theorem part_expansion (d : ℕ) (y : Fin L → ℕ) :
    cubeMean d (fun i => (groupLift s g - (z:ℝ) • w) (y i)) =
    ∑ f : Assignment s d, partMean s g w z d y f := by
  unfold cubeMean diagonal mixed partMean
  rw [← sum_div,sum_comm (s := (univ : Finset (Assignment s d)))]
  congr 1
  apply sum_congr rfl
  intro b _
  let F := fun i : Fin (2^d) => atomValue s g w z (y (atV b ((vertexEquiv d).symm i)))
  apply Eq.trans (b := ∏ i, ∑ v, F i v)
  · apply Fintype.prod_equiv (vertexEquiv d)
    intro A
    simp only [F,Equiv.symm_apply_apply,atom_sum]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  symm
  apply Fintype.prod_equiv (vertexEquiv d)
  intro A
  simp [F]

def partDiff (d : ℕ) (j : Index x T) (p : ℕ) (f : Assignment s d) :=
  partMean s g w z d (fun t : Fin (size j p) => p*(offset j p+t.val+1)) f -
  partMean s g w z d (fun t : Fin T => j.val*T-1+t.val+1) f

theorem cube_diff (d : ℕ) (j : Index x T) (p : ℕ) :
    let v := groupLift s g - (z:ℝ) • w
    cubeMean d (subrow j p v) - cubeMean d (restrict T (j.val*T-1) v) =
      ∑ f, partDiff s g w z d j p f := by
  simp only [partDiff,sum_sub_distrib]
  exact congrArg₂ (· - ·) (part_expansion s g w z d (fun t : Fin (size j p) =>
    p*(offset j p+t.val+1))) (part_expansion s g w z d (fun t : Fin T => j.val*T-1+t.val+1))

end
end Liouville.Interval
