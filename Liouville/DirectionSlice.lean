import Liouville.RegularBridge

namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x d L T : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

abbrev Directions := Fin d → Fin (modulus s f)

def residueDir (r : ℕ) (b : Box d L) : Directions s f := fun i =>
  let t := (r:ℤ) * (b.val.2 i).val
  ⟨(t % modulus s f).toNat, by
    have hp : 0 < (modulus s f:ℤ) := by exact_mod_cast modulus_pos s f
    have := Int.emod_lt_of_pos t hp
    omega⟩

def sliceMean (g w : Row) (z : ℚ) (L r start : ℕ) (u : Directions s f) :=
  (∑ b : Box d L with residueDir s f r b = u, values s f g w z r start b) /
    (Fintype.card (Box d L):ℝ)

def sliceDiff (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) (u : Directions s f) :=
  sliceMean s f g w z (size j p) p (offset j p) u -
    sliceMean s f g w z T 1 (j.val*T-1) u

theorem slice_sum (g w : Row) (z : ℚ) (L r start : ℕ) :
    ∑ u, sliceMean s f g w z L r start u =
      partMean s g w z d (fun t : Fin L => r*(start+t.val+1)) f := by
  unfold sliceMean
  rw [← sum_div,sum_fiberwise]
  rfl

theorem diff_sum (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) :
    ∑ u, sliceDiff s f g w z j p u = partDiff s g w z d j p f := by
  simp only [sliceDiff,sum_sub_distrib,slice_sum,one_mul,partDiff]

abbrev SliceIndex (s : Finset (Band a x)) (d : ℕ) := Σ f : Assignment s d, Directions s f

def sliceWeight : ℝ := distinctWeight (choiceCost s) f / Fintype.card (Directions s f)

theorem sliceWeight_pos : 0 ≤ sliceWeight s f :=
  div_nonneg (prod_nonneg fun _ _ => cost_nonneg s _) (by positivity)

theorem slice_total (d : ℕ) :
    ∑ k : SliceIndex s d, sliceWeight s k.1 =
      ∑ f : Assignment s d, distinctWeight (choiceCost s) f := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro l _
  have hp : 0 < Fintype.card (Directions s l) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact pow_pos (modulus_pos s l) _
  simp only [sliceWeight,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem sliced_cube (g w : Row) (z : ℚ) (j : Index x T) (p d : ℕ) :
    let v := groupLift s g - (z:ℝ) • w
    cubeMean d (subrow j p v) - cubeMean d (restrict T (j.val*T-1) v) =
      ∑ k : SliceIndex s d, sliceDiff s k.1 g w z j p k.2 := by
  dsimp only
  rw [cube_diff,Fintype.sum_sigma]
  simp only [diff_sum]

end
end Liouville.Interval
