import Liouville.CubeAssignment
namespace Liouville.Interval
open Fit Finset Residues Subgrid
noncomputable section
variable {x T d B n : ℕ} {a η C P τ : ℝ}
  {s v : Finset (Band a x)} {g w : Row} {z : ℚ}

def Parts (s v : Finset (Band a x)) (g w : Row) (z : ℚ) (d T B n : ℕ) (η C : ℝ) :=
  ∀ j : Index x T, ∀ f : Assignment s d, ∃ bad : Finset ℕ, Reduction B n bad ∧
    ∀ i : v, |partDiff s g w z d j (prime v i) f| ≤
      distinctWeight (choiceCost s) f * (η + C * (if prime v i ∈ bad then 1 else 0))

theorem assemble (h : Parts s v g w z d T B n η C) (hz : 0 < bandMass a x)
    (he : 0 ≤ η) (hc : 0 ≤ C) (hp : 0 ≤ P) (hv : ∀ i, weight v i ≤ P)
    (hb : (∑ f : Assignment s d, distinctWeight (choiceCost s) f) *
      (η + C * (Subgrid.cap B n * P)) ≤ τ^(2^d)) :
    Compare v T d (groupLift s g - (z:ℝ) • w) τ := by
  intro j
  choose bad hr hd using h j
  let e := (Fintype.equivFin (Assignment s d)).symm
  let W := fun f : Assignment s d => distinctWeight (choiceCost s) f
  have hw (f) : 0 ≤ W f := prod_nonneg fun _ _ => cost_nonneg s _
  refine ⟨{
    pieces := Fintype.card (Assignment s d)
    weight := fun k => W (e k)*C
    pos := fun _ => mul_nonneg (hw _) hc
    bad := fun k => bad (e k)
    B := B
    dimension := n
    reduce := fun k => hr (e k)
    injective := fun _ _ h => Subtype.ext (Subtype.ext h)
    peak := P
    nonneg := hp
    small := hv
    base := (∑ f, W f)*η
    majorize := ?_
    budget := ?_ }⟩
  · intro i
    rw [cube_diff]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := univ) (fun f _ => hd f i)).trans_eq
    simp only [mul_add,sum_add_distrib,← sum_mul]
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro k
    exact mul_assoc _ _ _
  rw [← sum_mul,Equiv.sum_comp e W]
  apply le_trans _ hb
  rw [mul_add]
  apply add_le_add (mul_le_of_le_one_left (mul_nonneg (sum_nonneg fun _ _ => hw _) he)
    (weight_sum v hz))
  exact (mul_assoc _ _ _).le

end
end Liouville.Interval
