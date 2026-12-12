import Liouville.SliceBound
namespace Liouville.Interval
open Fit Finset Residues Subgrid
noncomputable section
variable {x T d B n : ℕ} {a η C P τ : ℝ}
  {s v : Finset (Band a x)} {g w : Row} {z : ℚ}

def SliceParts (s v : Finset (Band a x)) (g w : Row) (z : ℚ) (d T B n : ℕ) (η C : ℝ) :=
  ∀ j : Index x T, ∀ f : SliceIndex s d, ∃ bad : Finset ℕ, Reduction B n bad ∧
    ∀ i : v, |sliceDiff s f.1 g w z j (prime v i) f.2| ≤
      sliceWeight s f.1 * (η + C * (if prime v i ∈ bad then 1 else 0))

theorem assemble_slices (h : SliceParts s v g w z d T B n η C) (hz : 0 < bandMass a x)
    (he : 0 ≤ η) (hc : 0 ≤ C) (hp : 0 ≤ P) (hv : ∀ i, weight v i ≤ P)
    (hb : (∑ f : SliceIndex s d, sliceWeight s f.1) *
      (η + C * (Subgrid.cap B n * P)) ≤ τ^(2^d)) :
    Compare v T d (groupLift s g - (z:ℝ) • w) τ := by
  intro j
  choose bad hr hd using h j
  let e := (Fintype.equivFin (SliceIndex s d)).symm
  let W := fun f : SliceIndex s d => sliceWeight s f.1
  have hw (f) : 0 ≤ W f := sliceWeight_pos s f.1
  refine ⟨{
    pieces := Fintype.card (SliceIndex s d)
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
    rw [sliced_cube]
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

def Sliced (s v : Finset (Band a x)) (g w : Row) (z : ℚ) (d T B n : ℕ) (η : ℝ) :=
  ∀ j : Index x T, ∀ f : SliceIndex s d, ∃ bad : Finset ℕ, Reduction B n bad ∧
    ∀ i : v, prime v i ∉ bad → |sliceDiff s f.1 g w z j (prime v i) f.2| ≤
      sliceWeight s f.1 * η

theorem sliced_parts (s : Finset (Band a x)) {v : Finset (Band a x)} {g w : Row} {z : ℚ} {T B n : ℕ} {η K : ℝ}
    (h : Sliced s v g w z d T B n η) (hd : Disjoint s v)
    (ht : ∀ f : Assignment s d, modulus s f ≤ T)
    (hm : ∀ (j : Index x T) (i : v) (f : Assignment s d), modulus s f ≤ size j (prime v i))
    (he : 0 ≤ η) (hk : 0 ≤ K) (ha : ∀ t i, |atomValue s g w z t i| ≤ K) :
    SliceParts s v g w z d T B n η (2 * allowance d K) := by
  intro j f
  obtain ⟨bad,hr,hb⟩ := h j f
  refine ⟨bad,hr,fun i => ?_⟩
  by_cases hi : prime v i ∈ bad
  · rw [if_pos hi,mul_one]
    have hc : ∀ l : s, Nat.Coprime (prime s l) (prime v i) := by
      intro l
      apply (Nat.coprime_primes (logBand_mem.mp l.val.property).1
        (logBand_mem.mp i.val.property).1).mpr
      intro heq
      exact Finset.disjoint_left.mp hd l.property ((Subtype.ext heq : l.val = i.val).symm ▸ i.property)
    apply (slice_diff_bound s f.1 g w z j (prime v i) f.2 hc (ht f.1) (hm j i f.1) hk ha).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he)
      (sliceWeight_pos s f.1)
  simpa only [if_neg hi,mul_zero,add_zero] using hb i hi

end
end Liouville.Interval
