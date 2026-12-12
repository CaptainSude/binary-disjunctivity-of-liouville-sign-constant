import Liouville.CubeSpacing
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x d L : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

def used := univ.filter (fun i : s => some i ∈ univ.image f)
def primesOf := (used s f).image (prime s)
def modulus := ∏ q ∈ primesOf s f, q

theorem assigned (q : ℕ) (hq : q ∈ primesOf s f) :
    ∃ i : s, prime s i = q ∧ ∃ A, f (vertexEquiv d A) = some i := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp hi).2
  exact ⟨i,rfl,(vertexEquiv d).symm j,by simpa using hj⟩

theorem assigned_prime (q : ℕ) (hq : q ∈ primesOf s f) : Nat.Prime q := by
  obtain ⟨i,rfl,_⟩ := assigned s f q hq
  exact (logBand_mem.mp i.val.property).1

theorem modulus_pos : 0 < modulus s f :=
  prod_pos fun q hq => (assigned_prime s f q hq).pos

theorem weight_modulus : distinctWeight (choiceCost s) f = (modulus s f : ℝ)⁻¹ := by
  have hi : Function.Injective (prime s) := fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [distinctWeight,modulus,primesOf,prod_image hi.injOn,Nat.cast_prod,← prod_inv_distrib]
  let U := (used s f).image (some : s → Option s)
  have hs : U ⊆ univ.image f := by
    intro o ho
    obtain ⟨i,h,rfl⟩ := mem_image.mp ho
    exact (mem_filter.mp h).2
  have he : ∏ o ∈ U, choiceCost s o = ∏ o ∈ univ.image f, choiceCost s o := by
    apply prod_subset hs
    intro o ho hn
    cases o with
    | none => rfl
    | some i => exact False.elim (hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ho⟩,rfl⟩))
  rw [← he]
  unfold U
  rw [prod_image (Option.some_injective _).injOn]
  simp [choiceCost]

def values (g w : Row) (z : ℚ) (r start : ℕ) (b : Box d L) :=
  ∏ A, atomValue s g w z (r*(start+(atV b A).val+1)) (f (vertexEquiv d A))

theorem support_count (g w : Row) (z : ℚ) (r start : ℕ)
    (hc : ∀ i : s, Nat.Coprime (prime s i) r) (hm : modulus s f ≤ L) :
    (univ.filter (fun b : Box d L => values s f g w z r start b ≠ 0)).card *
      modulus s f ≤ 2 * cost d * Fintype.card (Box d L) := by
  apply vertex_density _ _ r start (assigned_prime s f) _ hm ((modulus_pos s f).trans_le hm)
  · intro q hq
    obtain ⟨i,rfl,A,hA⟩ := assigned s f q hq
    refine ⟨A,fun b hb => ?_⟩
    by_contra hn
    apply (mem_filter.mp hb).2
    apply prod_eq_zero (mem_univ A)
    simp [hA,atomValue,liftDiv,hn]
  intro q hq
  obtain ⟨i,rfl,_⟩ := assigned s f q hq
  exact hc i

def allowance (d : ℕ) (K : ℝ) : ℝ := 2 * cost d * K^(2^d)

theorem part_bound (g w : Row) (z : ℚ) (r start : ℕ)
    (hc : ∀ i : s, Nat.Coprime (prime s i) r) (hm : modulus s f ≤ L)
    {K : ℝ} (hk : 0 ≤ K) (ha : ∀ t i, |atomValue s g w z t i| ≤ K) :
    |partMean s g w z d (fun t : Fin L => r*(start+t.val+1)) f| ≤
      distinctWeight (choiceCost s) f * allowance d K := by
  let V : Box d L → ℝ := values s f g w z r start
  let S := univ.filter (fun b => V b ≠ 0)
  have hs : ∑ b ∈ S, V b = ∑ b, V b := by
    apply sum_subset (subset_univ S)
    intro b hb hn
    exact by_contra fun h => hn (mem_filter.mpr ⟨hb,h⟩)
  have hsum : |∑ b, V b| ≤ (S.card:ℝ)*K^(2^d) := by
    rw [← hs]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g := fun _ => K^(2^d)) ?_).trans_eq
    · simp
    intro b _
    unfold V values
    rw [Finset.abs_prod]
    apply (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ha _ _)).trans_eq
    simp [Vertex]
  have hn : (S.card:ℝ) * modulus s f ≤ 2 * (cost d:ℝ) * Fintype.card (Box d L) := by
    exact_mod_cast support_count s f g w z r start hc hm
  have hM : 0 < (modulus s f:ℝ) := by exact_mod_cast modulus_pos s f
  have hB := count_pos d ((modulus_pos s f).trans_le hm)
  change |(∑ b, V b) / (Fintype.card (Box d L):ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card (Box d L)),
    weight_modulus,div_le_iff₀ (by positivity),mul_assoc,le_inv_mul_iff₀ hM]
  apply (mul_le_mul_of_nonneg_left hsum hM.le).trans
  unfold allowance
  nlinarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hk (2^d))]

theorem diff_bound {T : ℕ} (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ)
    (hc : ∀ i : s, Nat.Coprime (prime s i) p) (ht : modulus s f ≤ T)
    (hm : modulus s f ≤ size j p) {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ t i, |atomValue s g w z t i| ≤ K) :
    |partDiff s g w z d j p f| ≤ distinctWeight (choiceCost s) f * (2 * allowance d K) := by
  have h := part_bound s f g w z 1 (j.val*T-1) (fun _ => Nat.coprime_one_right _) ht hk ha
  simp only [one_mul] at h
  unfold partDiff
  rw [← mul_assoc, mul_comm _ (2:ℝ),mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (part_bound s f g w z p (offset j p) hc hm hk ha) h)

open Subgrid

def Regular (v : Finset (Band a x)) (g w : Row) (z : ℚ) (d T B n : ℕ) (η : ℝ) :=
  ∀ j : Index x T, ∀ f : Assignment s d, ∃ bad : Finset ℕ, Reduction B n bad ∧
    ∀ i : v, prime v i ∉ bad → |partDiff s g w z d j (prime v i) f| ≤
      distinctWeight (choiceCost s) f * η

theorem regular_parts {v : Finset (Band a x)} {g w : Row} {z : ℚ} {T B n : ℕ} {η K : ℝ}
    (h : Regular s v g w z d T B n η) (hd : Disjoint s v)
    (ht : ∀ f : Assignment s d, modulus s f ≤ T)
    (hm : ∀ (j : Index x T) (i : v) (f : Assignment s d), modulus s f ≤ size j (prime v i))
    (he : 0 ≤ η) (hk : 0 ≤ K) (ha : ∀ t i, |atomValue s g w z t i| ≤ K) :
    Parts s v g w z d T B n η (2 * allowance d K) := by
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
    apply (diff_bound s f g w z j (prime v i) hc (ht f) (hm j i f) hk ha).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he)
      (prod_nonneg fun _ _ => cost_nonneg s _)
  simpa only [if_neg hi,mul_zero,add_zero] using hb i hi

end
end Liouville.Interval
