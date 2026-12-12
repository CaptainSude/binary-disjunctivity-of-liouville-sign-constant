import Liouville.SliceCount
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x d L : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

theorem slice_bound (g w : Row) (z : ℚ) (r start : ℕ) (u : Directions s f)
    (hc : ∀ i : s, Nat.Coprime (prime s i) r) (hm : modulus s f ≤ L)
    {K : ℝ} (hk : 0 ≤ K) (ha : ∀ t i, |atomValue s g w z t i| ≤ K) :
    |sliceMean s f g w z L r start u| ≤
      sliceWeight s f * allowance d K := by
  let V : Box d L → ℝ := values s f g w z r start
  let U := univ.filter (fun b : Box d L => residueDir s f r b = u)
  let S := U.filter (fun b => V b ≠ 0)
  have hs : ∑ b ∈ S, V b = ∑ b ∈ U, V b := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    exact by_contra fun h => hn (mem_filter.mpr ⟨hb,h⟩)
  have hsum : |∑ b ∈ U, V b| ≤ (S.card:ℝ)*K^(2^d) := by
    rw [← hs]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g := fun _ => K^(2^d)) ?_).trans_eq
    · simp
    intro b _
    unfold V values
    rw [Finset.abs_prod]
    apply (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ha _ _)).trans_eq
    simp [Vertex]
  have hn : (S.card:ℝ) * ((modulus s f:ℝ) * Fintype.card (Directions s f)) ≤ 2 * (cost d:ℝ) * Fintype.card (Box d L) := by
    exact_mod_cast slice_density s f g w z r start u hc hm
  have hp := modulus_pos s f
  have hM : 0 < (modulus s f:ℝ) * Fintype.card (Directions s f) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    positivity
  have hw : sliceWeight s f = ((modulus s f:ℝ) * Fintype.card (Directions s f))⁻¹ := by
    rw [sliceWeight,weight_modulus,div_eq_mul_inv,mul_inv]
  have hB := count_pos d ((modulus_pos s f).trans_le hm)
  change |(∑ b ∈ U, V b) / (Fintype.card (Box d L):ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card (Box d L)),
    hw,div_le_iff₀ (by positivity),mul_assoc,le_inv_mul_iff₀ hM]
  apply (mul_le_mul_of_nonneg_left hsum hM.le).trans
  unfold allowance
  nlinarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hk (2^d))]

theorem slice_diff_bound {T : ℕ} (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) (u : Directions s f)
    (hc : ∀ i : s, Nat.Coprime (prime s i) p) (ht : modulus s f ≤ T)
    (hm : modulus s f ≤ size j p) {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ t i, |atomValue s g w z t i| ≤ K) :
    |sliceDiff s f g w z j p u| ≤ sliceWeight s f * (2 * allowance d K) := by
  have h := slice_bound s f g w z 1 (j.val*T-1) u (fun _ => Nat.coprime_one_right _) ht hk ha
  unfold sliceDiff
  rw [← mul_assoc, mul_comm _ (2:ℝ),mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (slice_bound s f g w z p (offset j p) u hc hm hk ha) h)

end
end Liouville.Interval
