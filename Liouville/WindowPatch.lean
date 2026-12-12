import Liouville.WindowLayout
namespace Liouville.Fit.Layout
open Finset Residues OrbitPredictor
noncomputable section
attribute [local instance] Layout.fj
variable {x : ℕ} (L : Layout x)

theorem site_cost {R e z : ℝ} (hr : 0 ≤ R) (he : 0 ≤ e)
    (hw : L.width*R ≤ ((x:ℝ)+1)*e) (hz : |z| ≤ R)
    (j : L.J) (i : ℕ) (hi : i ∈ L.block j) :
    L.weight j*z ≤ 1/((i:ℝ)+1)*(z+e) := by
  have hu : (i:ℝ) ≤ L.last j := by exact_mod_cast L.upper j i hi
  have hs : (L.last j:ℝ) ≤ i + (L.width:ℝ) := by exact_mod_cast L.span j i hi
  have hl : (x:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp (L.inside j hi)).1
  have hd := mul_le_mul_of_nonneg_left (show -z ≤ R by linarith [(abs_le.mp hz).1])
    (sub_nonneg.mpr hu)
  have hd' := mul_le_mul_of_nonneg_right (show (L.last j:ℝ)-i ≤ L.width by linarith) hr
  unfold weight
  rw [one_div,one_div,inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show (x:ℝ)+1 ≤ L.last j+1 by linarith) he]

theorem joined {R e : ℝ} (hr : 0 ≤ R) (he : 0 ≤ e)
    (hw : L.width*R ≤ ((x:ℝ)+1)*e) {f : Row} (hf : ∀ t, |f t| ≤ R)
    (g : L.J → Row) (b : Row) (hb : ∀ t, |b t| ≤ 1)
    (hin : ∀ j, ∀ i ∈ L.block j, b (i+1) = g j (i+1))
    (hout : ∀ i ∈ Ico x (x^2), i ∉ L.sites → b (i+1) = 0) :
    ∑ j, L.μ j * L.avg j (fun t => f t * g j t) ≤ score x f b + e := by
  let F (i : ℕ) := 1/((i:ℝ)+1)*(f (i+1)*b (i+1)+e)
  have ht : meanOn x (fun t => f t*b t+e) ≤ score x f b + e := by
    rw [mean_add,mean_const L.positive]
    exact add_le_add (le_abs_self _) le_rfl
  apply le_trans _ ht
  simp_rw [L.weighted]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ L.positive.le
  apply le_trans (b := ∑ i ∈ L.sites, F i)
  · rw [sites,sum_biUnion L.disjoint]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro i hi
    rw [← hin j i hi]
    apply L.site_cost hr he hw _ j i hi
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hf _)
  apply sum_le_sum_of_subset_of_nonneg L.subset
  intro i hi ho
  unfold F
  rw [hout i hi ho,mul_zero,zero_add]
  positivity

end
end Liouville.Fit.Layout
