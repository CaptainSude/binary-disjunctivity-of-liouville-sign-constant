import Liouville.MangoldtWeights
import Mathlib.Data.Nat.Totient
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section
variable {M W : ℕ} {δ : ℝ}

theorem count_algebra (j n : ℕ)
    (h : 1/2 < Real.log ((2^j:ℕ):ℝ) * n / ((2^j:ℕ):ℝ)) :
    ((2^j:ℕ):ℝ) ≤ 2*Real.log 2*j*n := by
  have hh := (lt_div_iff₀ (by positivity : 0 < ((2^j:ℕ):ℝ))).mp h
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hh]

theorem PrimeAsymptotics.dyadic (pnt : PrimeAsymptotics) : DyadicCount := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((tendsto_order.mp pnt.1).1 (1/2) (by norm_num))
  refine ⟨2*Real.log 2,by positivity,B,?_⟩
  intro j hj
  exact count_algebra j (intervalPrimes (2^j)).card (hB (2^j) (hj.trans Nat.lt_two_pow_self.le))

def rho (M W q : ℕ) : ℝ :=
  if Nat.Coprime (M+1+q) W then (W:ℝ)/W.totient/M else 0

theorem reduced_count (hw : 0 < W) (M : ℕ) :
    |((reduced M W).card:ℝ) - M*((W.totient:ℝ)/W)| ≤ W := by
  let f (q : ℕ) : ℝ := if Nat.Coprime q W then 1 else 0
  have per (q : ℕ) : f (q+W) = f q := by simp [f,Nat.coprime_add_self_left]
  have eq : ∑ q ∈ range W, f q = (W.totient:ℝ) := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.totient_eq_card_coprime]
    congr 2
    ext i
    simp only [mem_filter]; exact and_congr Iff.rfl Nat.coprime_comm
  let r := (W.totient:ℝ)/W
  have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le W)
  have hr0 : 0 ≤ r := by unfold r; positivity
  let g := fun q => f (M+1+q)-r
  have hper (q : ℕ) : g (q+W) = g q := by simp only [g,← Nat.add_assoc,per]
  have hz : ∑ q ∈ range W, g q = 0 := by
    unfold g r
    rw [sum_sub_distrib,shifted_period per,eq,sum_const,card_range,nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity),sub_self]
  have hb (q : ℕ) : |g q| ≤ 1 := by
    unfold g f
    split <;> rw [abs_le] <;> constructor <;> linarith
  have h := prefix_bound hw hper hz hb M
  unfold g f at h
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at h
  exact h

theorem rho_distance (hw : 0 < W) (hm : W ≤ M) :
    ∑ q ∈ range M, |roughWeight M W q - rho M W q| ≤ ((W:ℝ)*W/W.totient)/M := by
  have hm' := hw.trans_le hm
  have ht := Nat.totient_pos.mpr hw
  have hr := reduced_pos hw hm
  have h (q : ℕ) : |roughWeight M W q - rho M W q| =
      if (M+1+q).Coprime W then |1/((reduced M W).card:ℝ) - (W:ℝ)/W.totient/M| else 0 := by
    unfold roughWeight rho
    split <;> simp
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((reduced M W).card:ℝ)*_ ≤ _
  have h0 := mul_le_mul_of_nonneg_right (reduced_count hw M)
    (show 0 ≤ (W:ℝ)/W.totient/M by positivity)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (reduced M W).card),← abs_mul]
  convert h0 using 1
  · rw [← abs_of_nonneg (by positivity : 0 ≤ (W:ℝ)/W.totient/M),← abs_mul]
    rw [abs_of_pos (by positivity : 0 < ((reduced M W).card:ℝ)),abs_of_pos (by positivity : 0 < (W:ℝ)/W.totient/M),← abs_neg ((↑(reduced M W).card - (M:ℝ)*(W.totient/W))*((W:ℝ)/W.totient/M))]
    congr 1
    field_simp
    ring
  · ring

end
end Liouville.Residues.Cyclic
