import Liouville.CyclicTransfer
namespace Liouville.Residues.Cyclic
open Finset Filter
noncomputable section
variable {k M N x : ℕ}

def primeWeight (M q : ℕ) : ℝ :=
  if (M+1+q).Prime then 1/((intervalPrimes M).card:ℝ) else 0

theorem prime_sum (M : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ range M, primeWeight M q * g (M+1+q) =
    (∑ p ∈ intervalPrimes M, g p) / (intervalPrimes M).card := by
  simp only [primeWeight,ite_mul,zero_mul,one_div,inv_mul_eq_div,← sum_filter]
  rw [sum_div]
  apply sum_bij (fun q _ => M+1+q)
  · intro q h
    obtain ⟨hq,hp⟩ := mem_filter.mp h
    exact in_interval.mpr ⟨by have := mem_range.mp hq; omega,hp⟩
  · intros; omega
  · intro p h
    obtain ⟨⟨hl,hu⟩,hp⟩ := in_interval.mp h
    have eq : M+1+(p-(M+1)) = p := by omega
    exact ⟨p-(M+1),mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [eq]⟩,eq⟩
  · intros; rfl

theorem prime_total (hm : 0 < (intervalPrimes M).card) :
    ∑ q ∈ range M, primeWeight M q = 1 := by
  simpa [hm.ne'] using prime_sum M (fun _ => 1)

def reduced (M W : ℕ) := (range M).filter (fun q => Nat.Coprime (M+1+q) W)

def roughWeight (M W q : ℕ) : ℝ :=
  if Nat.Coprime (M+1+q) W then 1/((reduced M W).card:ℝ) else 0

theorem rough_total {W : ℕ} (h : 0 < (reduced M W).card) :
    ∑ q ∈ range M, roughWeight M W q = 1 := by
  unfold roughWeight
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((reduced M W).card:ℝ)*(1/((reduced M W).card:ℝ)) = _
  rw [← mul_div_assoc,mul_one,div_self (by positivity)]

structure DenseWeights {k : ℕ} (w : Fin k → Bit) (x M W : ℕ) (target δ : ℝ) where
  nonempty : 0 < (reduced M W).card
  score : target = ∑ q ∈ range M, roughWeight M W q * meanOn x (signTest w (M+1+q))
  N : ℕ
  nz : NeZero N
  large : k*M ≤ N
  uniformity : @SmallCube k M N nz (fun q => roughWeight M W q - primeWeight M q) δ

theorem DenseWeights.compare {w : Fin k → Bit} {t δ η : ℝ} {W : ℕ} (D : DenseWeights w x M W t δ)
    (hx : 2 ≤ x) (hk : 0 < k) (hm : 0 < M) (hp : 0 < (intervalPrimes M).card)
    (hd : 0 ≤ δ) (shift : 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η) :
    t ≤ intervalScore w x M + 2*δ + η := by
  letI := D.nz
  have hf : ∑ q ∈ range M, |roughWeight M W q - primeWeight M q| ≤ 2 := by
    have h (q : ℕ) (_ : q ∈ range M) : |roughWeight M W q - primeWeight M q| ≤ roughWeight M W q + primeWeight M q := by
      have hq : 0 ≤ primeWeight M q := by unfold primeWeight; split <;> positivity
      have hg : 0 ≤ roughWeight M W q := by unfold roughWeight; split <;> positivity
      simpa only [abs_of_nonneg hg,abs_of_nonneg hq] using abs_sub (roughWeight M W q) (primeWeight M q)
    have hh := sum_le_sum h
    rw [sum_add_distrib,rough_total D.nonempty,prime_total hp] at hh
    linarith
  have h := harmonic_contrast hx hk w hm D.large hd D.uniformity hf shift
  simp only [sub_mul,sum_sub_distrib,← D.score] at h
  rw [prime_sum M (fun p => meanOn x (signTest w p))] at h
  unfold intervalScore
  linarith

theorem good_shift {w : Fin k → Bit} {ε η : ℝ} {P : ℕ → ℕ} (h : GoodPath w ε P)
    (he : 0 < η) :
    ∀ᶠ (x : ℕ) in atTop, 1/((x:ℝ)+1)*((2*P x:ℕ):ℝ)*2 ≤ mass x (x^2)*η := by
  obtain ⟨D,R,hd,_,hh⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_gt (8/η)
  filter_upwards [hh,eventually_ge_atTop L] with x hx hxl
  have hm := harm_log hx.1
  have hp : (P x:ℝ) ≤ ((D*P x:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hd
  have hl : 8 ≤ ((x:ℝ)+1)*η := by
    have : (L:ℝ) ≤ x := by exact_mod_cast hxl
    nlinarith [(div_lt_iff₀ he).mp hL]
  have hm0 : 0 ≤ mass x (x^2) := by linarith [Nat.cast_nonneg (α := ℝ) (P x)]
  rw [← mul_div_right_comm,← mul_div_right_comm,div_le_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl hm0]

end
end Liouville.Residues.Cyclic
