import Liouville.PeriodicWeights
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section
variable {k M W x : ℕ} {δ η : ℝ}

def ModelCube (k M W : ℕ) (δ : ℝ) : Prop :=
  ∃ N : ℕ, ∃ nz : NeZero N, k*M ≤ N ∧
    @SmallCube k M N nz (fun q => rho M W q - mangoldt M q) δ

theorem approximation (pnt : PrimeAsymptotics) (hw : 0 < W) (hd : 0 < δ) :
    ∀ᶠ M in atTop, 0 < (intervalPrimes M).card →
    ∑ q ∈ range M, |(roughWeight M W q - primeWeight M q) -
      (rho M W q - mangoldt M q)| ≤ 2*δ := by
  have ht : Tendsto (fun M : ℕ => ((W:ℝ)*W/W.totient)/M) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [mangoldt_error pnt hd,eventually_ge_atTop W,
    (tendsto_order.mp ht).2 δ hd] with M hm hu he hp
  have h (q : ℕ) (_ : q ∈ range M) :
      |(roughWeight M W q - primeWeight M q) - (rho M W q - mangoldt M q)| ≤
        |roughWeight M W q - rho M W q| + |primeWeight M q - mangoldt M q| := by
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  have hh := sum_le_sum h
  rw [sum_add_distrib] at hh
  linarith [(rho_distance hw hu).trans he.le,hm hp]

theorem model_transfer (pnt : PrimeAsymptotics) (hw : 0 < W) (hd : 0 < δ)
    (hk : 0 < k) (w : Fin k → Bit) :
    ∀ᶠ M in atTop, ModelCube k M W δ → 0 < (intervalPrimes M).card →
    ∀ x : ℕ, 2 ≤ x → 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η →
    roughScore w x M W plus ≤ intervalScore w x M + 2*(2*δ) + η := by
  filter_upwards [approximation pnt hw hd,eventually_ge_atTop W] with M he hM hc hp x hx hs
  obtain ⟨N,nz,hl,hu⟩ := hc
  have hf : ∑ q ∈ range M, |roughWeight M W q - primeWeight M q| ≤ 2 := by
    have h (q : ℕ) (_ : q ∈ range M) :
        |roughWeight M W q - primeWeight M q| ≤ roughWeight M W q + primeWeight M q := by
      have hq : 0 ≤ primeWeight M q := by unfold primeWeight; split <;> positivity
      have hg : 0 ≤ roughWeight M W q := by unfold roughWeight; split <;> positivity
      simpa only [abs_of_nonneg hg,abs_of_nonneg hq] using abs_sub (roughWeight M W q) (primeWeight M q)
    have hh := sum_le_sum h
    rw [sum_add_distrib,rough_total (reduced_pos hw hM),prime_total hp] at hh
    linarith
  have h := robust_contrast hx hk w (hw.trans_le hM) hl hd.le hu (he hp) hf hs
  simp only [sub_mul,sum_sub_distrib] at h
  rw [prime_sum M (fun p => meanOn x (signTest w p))] at h
  change (∑ q ∈ range M, roughWeight M W q * meanOn x (signTest w (M+1+q))) ≤ _
  unfold intervalScore
  linarith

end
end Liouville.Residues.Cyclic
