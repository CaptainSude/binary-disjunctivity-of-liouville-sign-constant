import Liouville.ModelTransfer
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section
variable {k M L N W : ℕ} [NeZero N] {δ : ℝ}

/-- Restrict the origin to M shifts by inserting a cutoff at site zero. -/
def clip (M : ℕ) (b : Fin k → ℕ → ℝ) (i : Fin k) (a : ℕ) :=
  if i.val = 0 ∧ M ≤ a then 0 else b i a

theorem rectangle (hk : 0 < k) (hml : M ≤ L) (hn : k*L ≤ N)
    (b : Fin k → ℕ → ℝ) (hb : ∀ i a, |b i a| ≤ 1) {f : ℕ → ℝ} (hd : 0 ≤ δ)
    (hc : SmallCube k L N f δ) :
    |∑ q ∈ range L, f q * ∑ a ∈ range M, ∏ i, b i (a+i.val*q)| ≤ δ*L := by
  have hu (i : Fin k) (a : ℕ) : |clip M b i a| ≤ 1 := by
    unfold clip
    split
    · simp
    exact hb i a
  have he (q : ℕ) : (∑ a ∈ range L, ∏ i, clip M b i (a+i.val*q)) =
      ∑ a ∈ range M, ∏ i, b i (a+i.val*q) := by
    rw [← sum_range_add_sum_Ico _ hml]
    have hz : (∑ a ∈ Ico M L, ∏ i, clip M b i (a+i.val*q)) = 0 := by
      apply sum_eq_zero
      intro a ha
      apply prod_eq_zero (mem_univ (⟨0,hk⟩ : Fin k))
      simp [clip,(mem_Ico.mp ha).1]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro a ha
    apply prod_congr rfl
    intro i _
    unfold clip
    rw [if_neg]
    rintro ⟨hi,h⟩
    simp [hi,(mem_range.mp ha).not_ge] at h
  have h := raw_bound hk hn _ hu hd hc
  simpa only [raw,he] using h

def discrepancy (W p : ℕ) : ℝ :=
  (if p.Coprime W then (W:ℝ)/W.totient else 0) - ArithmeticFunction.vonMangoldt p

def InitialCube (k L W : ℕ) (δ : ℝ) : Prop :=
  ∃ N : ℕ, ∃ nz : NeZero N, k*L ≤ N ∧
    @SmallCube k L N nz (fun q => discrepancy W (1+q)/L) δ

theorem initial_product (hk : 0 < k) (hml : M ≤ L) (b : Fin k → ℕ → ℝ)
    (hb : ∀ i a, |b i a| ≤ 1) (hd : 0 ≤ δ) (hc : InitialCube k L W δ) :
    |∑ q ∈ range L, discrepancy W (1+q) * ∑ a ∈ range M, ∏ i, b i (a+i.val*q)| ≤
      δ*L*L := by
  obtain ⟨N,nz,hn,h⟩ := hc
  have he := rectangle hk hml hn b hb hd h
  by_cases hl : L = 0
  · simp [hl]
  simp only [div_mul_eq_mul_div,← sum_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)] at he
  exact (div_le_iff₀ (by positivity : 0 < (L:ℝ))).mp he

theorem initial_pair (hk : 0 < k) (hml : M ≤ L) (w : Fin k → Bit)
    (hd : 0 ≤ δ) (hc : InitialCube k L W δ) (n : ℕ) :
    |∑ q ∈ range L, discrepancy W (1+q) * ∑ a ∈ range M, signTest w (1+q) (n+a)| ≤
      2*δ*L*L := by
  let b := fun (i : Fin k) (z : ℕ) => matchProb (w i) (plus (n+z+i.val))
  have hb (i : Fin k) (z : ℕ) : b i z ∈ Set.Icc (0:ℝ) 1 :=
    match_unit _ (by unfold plus; split <;> norm_num)
  have h := initial_product hk hml b (fun i z => by rw [abs_of_nonneg (hb i z).1]; exact (hb i z).2) hd hc
  have h' := initial_product hk hml (fun i z => 1-b i z) (fun i z => by
    rw [abs_le]; constructor <;> linarith [(hb i z).1,(hb i z).2]) hd hc
  have eq (q a : ℕ) : signTest w (1+q) (n+a) =
      (∏ i, b i (a+i.val*q)) + ∏ i, (1-b i (a+i.val*q)) := by
    have e (i : Fin k) : n+a+i.val*(1+q) = n+(a+i.val*q)+i.val := by ring
    simp only [signTest,pairTest,e,b]
  simp_rw [eq,sum_add_distrib,mul_add,sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add h h').trans_eq (by ring))

theorem band_local (hk : 0 < k) (w : Fin k → Bit) (hm : 0 < M)
    (hd : 0 ≤ δ) (h1 : InitialCube k M W δ) (h2 : InitialCube k (M+M) W δ) (n : ℕ) :
    (∑ a ∈ range M, contrast w M (fun q => rho M W q - mangoldt M q) (n+a)) ≤
      10*δ*M := by
  let F (q : ℕ) := discrepancy W (1+q) * ∑ a ∈ range M, signTest w (1+q) (n+a)
  have eq : (∑ a ∈ range M, contrast w M (fun q => rho M W q - mangoldt M q) (n+a)) =
      (∑ q ∈ range M, F (M+q)) / M := by
    unfold contrast
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro q _
    rw [← mul_sum]
    unfold F discrepancy rho mangoldt
    rw [show 1+(M+q) = M+1+q by omega,← div_mul_eq_mul_div,sub_div]
    dsimp only
    by_cases h : (M+1+q).Coprime W
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,zero_div]
  have ha : |∑ q ∈ range M, F q| ≤ 2*δ*M*M := initial_pair hk le_rfl w hd h1 n
  have hb : |∑ q ∈ range (M+M), F q| ≤ 2*δ*((M+M:ℕ):ℝ)*(M+M:ℕ) :=
    initial_pair hk (Nat.le_add_right _ _) w hd h2 n
  rw [sum_range_add,Nat.cast_add] at hb
  rw [eq,div_le_iff₀ (by positivity)]
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]

theorem initial_transfer (pnt : PrimeAsymptotics) (hw : 0 < W) (hd : 0 < δ)
    (hk : 0 < k) (w : Fin k → Bit) {η : ℝ} (uni : ∀ᶠ L in atTop, InitialCube k L W δ) :
    ∀ᶠ M in atTop, 0 < (intervalPrimes M).card →
    ∀ x : ℕ, 2 ≤ x → 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η →
    roughScore w x M W plus ≤ intervalScore w x M + 2*(6*δ) + η := by
  have hdbl : Tendsto (fun M : ℕ => M+M) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n hn => hn.trans (Nat.le_add_right _ _)
  filter_upwards [approximation pnt hw hd,eventually_ge_atTop W,uni,hdbl.eventually uni]
    with M he hM h1 h2 hp x hx hs
  have hm := hw.trans_le hM
  have hloc (n : ℕ) : (∑ a ∈ range M, contrast w M
      (fun q => roughWeight M W q - primeWeight M q) (n+a)) ≤ 2*(6*δ)*M := by
    have h := sum_le_sum (s := range M) fun a _ => close_contrast hk w (he hp) (n+a)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
    linarith [band_local hk w hm hd.le h1 h2 n]
  have hf : ∑ q ∈ range M, |roughWeight M W q - primeWeight M q| ≤ 2 := by
    have h (q : ℕ) (_ : q ∈ range M) :
        |roughWeight M W q - primeWeight M q| ≤ roughWeight M W q + primeWeight M q := by
      have hq : 0 ≤ primeWeight M q := by unfold primeWeight; split <;> positivity
      have hg : 0 ≤ roughWeight M W q := by unfold roughWeight; split <;> positivity
      simpa only [abs_of_nonneg hg,abs_of_nonneg hq] using abs_sub (roughWeight M W q) (primeWeight M q)
    have hh := sum_le_sum h
    rw [sum_add_distrib,rough_total (reduced_pos hw hM),prime_total hp] at hh
    linarith
  have h := from_local hx hk w hm hloc hf hs
  simp only [sub_mul,sum_sub_distrib] at h
  rw [prime_sum M (fun p => meanOn x (signTest w p))] at h
  change (∑ q ∈ range M, roughWeight M W q * meanOn x (signTest w (M+1+q))) ≤ _
  unfold intervalScore
  linarith

end
end Liouville.Residues.Cyclic
