import Liouville.ReducedClasses
import Liouville.StepMixture
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section
variable {k W : ℕ} {X P : ℕ → ℕ} {w : Fin k → Bit} {ε : ℝ}

theorem square_exp (m : ℕ) (h : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem short_class (hg : GoodPath w ε P) (i : Fin W) :
    Tendsto (fun x : ℕ => ((P x+1+i.val+W*len (P x) i:ℕ):ℝ)/((x:ℝ)+1)) atTop (𝓝 0) := by
  have ht := hg.grows
  obtain ⟨D,R,hd,_,h⟩ := hg
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨L,hL⟩ := exists_nat_gt (4/δ)
  filter_upwards [h,ht.eventually (eventually_ge_atTop (L+W+4))] with x hx hm
  have he : P x * P x ≤ x :=
    (square_exp _ (by omega)).trans ((Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ hd)).trans hx.1)
  have hb : P x+1+i.val+W*len (P x) i ≤ 4*P x := by
    have := len_upper (P x) i
    have := i.isLt
    omega
  have he' : (P x:ℝ)*P x ≤ x := by exact_mod_cast he
  have hb' : ((P x+1+i.val+W*len (P x) i:ℕ):ℝ) ≤ 4*P x := by exact_mod_cast hb
  have hl : (L:ℝ) ≤ P x := by exact_mod_cast (by omega : L ≤ P x)
  have h4 := (div_lt_iff₀ hδ).mp (hL.trans_le hl)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he' hδ.le,
    mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg (α := ℝ) (P x))]

def classBand (hg : GoodPath w ε P) (hx : Tendsto X atTop atTop) (i : Fin W) :
    StepBand X where
  L n := len (P (X n)) i
  grows := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(hg.grows.comp hx).eventually (eventually_ge_atTop (m*W))] with n hn
    exact ((Nat.le_div_iff_mul_le (by have := i.isLt; omega : 0 < W)).mpr hn).trans
      (len_lower _ i)
  W := W
  pos := by have := i.isLt; omega
  b n := P (X n)+1+i.val
  short := (short_class hg i).comp hx

def mixture (hg : GoodPath w ε P) (hx : Tendsto X atTop atTop) (hw : 0 < W) :
    StepMixture X where
  count := W
  band := classBand hg hx
  wt n i := if W ≤ P (X n) then share (P (X n)) i else 1/(W:ℝ)
  nn n i := by split; exact share_nn _ _; positivity
  total n := by
    by_cases h : W ≤ P (X n)
    · simp only [if_pos h]; exact shares hw h
    · simp [h,hw.ne']

def roughScore (w : Fin k → Bit) (x M W : ℕ) (A : ℕ → ℝ) :=
  ∑ q ∈ range M, roughWeight M W q * meanOn x (fun j =>
    pairTest (fun i => matchProb (w i) (A (j+i.val*(M+1+q)))))

theorem mixture_eq (hg : GoodPath w ε P) (hx : Tendsto X atTop atTop) (hw : 0 < W)
    (A : ℕ → ℕ → ℝ) (n : ℕ) (hm : W ≤ P (X n)) :
    (mixture hg hx hw).score w A n = roughScore w (X n) (P (X n)) W (A n) := by
  let M := P (X n)
  let F := fun q => meanOn (X n) (fun j =>
    pairTest (fun i => matchProb (w i) (A n (j+i.val*(M+1+q)))))
  refine Eq.trans ?_ (classes hw M F)
  simp only [StepMixture.score,mixture,if_pos hm,pairAvg,StepBand.avg,StepBand.q,
    classBand,F,M,← Nat.add_assoc]

theorem rough_replace (hg : GoodPath w ε P) {S : StableWindows X} (B : RemoteBias S)
    (hw : 0 < W) :
    Tendsto (fun n => roughScore w (X n) (P (X n)) W plus -
      roughScore w (X n) (P (X n)) W (B.A n)) atTop (𝓝 0) := by
  apply ((mixture hg S.grow hw).replace B w).congr'
  filter_upwards [(hg.grows.comp S.grow).eventually (eventually_ge_atTop W)] with n hn
  rw [mixture_eq hg S.grow hw _ n hn,mixture_eq hg S.grow hw _ n hn]

theorem rough_transfer {T : ℕ → TileSample k} {η budget δ : ℝ}
    (A : MarginData w X T η budget) (hg : GoodPath w ε P) (hw : 0 < W) (hd : 0 < δ)
    (ht : ∀ᶠ n in atTop, (T n).test ≤ roughScore w (X n) (P (X n)) W
      (A.predictor.A (A.sub n)) + δ/2) :
    ∀ᶠ n in atTop, (T n).test ≤ roughScore w (X n) (P (X n)) W plus + δ := by
  have hr := (rough_replace hg A.predictor hw).comp A.grows
  filter_upwards [ht,(tendsto_order.mp hr).1 (-(δ/2)) (by linarith)] with n hn h
  dsimp only [Function.comp_apply] at h
  rw [A.window n] at hn ⊢
  linarith

def WeightBound (k M W : ℕ) (δ : ℝ) : Prop :=
  ∃ N : ℕ, ∃ nz : NeZero N, k*M ≤ N ∧
    @SmallCube k M N nz (fun q => roughWeight M W q - primeWeight M q) δ

theorem rough_compare {M x : ℕ} {δ η : ℝ} (hw : 0 < W) (hm : W ≤ M)
    (hc : WeightBound k M W δ) (hx : 2 ≤ x) (hk : 0 < k) (w : Fin k → Bit)
    (hp : 0 < (intervalPrimes M).card) (hd : 0 ≤ δ)
    (hs : 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η) :
    roughScore w x M W plus ≤ intervalScore w x M + 2*δ + η := by
  obtain ⟨N,nz,hl,hu⟩ := hc
  let D : DenseWeights w x M W (roughScore w x M W plus) δ :=
    ⟨reduced_pos hw hm,rfl,N,nz,hl,hu⟩
  exact D.compare hx hk (hw.trans_le hm) hp hd hs

end
end Liouville.Residues.Cyclic
