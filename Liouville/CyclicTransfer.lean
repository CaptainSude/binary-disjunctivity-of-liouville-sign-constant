import Liouville.CyclicInterval
import Liouville.DyadicSelection
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {k M N x : ℕ} [NeZero N] {δ : ℝ} {f : ℕ → ℝ}

def contrast (w : Fin k → Bit) (M : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ q ∈ range M, f q * signTest w (M+1+q) n

theorem contrast_unit (hk : 0 < k) (w : Fin k → Bit)
    (hf : ∑ q ∈ range M, |f q| ≤ 2) (n : ℕ) : |contrast w M f n| ≤ 2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum ?_) hf
  intro q _
  rw [abs_mul,abs_of_nonneg (signTest_unit hk w _ _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (signTest_unit hk w _ _).2

theorem local_contrast (hk : 0 < k) (w : Fin k → Bit) (hn : k*M ≤ N)
    (hd : 0 ≤ δ) (hc : SmallCube k M N f δ) (n : ℕ) :
    (∑ a ∈ range M, contrast w M f (n+a)) ≤ 2*δ*M := by
  let b := fun (i : Fin k) (z : ℕ) => matchProb (w i) (plus (n+z+i.val*(M+1)))
  have hb (i : Fin k) (z : ℕ) : b i z ∈ Set.Icc (0:ℝ) 1 :=
    match_unit _ (by unfold plus; split <;> norm_num)
  have eq : (∑ a ∈ range M, contrast w M f (n+a)) =
      raw M b f + raw M (fun i z => 1-b i z) f := by
    unfold contrast raw
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_add,← sum_add_distrib,← mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    have e (i : Fin k) : n+a+i.val*(M+1+q) = n+(a+i.val*q)+i.val*(M+1) := by ring
    simp only [signTest,pairTest,e,b]
  rw [eq]
  have h := raw_bound hk hn b (fun i z => by rw [abs_of_nonneg (hb i z).1]; exact (hb i z).2) hd hc
  have h' := raw_bound hk hn (fun i z => 1-b i z) (fun i z => by
    rw [abs_le]; constructor <;> linarith [(hb i z).1,(hb i z).2]) hd hc
  linarith [(abs_le.mp h).2,(abs_le.mp h').2]

theorem from_local (hx : 2 ≤ x) (hk : 0 < k) (w : Fin k → Bit) (hm : 0 < M)
    (local_est : ∀ n, (∑ a ∈ range M, contrast w M f (n+a)) ≤ 2*δ*M)
    (hf : ∑ q ∈ range M, |f q| ≤ 2) {η : ℝ}
    (shift : 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η) :
    (∑ q ∈ range M, f q * meanOn x (signTest w (M+1+q))) ≤ 2*δ + η := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  let H := contrast w M f
  have ha (t : ℕ) (ht : t ∈ range M) :
      meanOn x H - η ≤ meanOn x (fun n => H (n+t)) := by
    have h := (shifted_cost (f := fun n => -H n) (C := 2) (by norm_num)
      (fun n => by rw [abs_neg]; exact contrast_unit hk w hf n)
      x (x^2) t M (mem_range.mp ht).le).trans (add_le_add_left shift _)
    unfold meanOn weightedSum at *
    simp only [mul_neg,sum_neg_distrib] at h
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  have h := sum_le_sum ha
  rw [sum_const,card_range,nsmul_eq_mul,← mean_sum_range x M (fun t n => H (n+t))] at h
  have hh := h.trans ((mean_mono hp (fun n _ => local_est n)).trans_eq
    (mean_const hp _))
  have eq : meanOn x H = ∑ q ∈ range M, f q * meanOn x (signTest w (M+1+q)) := by
    unfold H contrast
    rw [mean_sum_range x M (fun q n => f q * signTest w (M+1+q) n)]
    simp only [mean_mul]
  rw [← eq,← sub_le_iff_le_add]
  exact le_of_mul_le_mul_left (by linarith : (M:ℝ)*(meanOn x H-η) ≤ M*(2*δ))
    (by positivity : 0 < (M:ℝ))

theorem harmonic_contrast (hx : 2 ≤ x) (hk : 0 < k) (w : Fin k → Bit) (hm : 0 < M)
    (hn : k*M ≤ N) (hd : 0 ≤ δ) (hc : SmallCube k M N f δ)
    (hf : ∑ q ∈ range M, |f q| ≤ 2) {η : ℝ}
    (shift : 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η) :
    (∑ q ∈ range M, f q * meanOn x (signTest w (M+1+q))) ≤ 2*δ + η := by
  exact from_local hx hk w hm (local_contrast hk w hn hd hc) hf shift

theorem close_contrast (hk : 0 < k) (w : Fin k → Bit) {g : ℕ → ℝ}
    (h : ∑ q ∈ range M, |f q - g q| ≤ δ) (n : ℕ) :
    contrast w M f n ≤ contrast w M g n + δ := by
  rw [add_comm,← sub_le_iff_le_add]
  unfold contrast
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) h
  intro q _
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_of_nonneg (signTest_unit hk w _ _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (signTest_unit hk w _ _).2

theorem robust_contrast (hx : 2 ≤ x) (hk : 0 < k) (w : Fin k → Bit) (hm : 0 < M)
    (hn : k*M ≤ N) (hd : 0 ≤ δ) {g : ℕ → ℝ} (hc : SmallCube k M N g δ)
    (herr : ∑ q ∈ range M, |f q - g q| ≤ 2*δ)
    (hf : ∑ q ∈ range M, |f q| ≤ 2) {η : ℝ}
    (shift : 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2 ≤ mass x (x^2)*η) :
    (∑ q ∈ range M, f q * meanOn x (signTest w (M+1+q))) ≤ 2*(2*δ) + η := by
  refine from_local hx hk w hm ?_ hf shift
  intro n
  have h := sum_le_sum (s := range M) fun a _ => close_contrast hk w herr (n+a)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  linarith [local_contrast hk w hn hd hc n]

end
end Liouville.Residues.Cyclic
