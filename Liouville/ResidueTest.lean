import Liouville.Decrement
import Liouville.Replacement
namespace Liouville.Residues
open Finset
noncomputable section

def multiple (p n : ℕ) : ℝ := if p ∣ n then (p:ℝ) else 0

theorem multiple_total (a p : ℕ) (hp : 0 < p) :
    ∑ i ∈ range p, multiple p (a+i) = (p:ℝ) := by
  have he (i : ℕ) : multiple p (i+p) = multiple p i := by
    simp [multiple]
  rw [shifted_period he, sum_eq_single 0]
  · simp [multiple]
  · intro i hi hn
    exact if_neg (fun h => (not_le.mpr (mem_range.mp hi))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h))
  · simp [hp]

def residueTest (P p : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  (∑ t ∈ range P, (1 - multiple p (n+t))*f t) / (2*P)

theorem residue_fair (P p : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    ∑ i : Fin p, residueTest P p f i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (residueTest P p f)]
  unfold residueTest
  rw [← sum_div,sum_comm,sum_eq_zero,zero_div]
  intro t _
  simp_rw [Nat.add_comm _ t]
  rw [← sum_mul,sum_sub_distrib,multiple_total _ _ hp,sum_const,card_range,nsmul_eq_mul]
  ring

theorem residue_small {P p : ℕ} (hP : 0 < P) (hl : P ≤ p) (hu : p ≤ 2*P)
    (f : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    |residueTest P p f n| ≤ 1 := by
  have ht : ∑ i ∈ range P, f i ≤ (P:ℝ) := by
    simpa using sum_le_sum (s := range P) (fun i _ => (hf i).2)
  have hn (i) : 0 ≤ multiple p (n+i) := by unfold multiple; split <;> positivity
  have h1 : 0 ≤ ∑ i ∈ range P, f i := sum_nonneg fun i _ => (hf i).1
  have h2 : 0 ≤ ∑ i ∈ range P, multiple p (n+i)*f i :=
    sum_nonneg fun i _ => mul_nonneg (hn i) (hf i).1
  have h3 : ∑ i ∈ range P, multiple p (n+i)*f i ≤ 2*(P:ℝ) := by
    refine (sum_le_sum (s := range P) (fun i _ =>
      mul_le_of_le_one_right (hn i) (hf i).2)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun i _ _ => hn i)).trans ?_
    rw [multiple_total _ _ (hP.trans_le hl)]
    exact_mod_cast hu
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  unfold residueTest
  simp only [sub_mul,one_mul,sum_sub_distrib]
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*(P:ℝ)),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem multiple_mod {p : ℕ} (n t : ℕ) : multiple p (n%p+t) = multiple p (n+t) := by
  unfold multiple
  simp only [← Nat.modEq_zero_iff_dvd,Nat.ModEq,Nat.mod_add_mod]

variable {k : ℕ}
def signTest (w : Fin k → Bit) (p n : ℕ) :=
  pairTest (fun i => matchProb (w i) (plus (n+i.val*p)))

theorem pair_unit {a : Fin k → ℝ} (hk : 0 < k) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    pairTest a ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨test_nonneg ha,?_⟩
  let i : Fin k := ⟨0,hk⟩
  have bound (b : Fin k → ℝ) (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1) :
      (∏ j, b j) ≤ b i := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact mul_le_of_le_one_right (hb i).1
      (prod_le_one (fun j _ => (hb j).1) (fun j _ => (hb j).2))
  refine (add_le_add (bound a ha) (bound (fun j => 1-a j) ?_)).trans (by simp)
  exact fun j => ⟨by linarith [(ha j).2],by linarith [(ha j).1]⟩

theorem signTest_unit (hk : 0 < k) (w : Fin k → Bit) (p n : ℕ) :
    signTest w p n ∈ Set.Icc (0:ℝ) 1 :=
  pair_unit hk fun _ => match_unit _ (by unfold plus; split <;> norm_num)

def localTest {B : ℕ} (w : Fin k → Bit) (p : ℕ) (z : Signs B) (t : ℕ) :=
  pairTest (fun i => if h : t+i.val*p < B then
    (if z ⟨t+i.val*p,h⟩ = w i then 1 else 0) else 0)

theorem local_unit (hk : 0 < k) {B : ℕ} (w : Fin k → Bit) (p : ℕ) (z : Signs B) (t : ℕ) :
    localTest w p z t ∈ Set.Icc (0:ℝ) 1 :=
  pair_unit hk fun _ => by split_ifs <;> norm_num

theorem local_readout {B P p : ℕ} (hk : 0 < k) (hb : 4*k*P ≤ B) (hu : p ≤ 2*P)
    (w : Fin k → Bit) {n t : ℕ} (hn : 1 ≤ n) (ht : t < P) :
    localTest w p (signBlock B n) t = signTest w p (n+t) := by
  apply congrArg pairTest
  funext i
  have hi : t+i.val*p < B := by
    nlinarith [Nat.mul_le_mul i.isLt.le hu,Nat.mul_le_mul_right P hk]
  rw [dif_pos hi,match_actual _ (by omega)]
  simp [signBlock,Nat.add_assoc]

end
end Liouville.Residues
