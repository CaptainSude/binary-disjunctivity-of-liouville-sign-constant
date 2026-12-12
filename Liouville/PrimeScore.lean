import Liouville.PrimeSubstitution
namespace Liouville.Residues
open Finset
noncomputable section
variable {k : ℕ}

def centeredTest (w : Fin k → Bit) (p n : ℕ) :=
  (1 - multiple p n)*signTest w p n

theorem centered_bound {p P : ℕ} (hP : 0 < P) (hu : p ≤ 2*P)
    (hk : 0 < k) (w : Fin k → Bit) (n : ℕ) :
    |centeredTest w p n| ≤ 2*(P:ℝ) := by
  unfold centeredTest
  rw [abs_mul,abs_of_nonneg (signTest_unit hk w p n).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (signTest_unit hk w p n).2).trans ?_
  have hl : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hh : (p:ℝ) ≤ 2*P := by exact_mod_cast hu
  unfold multiple
  split <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]

theorem mean_sum_range (x P : ℕ) (f : ℕ → ℕ → ℝ) :
    meanOn x (fun n => ∑ t ∈ range P, f t n) = ∑ t ∈ range P, meanOn x (f t) := by
  unfold meanOn weightedSum
  simp only [mul_sum,← sum_div]
  rw [sum_comm]

theorem mean_sum_fin (x N : ℕ) (f : Fin N → ℕ → ℝ) :
    meanOn x (fun n => ∑ i, f i n) = ∑ i, meanOn x (f i) := by
  unfold meanOn weightedSum
  simp only [mul_sum,← sum_div]
  rw [sum_comm]

def seen (w : Fin k → Bit) (B P p n : ℕ) :=
  residueTest P p (localTest w p (signBlock B n)) (n%p)

theorem read_mean {B P p x : ℕ} (hk : 0 < k) (hb : 4*k*P ≤ B) (hu : p ≤ 2*P)
    (w : Fin k → Bit) :
    meanOn x (seen w B P p) =
      (∑ t ∈ range P, meanOn x (fun n => centeredTest w p (n+t))) / (2*P) := by
  rw [← mean_sum_range x P (fun t n => centeredTest w p (n+t))]
  unfold meanOn weightedSum
  rw [div_right_comm _ (mass x (x^2))]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [mul_div_assoc]
  congr 1
  unfold seen residueTest
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [multiple_mod,local_readout hk hb hu _ (by omega) (mem_range.mp ht)]
  rfl

theorem prime_compare {B P p x : ℕ} {ε : ℝ} (hx : 2 ≤ x) (hk : 0 < k)
    (hP : 0 < P) (hb : 4*k*P ≤ B) (hp : p.Prime) (hu : p ≤ 2*P)
    (w : Fin k → Bit)
    (edge : 2*(P:ℝ) / mass x (x^2) ≤ ε/4)
    (shift : 1/((x:ℝ)+1)*((2*P:ℕ):ℝ)*(2*P) ≤ mass x (x^2)*(ε/4)) :
    meanOn x (signTest w p) ≤ frequency w x + frequency (opposite w) x + ε/2 +
      2*meanOn x (seen w B P p) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have hpr : 0 < (P:ℝ) := by exact_mod_cast hP
  have ht (t : ℕ) (hh : t ∈ range P) :
      meanOn x (centeredTest w p) - ε/4 ≤ meanOn x (fun n => centeredTest w p (n+t)) := by
    have h := (shifted_cost (f := fun n => -centeredTest w p n)
      (C := 2*(P:ℝ)) (by positivity) (fun n => by rw [abs_neg]; exact centered_bound hP hu hk w n)
      x (x^2) t P (mem_range.mp hh).le).trans (add_le_add_left shift _)
    unfold meanOn weightedSum at *
    simp only [mul_neg,sum_neg_distrib] at h
    rw [sub_le_iff_le_add,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    linarith
  have h := sum_le_sum ht
  rw [sum_const,card_range,nsmul_eq_mul] at h
  have h1 : meanOn x (centeredTest w p) - ε/4 ≤ 2 * meanOn x (seen w B P p) := by
    rw [read_mean hk hb hu,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have eq : meanOn x (centeredTest w p) = meanOn x (signTest w p) -
      meanOn x (fun n => multiple p n * signTest w p n) := by
    rw [← mean_sub]
    congr 1
    funext n
    simp [centeredTest,sub_mul]
  have he := (div_le_div_of_nonneg_right
    (show (p:ℝ) ≤ 2*P by exact_mod_cast hu) hm.le).trans edge
  linarith [multiple_mean hx hp hk w]

structure PrimeBand (M P : ℕ) where
  mpos : 0 < M
  width : 0 < P
  N : ℕ
  nonempty : 0 < N
  p : Fin N → ℕ
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p
  lower : ∀ i, P < p i
  upper : ∀ i, p i ≤ 2*P
  fresh : Nat.Coprime M (∏ i, p i)

namespace PrimeBand
variable {M P : ℕ} (D : PrimeBand M P)

def game (hk : 0 < k) (w : Fin k → Bit) : BandGame M (4*k*P) D.N where
  mpos := D.mpos
  p := D.p
  hp i := (D.prime i).pos
  coprime i j hij := (Nat.coprime_primes (D.prime i) (D.prime j)).mpr (D.distinct.ne hij)
  fresh := D.fresh
  Z i z r := residueTest P (D.p i) (localTest w (D.p i) z) r.val
  small i _ _ := residue_small D.width (D.lower i).le (D.upper i) _ (local_unit hk w _ _) _
  fair i _ := residue_fair _ _ (D.prime i).pos _

def average (w : Fin k → Bit) (x : ℕ) :=
  (∑ i, meanOn x (signTest w (D.p i))) / D.N

theorem compare {x : ℕ} {ε : ℝ} (hx : 2 ≤ x) (hk : 0 < k) (w : Fin k → Bit)
    (edge : 2*(P:ℝ) / mass x (x^2) ≤ ε/4)
    (shift : 1/((x:ℝ)+1)*((2*P:ℕ):ℝ)*(2*P) ≤ mass x (x^2)*(ε/4)) :
    D.average w x ≤ frequency w x + frequency (opposite w) x + ε/2 +
      2*(D.game hk w).deviation x := by
  have hn : 0 < (D.N:ℝ) := by exact_mod_cast D.nonempty
  have h := sum_le_sum (s := univ) fun i _ => prime_compare hx hk D.width
    (le_refl (4*k*P)) (D.prime i) (D.upper i) w edge shift
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  have eq : meanOn x (D.game hk w).score =
      ∑ i, meanOn x (seen w (4*k*P) P (D.p i)) :=
    mean_sum_fin x D.N (fun i => seen w (4*k*P) P (D.p i))
  unfold average BandGame.deviation
  rw [eq,div_le_iff₀ hn,add_mul,mul_assoc 2,div_mul_cancel₀ _ hn.ne']
  linarith

end PrimeBand
end
end Liouville.Residues
