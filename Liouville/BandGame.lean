import Liouville.PeriodicBook
namespace Liouville.Residues
open Finset
noncomputable section

theorem repeat_period {T : Type} {m : ℕ} {f : ℕ → T}
    (h : ∀ n, f (n+m) = f n) (n k : ℕ) : f (n+m*k) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem mod_period {T : Type} {m : ℕ} {f : ℕ → T}
    (h : ∀ n, f (n+m) = f n) (n : ℕ) : f (n%m) = f n := by
  have he := repeat_period h (n%m) (n/m)
  rw [Nat.mod_add_div] at he
  exact he.symm

structure BandGame (M B N : ℕ) where
  mpos : 0 < M
  p : Fin N → ℕ
  hp : ∀ i, 0 < p i
  coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)
  fresh : Nat.Coprime M (∏ i, p i)
  Z : ∀ i, Signs B → Fin (p i) → ℝ
  small : ∀ i w x, |Z i w x| ≤ 1
  fair : ∀ i w, ∑ x, Z i w x = 0

namespace BandGame
variable {M B N : ℕ} (G : BandGame M B N)

def modulus := M * ∏ i, G.p i
theorem positive : 0 < G.modulus := Nat.mul_pos G.mpos (prod_pos fun i _ => G.hp i)
def row (n : ℕ) : Rows G.p := fun i => ⟨n % G.p i,Nat.mod_lt _ (G.hp i)⟩

def splitCRT : Fin G.modulus ≃ Fin M × Rows G.p :=
  Equiv.ofBijective (fun x => (⟨x.val % M,Nat.mod_lt _ G.mpos⟩,G.row x.val)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Rows,Fintype.card_pi,modulus]⟩
    intro x y h
    have hm : x.val ≡ y.val [MOD M] := congrArg (fun z : Fin M × Rows G.p => z.1.val) h
    have hd : (∏ i, (G.p i:ℤ)) ∣ (y.val:ℤ) - x.val := by
      apply Finset.prod_dvd_of_coprime
      · exact fun i _ j _ hij => (G.coprime i j hij).isCoprime
      · intro i _
        have he : x.val ≡ y.val [MOD G.p i] := congrArg (fun z : Fin M × Rows G.p => (z.2 i).val) h
        exact he.dvd
    rw [← Nat.cast_prod] at hd
    have hj := G.fresh.isCoprime.mul_dvd hm.dvd hd
    rw [← Nat.cast_mul] at hj
    exact Fin.ext ((Nat.modEq_iff_dvd.mpr hj).eq_of_lt_of_lt x.isLt y.isLt))

def bet (t : ℝ) (w : Signs B) (r : Rows G.p) := ∏ i, (1 + t*G.Z i w (r i))

theorem fair_bet (t : ℝ) (w : Signs B) :
    ∑ r, G.bet t w r = ((∏ i, G.p i : ℕ):ℝ) := by
  unfold bet
  rw [← Fintype.prod_sum (fun i r => 1 + t*G.Z i w r)]
  simp [sum_add_distrib,← mul_sum,G.fair]

theorem bet_pos {t : ℝ} (ht : |t| ≤ 1/2) (w : Signs B) (r : Rows G.p) :
    0 < G.bet t w r := prod_pos fun _ _ => (log_factor ht (G.small _ _ _)).1

def norm (A : PeriodicBook M B) (t : ℝ) (n : ℕ) :=
  ∑ w, A.prob n w * G.bet t w (G.row n)

theorem norm_pos (A : PeriodicBook M B) {t : ℝ} (ht : |t| ≤ 1/2) (n : ℕ) :
    0 < G.norm A t n := sum_pos (fun _ _ => mul_pos (A.pos _ _) (G.bet_pos ht _ _)) univ_nonempty

theorem norm_total (A : PeriodicBook M B) (t : ℝ) :
    ∑ n ∈ range G.modulus, G.norm A t n = (G.modulus:ℝ) := by
  let F := fun z : Fin M × Rows G.p => ∑ w, A.prob z.1.val w * G.bet t w z.2
  have h (x : Fin G.modulus) : G.norm A t x.val = F (G.splitCRT x) := by
    change _ = ∑ w, A.prob (x.val%M) w * G.bet t w (G.row x.val)
    rw [mod_period A.periodic]
    rfl
  rw [← Fin.sum_univ_eq_sum_range,Fintype.sum_equiv G.splitCRT _ F h,Fintype.sum_prod_type]
  have he (i : Fin M) : ∑ r, F (i,r) = ((∏ j, G.p j : ℕ):ℝ) := by
    unfold F
    rw [sum_comm]
    simp only [← mul_sum,G.fair_bet,← sum_mul,A.total,one_mul]
  simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,modulus,Nat.cast_mul]

theorem row_period (n : ℕ) : G.row (n+G.modulus) = G.row n := by
  funext i
  apply Fin.ext
  have h : G.p i ∣ G.modulus :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _
  change (n+G.modulus)%G.p i = n%G.p i
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,add_zero,Nat.mod_mod]

theorem norm_period (A : PeriodicBook M B) (t : ℝ) (n : ℕ) :
    G.norm A t (n+G.modulus) = G.norm A t n := by
  unfold norm
  rw [G.row_period,modulus,repeat_period A.periodic]

theorem norm_mean (A : PeriodicBook M B) {t : ℝ} (ht : |t| ≤ 1/2)
    {x : ℕ} (hx : 0 < mass x (x^2))
    (size : 1/((x:ℝ)+1)*G.modulus*G.modulus ≤ mass x (x^2)) :
    meanOn x (G.norm A t) ≤ 2 := by
  let P := G.modulus
  have hp : 0 < (P:ℝ) := by exact_mod_cast G.positive
  have hu : 1 ≤ (P:ℝ) := by exact_mod_cast G.positive
  let f := G.norm A t
  have hf : ∀ i, f (i+P) = f i := G.norm_period A t
  have he : ∑ i ∈ range P, f i = (P:ℝ) := G.norm_total A t
  have hb (i) : |f i/P - 1/(P:ℝ)| ≤ 1 := by
    have hs : f i ≤ (P:ℝ) := by
      rw [← mod_period hf i]
      exact (single_le_sum (f := f) (fun _ _ => (G.norm_pos A ht _).le)
        (mem_range.mpr (Nat.mod_lt i G.positive))).trans_eq he
    have hl : 0 < f i := G.norm_pos _ ht _
    rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith
  have hz : ∑ i ∈ range P, f i / P = (P:ℝ)*(1/P) := by
    rw [← sum_div,he,← mul_div_assoc,mul_one]
  have hw := (abs_le.mp (harmonic_window G.positive (fun i => congrArg (fun a : ℝ => a/P)
    (hf i)) _ hz hb x (x^2))).2
  change weightedSum x (x^2) (fun i => f i/P) - mass x (x^2)*(1/P) ≤ _ at hw
  unfold weightedSum at hw
  simp only [← mul_div_assoc,← sum_div,mul_one,← sub_div] at hw
  have he' := (div_le_iff₀ hp).mp hw
  apply (div_le_iff₀ hx).mpr
  change weightedSum x (x^2) f ≤ _
  unfold weightedSum
  change _ * (P:ℝ) * P ≤ _ at size
  linarith

end BandGame
end
end Liouville.Residues
