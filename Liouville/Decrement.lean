import Liouville.BandGame
namespace Liouville.Residues
open Finset
noncomputable section

namespace BandGame
variable {M B N : ℕ} (G : BandGame M B N)

def update (A : PeriodicBook M B) {t : ℝ} (ht : |t| ≤ 1/2) :
    PeriodicBook G.modulus B where
  prob n w := A.prob n w * G.bet t w (G.row n) / G.norm A t n
  pos n w := div_pos (mul_pos (A.pos _ _) (G.bet_pos ht _ _)) (G.norm_pos A ht n)
  total n := by rw [← sum_div]; exact div_self (G.norm_pos A ht n).ne'
  periodic n := by rw [G.row_period,G.norm_period,modulus,repeat_period A.periodic]

def score (n : ℕ) := ∑ i, G.Z i (signBlock B n) (G.row n i)

theorem pointwise (A : PeriodicBook M B) {t : ℝ} (ht : |t| ≤ 1/2) (n : ℕ) :
    (G.update A ht).price n ≤ A.price n - t*G.score n +
      N*(2*t^2) + (G.norm A t n - 1) := by
  let w := signBlock B n
  have hl : t*G.score n - N*(2*t^2) ≤ Real.log (G.bet t w (G.row n)) := by
    unfold bet
    rw [Real.log_prod _ _ (fun i _ => (log_factor ht (G.small i w (G.row n i))).1.ne')]
    have hs := sum_le_sum (s := univ) fun i _ => (log_factor ht (G.small i w (G.row n i))).2
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    exact hs
  change -Real.log (A.prob n w * G.bet t w (G.row n) / G.norm A t n) ≤
    -Real.log (A.prob n w) - _ + _ + _
  rw [Real.log_div (mul_pos (A.pos n w) (G.bet_pos ht _ _)).ne' (G.norm_pos A ht n).ne',
    Real.log_mul (A.pos n w).ne' (G.bet_pos ht _ _).ne']
  linarith [Real.log_le_sub_one_of_pos (G.norm_pos A ht n)]

theorem update_cost (A : PeriodicBook M B) {t : ℝ} (ht : |t| ≤ 1/2)
    {x : ℕ} (hx : 0 < mass x (x^2))
    (size : 1/((x:ℝ)+1)*G.modulus*G.modulus ≤ mass x (x^2)) :
    (G.update A ht).cost x ≤ A.cost x - t*meanOn x G.score + N*(2*t^2) + 1 := by
  have hh := mean_mono hx (fun n _ => G.pointwise A ht n)
  simp only [mean_add,mean_sub,mean_mul,mean_const hx] at hh
  unfold PeriodicBook.cost
  linarith [G.norm_mean A ht hx size]

def deviation (x : ℕ) := meanOn x G.score / N

theorem deviation_bound {x : ℕ} (hx : 0 < mass x (x^2)) : |G.deviation x| ≤ 1 := by
  have hb (n) : |G.score n| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) fun i _ =>
      G.small i (signBlock B n) (G.row n i)
  have ht := (mean_abs hx G.score).trans ((mean_mono hx
    (g := fun _ => (N:ℝ)) (fun n _ => hb n)).trans_eq (mean_const hx _))
  unfold deviation
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  rcases (Nat.cast_nonneg (α := ℝ) N).eq_or_lt with hz|hp
  · rw [← hz,div_zero]; norm_num
  exact (div_le_iff₀ hp).mpr (by rwa [one_mul])

theorem improve (A : PeriodicBook M B) (hN : 0 < N) {x : ℕ} (hx : 0 < mass x (x^2))
    (size : 1/((x:ℝ)+1)*G.modulus*G.modulus ≤ mass x (x^2))
    (shift : 1/((x:ℝ)+1)*((2*B:ℕ):ℝ)*((B:ℝ)+1) ≤ mass x (x^2)) :
    ∃ D : PeriodicBook G.modulus (B+B),
      D.cost x ≤ 2*A.cost x - N*(G.deviation x)^2/4 + 5 := by
  have ht : |G.deviation x/4| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [G.deviation_bound hx]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : meanOn x G.score = N*G.deviation x := (mul_div_cancel₀ _ hn.ne').symm
  refine ⟨(G.update A ht).blend.double,?_⟩
  have h := G.update_cost A ht hx size
  rw [he] at h
  linarith [(G.update A ht).double_bound hx shift]

end BandGame

def codeCost (x M B : ℕ) := sInf (Set.range (fun A : PeriodicBook M B => A.cost x))

theorem codeCost_nn {x : ℕ} (hx : 0 < mass x (x^2)) (M B : ℕ) : 0 ≤ codeCost x M B := by
  letI : Nonempty (PeriodicBook M B) := ⟨PeriodicBook.uniform M B⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨A,rfl⟩
  exact A.cost_nn hx

theorem codeCost_le {x M B : ℕ} (hx : 0 < mass x (x^2)) (A : PeriodicBook M B) :
    codeCost x M B ≤ A.cost x := by
  apply csInf_le _ (Set.mem_range_self A)
  refine ⟨0,?_⟩
  rintro _ ⟨D,rfl⟩
  exact D.cost_nn hx

theorem codeCost_bound {x : ℕ} (hx : 0 < mass x (x^2)) (M B : ℕ) :
    codeCost x M B ≤ B :=
  (codeCost_le hx (PeriodicBook.uniform M B)).trans (PeriodicBook.uniform_bound M B hx)

theorem BandGame.decrement {M B N x : ℕ} (G : BandGame M B N) (hN : 0 < N)
    (hx : 0 < mass x (x^2))
    (size : 1/((x:ℝ)+1)*G.modulus*G.modulus ≤ mass x (x^2))
    (shift : 1/((x:ℝ)+1)*((2*B:ℕ):ℝ)*((B:ℝ)+1) ≤ mass x (x^2)) :
    codeCost x G.modulus (B+B) + 7 + N*(G.deviation x)^2/4 ≤
    2*(codeCost x M B + 7) := by
  letI : Nonempty (PeriodicBook M B) := ⟨PeriodicBook.uniform M B⟩
  obtain ⟨_,⟨A,rfl⟩,ha⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun A : PeriodicBook M B => A.cost x))
    (show codeCost x M B < codeCost x M B + 1 by linarith)
  obtain ⟨D,hD⟩ := G.improve A hN hx size shift
  linarith [codeCost_le hx D]

def potential (x M B P : ℕ) (C : ℝ) := 32*C*((codeCost x M B + 7)/P)

theorem potential_range {x : ℕ} (hx : 0 < mass x (x^2)) (M b j : ℕ) {C : ℝ}
    (hc : 0 ≤ C) :
    potential x M (b*2^j) (2^j) C ∈ Set.Icc (0:ℝ) (32*C*(b+7)) := by
  have hh := codeCost_nn hx M (b*2^j)
  unfold potential
  constructor
  · positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < ((2^j:ℕ):ℝ))]
  have hb := codeCost_bound hx M (b*2^j)
  rw [Nat.cast_mul] at hb
  have hp : (1:ℝ) ≤ ((2^j:ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < (2:ℕ)^j)
  linarith

theorem BandGame.drop {M B N x P j : ℕ} (G : BandGame M B N) (hN : 0 < N)
    (hx : 0 < mass x (x^2)) (hp : 0 < P) {C : ℝ} (hc : 0 ≤ C)
    (count : (P:ℝ) ≤ C*j*N)
    (size : 1/((x:ℝ)+1)*G.modulus*G.modulus ≤ mass x (x^2))
    (shift : 1/((x:ℝ)+1)*((2*B:ℕ):ℝ)*((B:ℝ)+1) ≤ mass x (x^2)) :
    (2*G.deviation x)^2 ≤ j*(potential x M B P C -
      potential x G.modulus (B+B) (P*2) C) := by
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have h := mul_le_mul_of_nonneg_left (G.decrement hN hx size shift)
    (show 0 ≤ C*j by positivity)
  have hs := mul_le_mul_of_nonneg_right count (sq_nonneg (G.deviation x))
  unfold potential
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end
end Liouville.Residues
