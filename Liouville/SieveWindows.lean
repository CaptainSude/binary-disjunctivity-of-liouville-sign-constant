import Liouville.SieveVariance
namespace Liouville.Sieve
open Finset Sliding
noncomputable section

def score (H : ℕ) (f : ℕ → ℕ → ℝ) (x p : ℕ) :=
  |∑ t ∈ Ioc x (x+H), mark p t * f x t|

variable {X H : ℕ} {f : ℕ → ℕ → ℝ} {P S : Finset ℕ} {η : ℝ}

theorem score_upper {x p : ℕ} (hp : 0 < p) (hh : p ≤ H)
    (hf : ∀ t ∈ Ioc x (x+H), |f x t| ≤ 1) : score H f x p ≤ 2*H*(1/(p:ℝ)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (local_multiples hp hh x)
  apply sum_le_sum
  intro t ht
  unfold mark
  split
  · simpa using hf _ ht
  simp

theorem single_window (H x : ℕ) (P : Finset ℕ)
    (hf : ∀ t ∈ Ioc x (x+H), |f x t| ≤ 1)
    (hc : η*H ≤ |∑ t ∈ Ioc x (x+H), f x t|) :
    mass P*(η*H) ≤ (∑ p ∈ P, score H f x p) +
      ∑ t ∈ Ioc x (x+H), |weight P t-mass P| := by
  let I := Ioc x (x+H)
  have hu : |∑ t ∈ I, weight P t*f x t| ≤ ∑ p ∈ P, score H f x p := by
    simp only [weight,sum_mul]
    rw [sum_comm]
    exact abs_sum_le_sum_abs _ _
  have he : |(∑ t ∈ I, weight P t*f x t) - mass P*(∑ t ∈ I, f x t)| ≤
      ∑ t ∈ I, |weight P t-mass P| := by
    rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro t ht
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf t ht)
  apply (mul_le_mul_of_nonneg_left hc (mass_nonneg P)).trans
  conv_lhs => rw [← abs_of_nonneg (mass_nonneg P),← abs_mul]
  change |mass P * ∑ t ∈ I, f x t| ≤ _ + ∑ t ∈ I, |weight P t-mass P|
  rw [abs_sub_comm] at he
  linarith only [hu,he,abs_sub_abs_le_abs_sub (mass P*(∑ t ∈ I, f x t))
    (∑ t ∈ I, weight P t*f x t)]

theorem window_total (hs : Spaced X H S) (hh : H ≤ X)
    (hf : ∀ x ∈ S, ∀ t ∈ Ioc x (x+H), |f x t| ≤ 1)
    (hc : ∀ x ∈ S, η*H ≤ |∑ t ∈ Ioc x (x+H), f x t|) (P : Finset ℕ) :
    S.card*(mass P*(η*H)) ≤ (∑ p ∈ P, ∑ x ∈ S, score H f x p) +
      ∑ t ∈ Ioc 0 (3*X), |weight P t-mass P| := by
  have ht := sum_le_sum (s := S) fun x hx => single_window H x P (hf x hx) (hc x hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_comm] at ht
  apply ht.trans
  apply add_le_add_left
  have hd : (S : Set ℕ).PairwiseDisjoint (fun x => Ioc x (x+H)) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro t h₁ h₂
    rw [mem_Ioc] at h₁ h₂
    rcases lt_or_gt_of_ne hxy with h|h
    · have := hs.apart x hx y hy h
      omega
    have := hs.apart y hy x hx h
    omega
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro t ht'
  obtain ⟨x,hx,hu⟩ := mem_biUnion.mp ht'
  have := mem_Ico.mp (hs.inside hx)
  rw [mem_Ioc] at hu ⊢
  omega

end
end Liouville.Sieve
