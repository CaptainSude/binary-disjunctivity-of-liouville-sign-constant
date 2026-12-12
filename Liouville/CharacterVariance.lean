import Liouville.CharacterOrthogonal
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

def weighted (P : Finset ℕ) (f : ℕ → ℂ) := fun n => weight P n • f n

theorem block_error {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (P : Finset ℕ) (H x : ℕ) :
    mass P * ‖block f H x‖ ≤ ‖block (weighted P f) H x‖ +
      ∑ n ∈ Ioc x (x+H), |weight P n - mass P| := by
  rw [← abs_of_nonneg (mass_nonneg P),← Real.norm_eq_abs,← norm_smul]
  apply (norm_le_norm_sub_add _ (block (weighted P f) H x)).trans
  rw [add_comm (‖block _ _ _‖)]
  apply add_le_add _ le_rfl
  rw [block,block,smul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [weighted,← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg P)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf n)

theorem overlap_cost {X H : ℕ} (hh : H ≤ X) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ x ∈ Ico X (2*X), ∑ n ∈ Ioc x (x+H), g n ≤
      H * ∑ n ∈ Ioc 0 (3*X), g n := by
  have he (x : ℕ) : ∑ n ∈ Ioc x (x+H), g n = ∑ i ∈ range H, g (x+1+i) := by
    rw [show Ioc x (x+H) = Ico (x+1) (x+H+1) by ext; simp; omega,sum_Ico_eq_sum_range]
    rw [show x+H+1-(x+1) = H by omega]
  simp_rw [he]
  rw [sum_comm,← nsmul_eq_mul,← card_range H,← sum_const,card_range]
  apply sum_le_sum
  intro i hi
  have ha := mem_range.mp hi
  let u := fun x : ℕ => x+1+i
  have hs : (Ico X (2*X)).image u ⊆ Ioc 0 (3*X) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hr⟩ := mem_Ico.mp hx
    unfold u
    rw [mem_Ioc]
    omega
  have hu := sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hg n)
  rw [sum_image (show Function.Injective u by intro x y he; unfold u at he; omega).injOn] at hu
  exact hu

theorem variation {X : ℕ} {P : Finset ℕ} {ε : ℝ} (he : 0 < ε)
    (hp : ∀ p ∈ P, p.Prime) (hc : P.card ≤ X) (hm : 60/ε^2 < mass P) :
    ∑ n ∈ Ioc 0 (3*X), |weight P n - mass P| ≤ ε/2*mass P*X := by
  have hm' : 0 < mass P := lt_trans (by positivity) hm
  have ht := deviation hp (3*X)
  push_cast at ht
  apply le_of_sq_le_sq _ (by positivity)
  apply ht.trans
  have hn : (P.card:ℝ) ≤ X := by exact_mod_cast hc
  have h₁ := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hm
  linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (X:ℝ)*mass P),
    mul_le_mul_of_nonneg_right h₁.le (by positivity : 0 ≤ (X:ℝ)^2*mass P)]

end
end Liouville.Characters
