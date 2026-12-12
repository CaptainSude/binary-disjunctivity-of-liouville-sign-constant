import Liouville.CharacterVariance
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

theorem split_weighted (P : Finset ℕ) (f : ℕ → ℂ) (X H : ℕ) :
    total (weighted P f) X H ≤ ∑ Q ∈ menu P, total (weighted Q f) X H := by
  have he (n : ℕ) : weighted P f n = ∑ Q ∈ menu P, weighted Q f n := by
    have ht := sum_biUnion (menu_separate P) (f := fun p => mark p n)
    rw [menu_union] at ht
    simp only [weighted,weight,ht,sum_smul,id]
  unfold total block
  simp_rw [he]
  rw [sum_comm (s := menu P)]
  apply sum_le_sum
  intro t _
  rw [sum_comm]
  exact norm_sum_le _ _

theorem from_bands {X H : ℕ} {P : Finset ℕ} {ε : ℝ} {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hh : H ≤ X) (he : 0 < ε)
    (hp : ∀ p ∈ P, p.Prime) (hc : P.card ≤ X) (hm : 60/ε^2 < mass P)
    (hb : ∀ Q ∈ menu P, total (weighted Q f) X H ≤ ε/2*X*H*mass Q) :
    total f X H ≤ ε*X*H := by
  have h₁ := sum_le_sum (s := Ico X (2*X)) fun x _ => block_error hf P H x
  rw [← mul_sum,sum_add_distrib] at h₁
  have h₂ := (split_weighted P f X H).trans (sum_le_sum hb)
  have ht := sum_biUnion (menu_separate P) (f := fun p : ℕ => 1/(p:ℝ))
  rw [menu_union] at ht
  have hd : ∑ Q ∈ menu P, mass Q = mass P := ht.symm
  rw [← mul_sum,hd] at h₂
  have h₃ := (overlap_cost hh _ (fun n => abs_nonneg (weight P n - mass P))).trans
    (mul_le_mul_of_nonneg_left (variation he hp hc hm) (Nat.cast_nonneg H))
  apply le_of_mul_le_mul_left _ (lt_trans (by positivity) hm : 0 < mass P)
  exact h₁.trans ((add_le_add h₂ h₃).trans (le_of_eq (by ring)))

theorem mode_norm (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ‖mode χ v n‖ ≤ 1 := by
  rw [mode,norm_mul,wave_norm,mul_one]
  exact χ.norm_le_one _

def bilinear (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (H x : ℕ) :=
  ∑ p ∈ Q, mode χ v p * ∑ n ∈ Ioc (x/p) ((x+H)/p), mode χ v n

theorem factor (χ : DirichletCharacter ℂ q) (v : ℝ) {Q : Finset ℕ} (hp : ∀ p ∈ Q, p.Prime)
    (H x : ℕ) : block (weighted Q (mode χ v)) H x = bilinear χ v Q H x := by
  simp only [block,weighted,weight,sum_smul,bilinear]
  rw [sum_comm]
  apply sum_congr rfl
  intro p h
  simp only [mark,ite_smul,one_smul,zero_smul,← sum_filter]
  rw [divided (hp p h).pos,sum_image (mul_right_injective₀ (hp p h).ne_zero).injOn,mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [mode,mode,mode,Nat.cast_mul,map_mul,wave_mul v (hp p h).pos (by
    exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)]
  ring

end
end Liouville.Characters
