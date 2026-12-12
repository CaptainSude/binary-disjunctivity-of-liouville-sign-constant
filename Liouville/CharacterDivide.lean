import Liouville.CharacterWave
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}

theorem divide (hd : 0 < d) (q r H t : ℕ) (v : ℝ) :
    block (select (d*q) (d*r) v) H t =
      wave v d * ∑ n ∈ Ioc (t/d) ((t+H)/d), select q r v n := by
  rw [block,← sum_filter_of_ne (p := fun n => d ∣ n) (by
    intro n _ h
    by_contra hn
    have he : ¬ n ≡ d*r [MOD d*q] := fun e =>
      hn ((e.dvd_iff (dvd_mul_right d q)).mpr (dvd_mul_right d r))
    exact h (if_neg he)),Sieve.divided hd,sum_image (mul_right_injective₀ hd.ne').injOn,mul_sum]
  apply sum_congr rfl
  intro n hn
  simp only [select,Nat.ModEq.mul_left_cancel_iff' hd.ne',wave_mul v hd
    (show 0 < n from lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1),mul_ite,mul_zero]

theorem short (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hd : 0 < d) (H t : ℕ) :
    ‖∑ n ∈ Ioc (t/d) ((t+H)/d), f n‖ ≤ ‖block f (H/d) (t/d)‖ + 1 := by
  have he := Nat.add_div_le_add_div t H d
  rw [← sum_Ioc_consecutive f (Nat.le_add_right (t/d) (H/d)) he,block]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hf i)).trans
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  exact_mod_cast (show (t+H)/d-(t/d+H/d) ≤ 1 by rw [Nat.add_div hd]; split <;> omega)

theorem divide_norm (hd : 0 < d) (q r H t : ℕ) (v : ℝ) :
    ‖block (select (d*q) (d*r) v) H t‖ ≤
      ‖block (select q r v) (H/d) (t/d)‖ + 1 := by
  rw [divide hd,norm_mul,wave_norm,one_mul]
  apply short _ _ hd
  intro n
  unfold select
  split <;> simp [wave_norm]

end
end Liouville.Characters
