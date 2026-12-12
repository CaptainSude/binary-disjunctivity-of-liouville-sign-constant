import Liouville.PrefixTwist
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

def Vanishes (g : ℕ → ℂ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ‖partialSum g N‖ ≤ δ*N

theorem Vanishes.uniform {g : ℕ → ℂ} (hg : Vanishes g) {B : ℝ}
    (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, |v| ≤ B →
      ‖partialSum (fun n => twist n v * g n) N‖ ≤ ε*N := by
  let δ := ε/(2*(1+2*B))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ*(2*(1+2*B)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hg δ hd)
  let C := ∑ n ∈ Ioc 0 R, 2*‖partialSum g n‖
  filter_upwards [eventually_ge_atTop (R+1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*C/ε))] with N hn hx
  intro v hv
  let f := fun n => ‖twist n v - twist (n+1) v‖ * ‖partialSum g n‖
  have ha : ∑ n ∈ Ioc 0 R, f n ≤ C := by
    apply sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [twist_norm,one_add_one_eq_two] using norm_sub_le (twist n v) (twist (n+1) v)
  have ht : ∑ n ∈ Ioc R (N-1), f n ≤ 2*B*δ*N := by
    trans ∑ _n ∈ Ioc R (N-1), 2*B*δ
    · apply sum_le_sum
      intro n h
      have hr := (mem_Ioc.mp h).1
      have hp : 0 < n := by omega
      have hi := twist_step v hp
      rw [norm_sub_rev] at hi
      unfold f
      apply (mul_le_mul_of_nonneg_left (hR n hr.le) (norm_nonneg _)).trans
      linarith only [mul_le_mul_of_nonneg_right (hi.trans
        (mul_le_mul_of_nonneg_left hv (by norm_num))) hd.le]
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)
  have hw := add_le_add ha ht
  rw [sum_Ioc_consecutive f (Nat.zero_le R) (by omega)] at hw
  apply (norm_le_norm_sub_add _ (twist N v * partialSum g N)).trans
  rw [partial_step,norm_mul,twist_norm,one_mul]
  apply (add_le_add (norm_sum_le _ _) (hR N (by omega))).trans
  simp only [norm_mul]
  change 2*C/ε ≤ (N:ℝ) at hx
  apply (add_le_add_right hw (δ*N)).trans
  linarith only [(div_le_iff₀ he).mp hx,congrArg (fun x : ℝ => x*N) hd']
end
end Liouville.Prefix
