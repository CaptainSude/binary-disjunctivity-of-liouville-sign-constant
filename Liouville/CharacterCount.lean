import Liouville.CharacterDivide
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}

theorem count {X : ℕ} (hd : 0 < d) (hx : 2 ≤ X/d) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ t ∈ Ico X (2*X), f (t/d) ≤ d * ∑ u ∈ Ico (X/d) (4*(X/d)), f u := by
  have hm (t) (ht : t ∈ Ico X (2*X)) : t/d ∈ Ico (X/d) (4*(X/d)) := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp ht
    have hu : t/d ≤ (2*X)/d := Nat.div_le_div_right hb.le
    rw [two_mul,Nat.add_div hd] at hu
    exact mem_Ico.mpr ⟨Nat.div_le_div_right ha,by split at hu <;> omega⟩
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro u _
  let s := (Ico X (2*X)).filter fun t => t/d = u
  have hs : s ⊆ Ico (u*d) ((u+1)*d) := by
    intro t ht
    rw [mem_Ico,← (mem_filter.mp ht).2]
    exact ⟨Nat.div_mul_le_self _ _,by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hd⟩
  have hh : s.card ≤ d := by
    simpa [Nat.card_Ico,add_mul] using card_le_card hs
  change ∑ t ∈ s, f (t/d) ≤ _
  rw [sum_congr rfl (fun t ht => congrArg f (mem_filter.mp ht).2),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (hf _)

def total (f : ℕ → ℂ) (X H : ℕ) :=
  ∑ t ∈ Ico X (2*X), ‖block f H t‖

theorem total_div {X : ℕ} (hd : 0 < d) (hx : 2 ≤ X/d) (q r H : ℕ) (v : ℝ) :
    total (select (d*q) (d*r) v) X H ≤
      d*(total (select q r v) (X/d) (H/d)+total (select q r v) (2*(X/d)) (H/d)) + X := by
  unfold total
  apply (sum_le_sum (fun t _ => divide_norm hd q r H t v)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    show 2*X-X=X by omega,sum_Ico_consecutive _ (by omega) (by omega),
    show 2*(2*(X/d)) = 4*(X/d) by omega]
  exact add_le_add (count hd hx (fun t => ‖block (select q r v) (H/d) t‖)
    (fun _ => norm_nonneg _)) le_rfl

end
end Liouville.Characters
