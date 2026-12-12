import Liouville.RelativeGrid
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

theorem extra {Q : Finset ℕ} {H h k : ℕ} (x : ℕ) (_hk : 0 < k) (hl : h ≤ H)
    (hw : (H:ℝ)-h ≤ 3*H/k)
    (hp : ∀ p ∈ Q, p.Prime ∧ (p:ℝ) ≤ (H:ℝ)/k) :
    ∑ n ∈ Ioc (x+h) (x+H), weight Q n ≤ 4*((H:ℝ)/k)*mass Q := by
  unfold weight mass
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro p hq
  obtain ⟨ha,hb⟩ := hp p hq
  have hc : 0 < (p:ℝ) := by exact_mod_cast ha.pos
  have he := sum_Ioc_consecutive (mark p) (Nat.zero_le (x+h)) (Nat.add_le_add_left hl x)
  rw [multiples ha.pos,multiples ha.pos] at he
  have hu := floor_upper ha.pos (x+H)
  have hd := floor_lower ha.pos (x+h)
  rw [Nat.cast_add] at hu hd
  have ht : 1 ≤ ((H:ℝ)/k)*(1/(p:ℝ)) := by
    rwa [← mul_div_assoc,mul_one,one_le_div hc]
  rw [mul_div_assoc] at hw
  linarith only [ht,hu,hd,he,mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1/(p:ℝ))]

theorem close {Q : Finset ℕ} {H h k : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ)
    (x : ℕ) (hk : 0 < k) (hl : h ≤ H) (hw : (H:ℝ)-h ≤ 3*H/k)
    (hp : ∀ p ∈ Q, p.Prime ∧ (p:ℝ) ≤ (H:ℝ)/k) :
    ‖bilinear χ v Q H x‖ ≤ ‖bilinear χ v Q h x‖ + 4*((H:ℝ)/k)*mass Q := by
  have ha := fun p h => (hp p h).1
  rw [← factor χ v ha,← factor χ v ha,block,block,
    ← sum_Ioc_consecutive _ (Nat.le_add_right x h) (Nat.add_le_add_left hl x)]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply le_trans _ (extra x hk hl hw hp)
  apply sum_le_sum
  intro n _
  have hn : 0 ≤ weight Q n := sum_nonneg fun p _ => by unfold mark; split <;> norm_num
  rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (mode_norm χ v n)

end
end Liouville.Characters
