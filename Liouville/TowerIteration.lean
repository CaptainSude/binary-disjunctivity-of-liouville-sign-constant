import Liouville.TowerRestriction
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {S : Type*} {T P : ℕ} {c K τ ξ : ℝ}
namespace Iteration
variable (D : Iteration S T P c K τ ξ)

theorem run (i : ℕ) (hi : i ≤ T) (x : S)
    (hd : τ ≤ D.density x) (hp : potential T i c (D.mass x) (D.density x)) :
    ∃ y, τ ≤ D.density y ∧ P^i * D.modulus x ≤ D.modulus y := by
  induction i generalizing x with
  | zero => exact ⟨x,hd,by simp⟩
  | succ i ih =>
    have hξ : ξ ≤ 1/4 := by
      have ht : 1 ≤ (T:ℝ) := by exact_mod_cast D.length
      nlinarith [D.cost,D.loss]
    generalize hr : D.rank x = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n hn =>
      have hx := D.floor_pos.trans_le hd
      obtain ⟨y,hy,ha|ha⟩ := D.step x hd
      · have hv := hp.lift hi D.loss D.cost D.capital hx (D.weight x) hy ha.2
        have ht : τ/2 ≤ D.density y := by nlinarith [ha.2]
        have hu := threshold D.length D.capital D.constant_pos (D.weight y) hv D.margin
          (lt_of_lt_of_le (half_pos D.floor_pos) ht) (D.expansion y) ht
        obtain ⟨z,hz,he⟩ := ih (by omega) y hu hv
        refine ⟨z,hz,?_⟩
        rw [pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ ha.1).trans he
      obtain ⟨hr',hm,hs⟩ := ha
      have hv := hp.restrict D.capital hx hy hs
      have ht : τ/2 ≤ D.density y := by
        rcases hs with h|⟨_,h⟩ <;> linarith [D.floor_pos]
      have hu := threshold D.length D.capital D.constant_pos (D.weight y) hv D.margin
        (lt_of_lt_of_le (half_pos D.floor_pos) ht) (D.expansion y) ht
      obtain ⟨z,hz,he⟩ := hn (D.rank y) (by omega) y hu hv rfl
      exact ⟨z,hz,(Nat.mul_le_mul_left _ hm).trans he⟩

theorem finish (x : S) (h : τ ≤ D.density x) (hm : 1 ≤ D.modulus x)
    (hc : 2*c*D.mass x ≤ D.density x^2) :
    ∃ y, τ ≤ D.density y ∧ τ ≤ 2*K*D.mass y ∧ P^T ≤ D.modulus y := by
  have hp : potential T T c (D.mass x) (D.density x) := by
    unfold potential
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) T)]
  obtain ⟨y,hy,hg⟩ := D.run T le_rfl x h hp
  exact ⟨y,hy,by linarith [D.expansion y,D.floor_pos],(Nat.le_mul_of_pos_right _ hm).trans hg⟩

end Iteration
end
end Liouville.Tower
