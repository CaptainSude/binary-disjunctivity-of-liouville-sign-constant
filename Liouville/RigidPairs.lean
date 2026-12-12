import Liouville.RigidExclusion
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {G : Type} [Group G] {Γ : Subgroup G} {m r : ℕ} {A B : ℕ} {L : ℝ}
  {g U : ℝ → G}

namespace Layer
variable (R : Layer Γ m r)

theorem pairs (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ A) (hs : Room A B d L)
    (hg : R.Horizontal d g) (hx : R.Excludes d B x L g) :
    ∃ D ⊆ P, D.card ≤ (2*B+1)^m*r ∧
      ∀ s ∈ P \ D, ∀ q ∈ P \ D, ∀ U, R.Small d (s*q) B x L U →
      ∀ η ∈ lattice Γ 1, Rigid Γ (scale s (scale q (g*η))) U := by
  obtain ⟨D,hd,hc,h⟩ := R.adjusted P hs hg hx
  refine ⟨D,hd,hc,?_⟩
  intro s hs q hq U hu η hη
  rw [compose,← Nat.cast_mul]
  obtain ⟨hs₁,hs₂⟩ := mem_sdiff.mp hs
  obtain ⟨hq₁,hq₂⟩ := mem_sdiff.mp hq
  have ht (p : ℕ) (he : p.Prime) (hv : p ∣ s*q) : p = s ∨ p = q := by
    simpa only [Nat.prime_dvd_prime_iff_eq he (hp s hs₁),
      Nat.prime_dvd_prime_iff_eq he (hp q hq₁)] using he.dvd_mul.mp hv
  apply h _ (mul_pos (hp s hs₁).pos (hp q hq₁).pos) (hl s hs₁ q hq₁) _ _ _ hu _ hη
  · intro p he hv
    rcases ht p he hv with rfl|rfl <;> assumption
  intro p he hv
  rcases ht p (hp p (hd he)) hv with rfl|rfl <;> contradiction
end Layer
end
end Liouville.Tower.Priming
