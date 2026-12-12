import Liouville.RigidConjugate
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {G : Type} [Group G] {Γ : Subgroup G} {m r : ℕ} {A B : ℕ} {L : ℝ}
  {g U : ℝ → G}

namespace Layer
variable (R : Layer Γ m r)

def Excludes (d B : ℕ) (x L : ℝ) (g : ℝ → G) :=
  ∀ k ∈ R.tests B, ¬ Weak (R.FormValue g k) x L B d 1

theorem bad_primes (P : Finset ℕ) (hs : Room A B d L)
    (hg : R.Horizontal d g) (hx : R.Excludes d B x L g) :
    ∃ D ⊆ P, D.card ≤ (2*B+1)^m*r ∧
      ∀ a : ℕ, 0 < a → a ≤ A → (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P) →
      (∀ p ∈ D, ¬ p ∣ a) → ∀ U, R.Small d a B x L U → Rigid Γ (scale a g) U := by
  obtain ⟨D,hd,hc,he⟩ := bad_set (R.tests B) P (R.FormValue g) hx hs
  refine ⟨D,hd,hc.trans (R.size B),?_⟩
  intro a ha hl hp hn U h hi
  obtain ⟨u,hu,hf⟩ := R.fixed_hor h hs ha hl hi
  apply R.rigid h hs ha hl hi hf
  intro j
  by_contra hj
  have ht : R.forms u j ∈ R.tests B :=
    mem_erase.mpr ⟨hj,mem_image.mpr ⟨(u,j),mem_product.mpr ⟨hu,mem_univ j⟩,rfl⟩⟩
  exact he a ha hl hp hn _ ht (R.weak_form hg h hi hf j)

theorem adjusted (P : Finset ℕ) (hs : Room A B d L)
    (hg : R.Horizontal d g) (hx : R.Excludes d B x L g) :
    ∃ D ⊆ P, D.card ≤ (2*B+1)^m*r ∧
      ∀ a : ℕ, 0 < a → a ≤ A → (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P) →
      (∀ p ∈ D, ¬ p ∣ a) → ∀ U, R.Small d a B x L U →
      ∀ η ∈ lattice Γ 1, Rigid Γ (scale a (g*η)) U := by
  obtain ⟨D,hd,hc,h⟩ := R.bad_primes P hs hg hx
  refine ⟨D,hd,hc,?_⟩
  intro a ha hl hp hn U hu η hη
  rw [map_mul]
  apply (h a ha hl hp hn U hu).adjusted
  exact level_one one_pos (level_scale (by simpa [level] using hη : η ∈ level Γ 1) a)
end Layer
end
end Liouville.Tower.Priming
