import Liouville.TowerMarch
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}
open ClusterPack Replicate
variable {n m : ℕ} {Pr : Finset ℕ}

namespace Schedule
variable (A : Schedule X Pr J u n m)

def removed (X : State D P Γ) (E : Finset (V × ℕ)) (r : ℕ) :=
  (both X.A).links.filter fun i => ((oriented D).dst i,r) ∈ E

theorem removed_bound (E : Finset (V × ℕ)) (U : Finset ℕ) (ho : Ordered X.A)
    (hu : Unique X.A) (hs : SrcUnique X.A)
    (hp : ∀ i ∈ X.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr) :
    ∑ r ∈ U, (removed X E r).card ≤ E.card*Pr.card^2 := by
  let H := oriented D
  have hcard : (E ×ˢ Pr ×ˢ Pr).card = E.card*Pr.card^2 := by simp [sq]
  rw [← card_sigma,← hcard]
  apply card_le_card_of_injOn (fun a => ((H.dst a.2,a.1),H.p a.2,H.q a.2))
  · intro z hz
    obtain ⟨he,h₁⟩ := mem_filter.mp (mem_sigma.mp hz).2
    exact mem_product.mpr ⟨h₁,mem_product.mpr (both_primes hp _ he)⟩
  rintro ⟨r,i⟩ hi ⟨s,j⟩ hj he
  have hi' := (mem_filter.mp (mem_sigma.mp hi).2).1
  have hj' := (mem_filter.mp (mem_sigma.mp hj).2).1
  simp only [Prod.mk.injEq] at he
  have hij := unique_both ho hu hs i hi' j hj' he.1.1 he.2
  have hrs : r = s := he.1.2
  subst s j
  rfl
end Schedule
end
end Liouville.Tower
