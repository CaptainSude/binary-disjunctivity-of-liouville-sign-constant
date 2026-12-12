import Liouville.TowerRecruit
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

variable {α : Type} {Ω : Finset α} {k l t N : ℕ} {R S Z H : α → α → Prop}

theorem make_bed (hu : 0 < u) (hk : k ≤ u) (hl : l ≤ u)
    (hN : 2*k*N ≤ u^2)
    (h₁ : Closure k R S) (h₂ : Closure l S Z)
    (hball : ∀ x ∈ Ω, (ball Ω Z x).card ≤ N) :
    Nonempty (Bed Ω R Z u) := by
  obtain ⟨Q,_,hq,hm,hc,_⟩ :=
    bookkeeping Ω hu hk hl hN h₁ h₂
      (show Closure 1 Z (fun _ _ => True) from fun _ _ _ _ _ => trivial) hball
  exact Liouville.Tower.beds (fun _ h => mem_allLarge.mpr (hq _ h)) hc hm

structure Terminal (A : Schedule X Pr J u n m) (k l t N : ℕ) where
  S : V × ℕ → V × ℕ → Prop
  T : V × ℕ → V × ℕ → Prop
  H : V × ℕ → V × ℕ → Prop
  positive : 0 < u
  first : k ≤ u
  second : l ≤ u
  room : 2*k*N ≤ u^2
  one : Closure k A.Z S
  two : Closure l S T
  three : Closure t T H
  bound : ∀ x ∈ X.A.verts ×ˢ Pr, (ball (X.A.verts ×ˢ Pr) T x).card ≤ N
  realize : ∀ r ∈ Pr, ∃ F : Fans X r u, ∀ x ∈ X.A.verts,
    Clique H (A.pool r x) → A.pool r x ⊆ F.pool x

theorem terminal (B : A.Terminal k l t N) :
    ∃ E ⊆ X.A.verts ×ˢ Pr, u^2*E.card ≤ 4*t*N*(X.A.verts.card*Pr.card) ∧ A.Fit E := by
  obtain ⟨_,E,_,_,_,he,hb,hg⟩ :=
    bookkeeping _ B.positive B.first B.second B.room B.one B.two B.three B.bound
  rw [card_product] at hb
  refine ⟨E,he,hb,?_⟩
  intro r hr
  obtain ⟨F,hf⟩ := B.realize r hr
  exact ⟨F,fun x hx h => hf x hx (hg _ h)⟩
end Schedule
end
end Liouville.Tower
