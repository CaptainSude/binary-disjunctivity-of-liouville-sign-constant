import Liouville.TowerSchedule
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

variable (F : Fans X r u) (E : Finset (V × ℕ)) (Q : Finset (I × Bool))

def starts (r : ℕ) := X.A.verts.filter fun x => (x,r) ∉ E ∧ A.large 0 r x
def keep (X : State D P Γ) (Q : Finset (I × Bool)) :=
  X.A.links.filter fun i => (i,false) ∈ Q

theorem lost (Q : Finset (I × Bool)) : (X.A.links \ keep X Q).card ≤ ((both X.A).links \ Q).card := by
  apply card_le_card_of_injOn (fun i => (i,false))
  · intro i hi
    obtain ⟨he,hk⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_both.mpr he,fun h => hk (mem_filter.mpr ⟨he,h⟩)⟩
  exact fun _ _ _ _ h => (Prod.mk.inj h).1

variable (hF : ∀ x ∈ X.A.verts, (x,r) ∉ E → A.pool r x ⊆ F.pool x)
  (hr : ∀ i ∈ Q, rev i ∈ Q)
  (he : ∀ i ∈ Q, ((oriented D).dst i,r) ∉ E)
  (hp : ∀ j ≤ 2*J, ∀ i ∈ Q, A.Passed j r i)

def march (hF : ∀ x ∈ X.A.verts, (x,r) ∉ E → A.pool r x ⊆ F.pool x)
    (hr : ∀ i ∈ Q, rev i ∈ Q)
    (he : ∀ i ∈ Q, ((oriented D).dst i,r) ∉ E)
    (hp : ∀ j ≤ 2*J, ∀ i ∈ Q, A.Passed j r i) : Walk F J where
  Q := keep X Q
  large j x := (x,r) ∉ E ∧ A.large j r x
  covered j hj x hx hl :=
    (A.covered (by omega) hl.2).trans (card_le_card (hF x hx hl.1))
  forward := by
    intro i hi hq j hj hl
    have hf := (mem_filter.mp hq).2
    have hg : (D.dst i,r) ∉ E := he (i,false) hf
    obtain ⟨hn,B,hb,hc,hy⟩ := A.next hj (hp j hj (i,false) hf) hl.2
    obtain ⟨hs,hd⟩ := X.A.endpoints _ hi
    refine ⟨⟨hg,hn⟩,B,hy.trans (hF _ hd hg),hc,?_⟩
    intro z hz
    obtain ⟨e,h₁,h₂,h₃,h₄⟩ := forward_image A.ordered hi (hb hz)
    exact ⟨e,h₁,h₂,h₃,hF _ hs hl.1 (A.picked hj hl.2 h₄)⟩
  backward := by
    intro i _ hq j hj hl
    have hb : (i,true) ∈ Q := hr (i,false) (mem_filter.mp hq).2
    exact ⟨he (i,true) hb,(A.next hj (hp j hj (i,true) hb) hl.2).1⟩

include hF hr he hp in
theorem passage (hl : L ≤ r) (hs : β*X.A.verts.card ≤ (A.starts E r).card)
    (hloss : ρ + (((both X.A).links \ Q).card:ℝ) ≤ τ/8*(β*X.A.verts.card)*W) :
    Passage X L J β ρ τ W := by
  let B := A.march F E Q hF hr he hp
  refine ⟨r,B.layers,hl,hs.trans (Nat.cast_le.mpr (card_le_card ?_)),
    le_trans (add_le_add_left (Nat.cast_le.mpr (lost (X:=X) Q)) _) hloss,B.usable⟩
  intro x hx
  obtain ⟨hv,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hv,0,le_rfl,hx⟩
end Schedule
end
end Liouville.Tower
