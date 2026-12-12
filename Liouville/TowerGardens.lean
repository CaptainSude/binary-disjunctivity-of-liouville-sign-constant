import Liouville.TowerWalk
import Liouville.ReplicateOriented
import Liouville.ClusterPackBridge
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}

open ClusterPack

variable {α : Type} {Z : Finset α} {R S : α → α → Prop} {Q : Finset (Finset α)}
def Rooted (Z : Finset α) (R : α → α → Prop) (u : ℕ) (x : α) :=
  ∃ B ∈ allLarge Z R u, x ∈ B

theorem allLarge.weaken {v : ℕ} (hu : u ≤ v) (h : ∀ x y, R x y → S x y) :
    allLarge Z R v ⊆ allLarge Z S u := by
  intro B hb
  obtain ⟨hz,hc,hr⟩ := mem_allLarge.mp hb
  exact mem_allLarge.mpr ⟨hz,hu.trans hc,fun x hx y hy => h x y (hr x hx y hy)⟩

theorem Rooted.subset {B : Finset α} {x : α} (hb : B ∈ allLarge Z R u) (hx : x ∈ B) :
    B ⊆ through (allLarge Z R u) x :=
  fun _ h => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hb,hx⟩,h⟩

structure Bed (Z : Finset α) (R S : α → α → Prop) (u : ℕ) where
  sets : Finset (Finset α)
  budget : mass sets ≤ 4*Z.card
  pick : α → Finset α
  mem : ∀ x ∈ Z, pick x ∈ sets
  has : ∀ x ∈ Z, x ∈ pick x
  cl : ∀ x ∈ Z, pick x ⊆ Z ∧ (Clique S (pick x) ∨ pick x = {x})
  enough : ∀ x, Rooted Z R u x → pick x ∈ allLarge Z S u

theorem beds (h : Q ⊆ allLarge Z S u) (hc : Covers (allLarge Z R u) Q)
    (hm : mass Q ≤ 3*Z.card) : Nonempty (Bed Z R S u) := by
  have key (x : α) : ∃ B : Finset α, x ∈ B ∧ (B ∈ Q ∨ B = {x}) ∧
      (Rooted Z R u x → B ∈ Q) := by
    by_cases hx : Rooted Z R u x
    · obtain ⟨A,ha,hx⟩ := hx
      obtain ⟨B,hb,ht,_⟩ := hc A ha x hx
      exact ⟨B,ht,Or.inl hb,fun _ => hb⟩
    exact ⟨{x},by simp,Or.inr rfl,fun ha => (hx ha).elim⟩
  choose f hf using key
  refine ⟨Q ∪ Z.image (fun x => {x}),?_,f,?_,fun x _ => (hf x).1,?_,
    fun x hx => h ((hf x).2.2 hx)⟩
  · have ht := sum_union_inter (s₁:=Q) (s₂:=Z.image (fun x => ({x} : Finset α))) (f:=fun x => x.card)
    have ht' : ∑ x ∈ Z.image (fun x => ({x} : Finset α)), x.card ≤ Z.card := by
      rw [sum_image (fun _ _ _ _ he => singleton_inj.mp he)]
      simp
    unfold mass at *
    omega
  · intro x hx
    rcases (hf x).2.1 with hb|hb
    · exact mem_union_left _ hb
    exact mem_union_right _ (mem_image.mpr ⟨x,hx,hb.symm⟩)
  intro x hx
  rcases (hf x).2.1 with hb|hb
  · obtain ⟨hz,_,hs⟩ := mem_allLarge.mp (h hb)
    exact ⟨hz,Or.inl hs⟩
  exact ⟨by rw [hb]; exact singleton_subset_iff.mpr hx,Or.inr hb⟩
end
end Liouville.Tower
