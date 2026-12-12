import Liouville.LocalTower
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
variable [Group G]

/-- Deleting a vertex loses at most its outgoing degree in the network
with both orientations. A loop is counted only once on the left. -/
theorem remove_vertex (A : Part D) (x : V) :
    ∃ B : Part D, B.links ⊆ A.links ∧ B.verts = A.verts.erase x ∧
      A.links.card ≤ B.links.card +
        ((both A).links.filter fun e => (oriented D).src e = x).card := by
  let L := A.links.filter fun i => D.src i ≠ x ∧ D.dst i ≠ x
  have hs : L ⊆ A.links := filter_subset _ _
  have he (i) (hi : i ∈ L) :
      D.src i ∈ A.verts.erase x ∧ D.dst i ∈ A.verts.erase x := by
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hi
    obtain ⟨hu,hv⟩ := A.endpoints i hm
    exact ⟨mem_erase.mpr ⟨ha,hu⟩,mem_erase.mpr ⟨hb,hv⟩⟩
  refine ⟨⟨A.verts.erase x,L,(erase_subset _ _).trans A.vsub,hs.trans A.esub,he⟩,hs,rfl,?_⟩
  let f (i : I) := (i,decide (D.src i ≠ x))
  have hf : (A.links \ L).card ≤
      ((both A).links.filter fun e => (oriented D).src e = x).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      refine mem_filter.mpr ⟨mem_both.mpr hm,?_⟩
      by_cases hx : D.src i = x
      · simp [f,oriented,hx]
      have hy : D.dst i = x := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hm,hx,h⟩)
      simp [f,oriented,hx,hy]
    intro i _ j _ hij
    exact congrArg Prod.fst hij
  exact (card_sdiff_add_card_eq_card hs).symm.le.trans
    ((Nat.add_comm _ _).le.trans (Nat.add_le_add_left hf _))

/-- Repeated deletion of low-degree vertices, with an explicit budget for
the number of original links discarded. -/
theorem core (A : Part D) (k : ℕ) :
    ∃ B : Part D, B.links ⊆ A.links ∧ B.verts ⊆ A.verts ∧
      A.links.card ≤ B.links.card + k*A.verts.card ∧
      ∀ x ∈ B.verts, k ≤ ((both B).links.filter fun e => (oriented D).src e = x).card := by
  by_cases h : ∀ x ∈ A.verts, k ≤ ((both A).links.filter fun e => (oriented D).src e = x).card
  · exact ⟨A,Subset.rfl,Subset.rfl,Nat.le_add_right _ _,h⟩
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨B,hb,hb',hl⟩ := remove_vertex A x
  have hc : B.verts.card + 1 = A.verts.card := by
    rw [hb']
    exact card_erase_add_one hx
  obtain ⟨C,hc₁,hc₂,hl',hv⟩ := core B k
  refine ⟨C,hc₁.trans hb,hc₂.trans (by rw [hb']; exact erase_subset _ _),?_,hv⟩
  rw [← hc,Nat.mul_succ]
  omega
termination_by A.verts.card
decreasing_by omega

end
end Liouville.Coeff
