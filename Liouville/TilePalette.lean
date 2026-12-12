import Liouville.TileBlock
namespace Liouville.Tile
open Finset Collision
noncomputable section
variable {b : ℕ}

/-- Codes of the cells occurring at the vertices of this block. -/
structure Palette (T : Block) (L : Cells) (key : ℕ → ℕ → Key b) where
  V : ℕ
  code : Fin V → Key b
  inj : Function.Injective code
  used : ∀ v, ∃ x ∈ T.S, ∃ i ∈ L.ids, key x i = code v
  covered : ∀ x ∈ T.S, ∀ i ∈ L.ids, ∃ v, key x i = code v

theorem palette (T : Block) (L : Cells) (key : ℕ → ℕ → Key b) :
    Nonempty (Palette T L key) := by
  let S := (T.S ×ˢ L.ids).image (fun a => key a.1 a.2)
  let e := S.equivFin
  refine ⟨⟨S.card,fun v => (e.symm v).val,?_,?_,?_⟩⟩
  · exact fun _ _ h => e.symm.injective (Subtype.ext h)
  · intro v
    obtain ⟨⟨x,i⟩,h,he⟩ := mem_image.mp (e.symm v).property
    exact ⟨x,(mem_product.mp h).1,i,(mem_product.mp h).2,he⟩
  intro x hx i hi
  have h : key x i ∈ S :=
    mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,hi⟩,rfl⟩
  exact ⟨e ⟨_,h⟩,congrArg Subtype.val (e.symm_apply_apply ⟨_,h⟩).symm⟩

namespace Palette
variable {T : Block} {L : Cells} {key : ℕ → ℕ → Key b} (p : Palette T L key)

def pieces (v : Fin p.V) (x : ℕ) := L.ids.filter fun i => key x i = p.code v

@[simp] theorem mem_pieces {v : Fin p.V} {x i : ℕ} :
    i ∈ p.pieces v x ↔ i ∈ L.ids ∧ key x i = p.code v :=
  mem_filter

theorem pairwise (x : ℕ) :
    (↑(univ : Finset (Fin p.V)) : Set (Fin p.V)).PairwiseDisjoint (fun v => p.pieces v x) := by
  intro v _ w _ hne
  apply disjoint_left.mpr
  intro i hv hw
  exact hne (p.inj (((p.mem_pieces.mp hv).2).symm.trans (p.mem_pieces.mp hw).2))

theorem disjoint (x : ℕ) :
    (∑ v, ∑ i ∈ p.pieces v x, L.width i) ≤ ∑ i ∈ L.ids, L.width i := by
  rw [← sum_biUnion (p.pairwise x)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
    exact (p.mem_pieces.mp hv).1
  exact fun i hi _ => sub_nonneg.mpr (L.positive i hi).le

theorem total {x : ℕ} (hx : x ∈ T.S) :
    (∑ v, ∑ i ∈ p.pieces v x, L.width i) = ∑ i ∈ L.ids, L.width i := by
  have hu : univ.biUnion (fun v => p.pieces v x) = L.ids := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
      exact (p.mem_pieces.mp hv).1
    intro hi
    obtain ⟨v,hv⟩ := p.covered x hx i hi
    exact mem_biUnion.mpr ⟨v,mem_univ _,p.mem_pieces.mpr ⟨hi,hv⟩⟩
  rw [← sum_biUnion (p.pairwise x),hu]
end Palette
end
end Liouville.Tile
