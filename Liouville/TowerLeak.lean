import Liouville.TowerBoundary
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {A : Part D} (U : Layers A J)

namespace Layers
def front (i : ℕ) := A.keep U.Q (U.R (i+1)) (U.inside _)
def back (i : ℕ) := A.keep U.Q (A.verts \ U.R (i+1)) sdiff_subset
def left (i : ℕ) := U.R (i+1) \ U.R i
def right (i : ℕ) := U.R (i+2) \ U.R (i+1)

omit [Group G]
theorem sizes (i : ℕ) :
    A.verts.card = (U.front i).verts.card + (U.back i).verts.card := by
  change _ = (U.R (i+1)).card + (A.verts \ _).card
  rw [card_sdiff_of_subset (U.inside _)]
  have := card_le_card (U.inside (i+1))
  omega

theorem leak {i : ℕ} (hi : i+2 ≤ 2*J) :
    A.links.card ≤ (U.front i).links.card + (U.back i).links.card +
      (D.between (U.left i) (U.right i)).card + (A.links \ U.Q).card := by
  let B := (U.front i).links ∪ (U.back i).links
  let E := D.between (U.left i) (U.right i)
  have hs : A.links ⊆ B ∪ E ∪ (A.links \ U.Q) := by
    intro e he
    obtain ⟨ha,hb⟩ := A.endpoints _ he
    by_cases h : e ∈ U.Q
    · apply mem_union_left
      have h₁ := U.adjacent e he h i (by omega)
      have h₂ := U.adjacent e he h (i+1) (by omega)
      by_cases hx : D.src e ∈ U.R (i+1) <;> by_cases hy : D.dst e ∈ U.R (i+1)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,h,hx,hy⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨A.esub he,Or.inl
          ⟨mem_sdiff.mpr ⟨hx,mt h₁.1 hy⟩,mem_sdiff.mpr ⟨h₂.1 hx,hy⟩⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨A.esub he,Or.inr
          ⟨mem_sdiff.mpr ⟨hy,mt h₁.2 hx⟩,mem_sdiff.mpr ⟨h₂.2 hy,hx⟩⟩⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨he,h,mem_sdiff.mpr ⟨ha,hx⟩,mem_sdiff.mpr ⟨hb,hy⟩⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))

end Layers
end
end Liouville.Tower
