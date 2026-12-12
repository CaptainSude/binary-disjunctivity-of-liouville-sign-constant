import Liouville.NilCatalogBlocks
namespace Liouville.Sliding
open Finset Filter Fit
noncomputable section

namespace Maximum

/-- Moving each chosen point forward by at most H preserves the spacing
needed at any scale m ≤ H/2. Splitting at 2X leaves two dyadic ranges. -/
theorem shifted {X H m d : ℕ} {δ : ℝ} {P : ℕ → Prop}
    (hd : 0 < d) (hm : 0 < m) (hl : 2*m ≤ H) (hh : H ≤ 2*d*m) (hx : H ≤ X)
    (h₁ : ∀ T : Finset ℕ, Spaced X m T → (∀ x ∈ T, P x) →
      (T.card:ℝ)*m ≤ δ/(6*d)*X)
    (h₂ : ∀ T : Finset ℕ, Spaced (2*X) m T → (∀ x ∈ T, P x) →
      (T.card:ℝ)*m ≤ δ/(6*d)*((2*X:ℕ):ℝ))
    (S : Finset ℕ) (hs : Spaced X H S)
    (h : ∀ x ∈ S, ∃ y, x ≤ y ∧ y ≤ x+H ∧ P y) :
    (S.card:ℝ)*H ≤ δ*X := by
  classical
  choose! v vlo vhi hv using h
  have sep (x) (hu : x ∈ S) (y) (hw : y ∈ S) (hxy : x < y) :
      v x + 100*m ≤ v y := by
    have := hs.apart x hu y hw hxy
    have := vhi x hu
    have := vlo y hw
    omega
  let T := S.image v
  have card : T.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · have := sep x hx y hy h
      omega
    · exact h
    have := sep y hy x hx h
    omega
  have apart (x) (hu : x ∈ T) (y) (hw : y ∈ T) (hxy : x < y) : x+100*m ≤ y := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    rcases lt_trichotomy a b with h|h|h
    · exact sep a ha b hb h
    · exact False.elim ((ne_of_lt hxy) (congrArg v h))
    have := sep b hb a ha h
    omega
  have valid (y) (hy : y ∈ T) : X ≤ y ∧ y < 4*X ∧ P y := by
    obtain ⟨x,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_Ico.mp (hs.inside hu)
    have := vlo x hu
    have := vhi x hu
    exact ⟨by omega,by omega,hv x hu⟩
  let U := T.filter fun x => x < 2*X
  let V := T.filter fun x => ¬ x < 2*X
  have hu : Spaced X m U := by
    refine ⟨?_,fun x h y h' => apart x (mem_filter.mp h).1 y (mem_filter.mp h').1⟩
    intro x h
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    exact mem_Ico.mpr ⟨(valid x h₀).1,by omega⟩
  have hw : Spaced (2*X) m V := by
    refine ⟨?_,fun x h y h' => apart x (mem_filter.mp h).1 y (mem_filter.mp h').1⟩
    intro x h
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    have := (valid x h₀).2.1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hU := h₁ U hu fun x h => (valid x (mem_filter.mp h).1).2.2
  have hV := h₂ V hw fun x h => (valid x (mem_filter.mp h).1).2.2
  have he : T = U ∪ V := by
    ext x
    simp only [U,V,mem_union,mem_filter]
    tauto
  have hd' : Disjoint U V := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h').2 (mem_filter.mp h).2
  have hc : U.card + V.card = S.card := by rw [← card_union_of_disjoint hd',← he,card]
  calc
    _ ≤ (S.card:ℝ)*((2*d*m:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (Nat.cast_nonneg _)
    _ = 2*d*((U.card:ℝ)*m + (V.card:ℝ)*m) := by rw [← hc]; push_cast; ring
    _ ≤ 2*d*(δ/(6*d)*X+δ/(6*d)*((2*X:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hU hV) (by positivity)
    _ = δ*X := by push_cast; field_simp; ring
end Maximum
end
end Liouville.Sliding
