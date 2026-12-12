import Liouville.GeneratedTiles
import Liouville.RowTest
namespace Liouville.Generated
open Windows Residues
noncomputable section

theorem space_inclusion {g h : ℕ → Rows} (hs : ∀ i, g i ∈ space h) :
    space g ≤ space h := by
  rintro _ ⟨u,rfl⟩
  induction u with
  | atom i => exact hs i
  | add _ _ hu hv => exact (space h).add_mem hu hv
  | mul _ _ hu hv =>
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    exact ⟨.mul u v,by simp only [eval,hu,hv]⟩
  | scale r _ hu => exact (space h).smul_mem r hu
  | cut _ hu => exact clip_mem h hu

namespace Basis
variable (P : Basis)

def selected (depth : ℕ → ℕ) (i k : ℕ) : Rows := if i ≤ depth k then P.g k else 0

def levels (depth : ℕ → ℕ) : P.Levels where
  layer i := (space (P.selected depth i)).comap (space P.g).subtype
  base x := by
    change x.val ∈ space (P.selected depth 0)
    have he : P.selected depth 0 = P.g := by funext k; simp [selected]
    rw [he]
    exact x.property
  stable i x hx := clip_mem (P.selected depth i) hx

theorem decreasing (depth : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    (P.levels depth).layer j ≤ (P.levels depth).layer i := by
  apply Submodule.comap_mono
  apply space_inclusion
  intro k
  by_cases hj : j ≤ depth k
  · exact ⟨.atom k,by simp [eval,selected,hj,h.trans hj]⟩
  · rw [selected,if_neg hj]
    exact (space _).zero_mem

variable (hm : MertensInput) (T : P.Levels)

def Tests : Prop := ∀ i x, ∀ hx : x ∈ P.source hm T i,
  P.data.GroupTests hm (P.source_bounded hm T i hx) (P.closedLayer hm T (i+1))

def tiles (h : P.Tests hm T) : P.data.Tiles hm where
  space := P.closedLayer hm T
  closed _ := Submodule.isClosed_topologicalClosure _
  base := P.zero_layer hm T
  source := P.source hm T
  bounded := P.source_bounded hm T
  dense := P.scaled_dense hm T
  groups i x hx := P.data.projected hm (h i x hx)

def Returns (h : P.Tests hm T) :=
  ∀ v ∈ P.data.K hm, (P.data.A hm).U v = v → (∀ i, v ∈ P.closedLayer hm T i) →
    ∀ c : ℕ → (P.data.slices hm).S.H, (∀ a, c a ∈ P.source hm T (4*(a+1)+2)) →
    (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : ((P.data.extension hm (P.tiles hm T h)).generators hm
      (P.data.readings hm)).Comparisons v c, ReturnData R

def returnModel (h : P.Tests hm T) (r : P.Returns hm T h) : P.data.ReturnModel hm :=
  ⟨P.tiles hm T h,P.source hm T,P.source_bounded hm T,P.bounded_dense hm T,r⟩

end Basis
end
end Liouville.Generated
