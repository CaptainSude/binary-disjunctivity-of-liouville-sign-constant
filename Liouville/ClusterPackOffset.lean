import Liouville.ClusterPackSeedBins
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

def index (c x : ℝ) := ⌊2*x+c⌋₊

theorem common_index {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x-y| ≤ 1/10) :
    index 0 x = index 0 y ∨ index (1/2) x = index (1/2) y := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b-a ≤ 1/10)
      (hne : index 0 a ≠ index 0 b) : index (1/2) a = index (1/2) b := by
    have hl : index 0 a ≤ index 0 b := Nat.floor_mono (by linarith)
    have ht : (index 0 a : ℝ)+1 ≤ index 0 b := by exact_mod_cast lt_of_le_of_ne hl hne
    have he : (index 0 b : ℝ) ≤ 2*b+0 := Nat.floor_le (by linarith)
    have hg : 2*a+0 < (index 0 a : ℝ) + 1 := Nat.lt_floor_add_one _
    apply Eq.trans (b:=index 0 a+1)
    · apply (Nat.floor_eq_iff (by linarith)).mpr
      push_cast
      constructor <;> linarith
    symm
    apply (Nat.floor_eq_iff (by linarith)).mpr
    push_cast
    constructor <;> linarith
  apply or_iff_not_imp_left.mpr
  intro hn
  rcases le_total x y with h₁|h₁
  · exact aux x y hx h₁ (by linarith [(abs_le.mp h).1]) hn
  exact (aux y x hy h₁ (abs_le.mp h).2 (Ne.symm hn)).symm

theorem narrow {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : index c x = index c y) : |x-y| < 1/2 := by
  have he : (index c x : ℝ) ≤ 2*x+c := Nat.floor_le (by positivity)
  have hh : (index c y : ℝ) ≤ 2*y+c := Nat.floor_le (by positivity)
  have h₁ : 2*x+c < (index c x : ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : 2*y+c < (index c y : ℝ)+1 := Nat.lt_floor_add_one _
  rw [h] at he h₁
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem count_edges (R : α → α → Prop) (A : Finset α) :
    ((A ×ˢ A).filter fun p => R p.1 p.2).card = edges R A := by
  rw [edges,card_filter,sum_product,sum_comm]
  simp only [card_filter]

def bin (V : Finset α) (z : α → ℝ) (c : ℝ) (i : ℕ) :=
  V.filter fun x => index c (z x) = i

theorem offset {R : α → α → Prop} {z : α → ℝ} {Y : ℕ}
    (hz : ∀ x ∈ V, 0 ≤ z x ∧ z x ≤ 4*Y)
    (hr : ∀ x ∈ V, ∀ y ∈ V, R x y → |z x-z y| ≤ 1/10) :
    ∃ c : ℝ, 0 ≤ c ∧ edges R V ≤ 2 * ∑ i ∈ range (8*Y+1), edges R (bin V z c i) := by
  let I := range (8*Y+1)
  let E := (V ×ˢ V).filter fun p => R p.1 p.2
  let A (c : ℝ) (i : ℕ) := bin V z c i
  let F (c : ℝ) := I.biUnion fun i => ((A c i) ×ˢ (A c i)).filter fun p => R p.1 p.2
  have hh (x y) (hx : x ∈ V) (hy : y ∈ V) (h : R x y)
      (c : ℝ) (hc : 0 ≤ c) (ht : c ≤ 1/2) (he : index c (z x) = index c (z y)) :
      (x,y) ∈ F c := by
    have hb : index c (z y) ∈ I := by
      rw [mem_range,index,Nat.floor_lt (by linarith [(hz y hy).1])]
      push_cast
      linarith [(hz y hy).2]
    exact mem_biUnion.mpr ⟨_,hb,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,he⟩,mem_filter.mpr ⟨hy,rfl⟩⟩,h⟩⟩
  have hs : E ⊆ F 0 ∪ F (1/2) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rcases common_index (hz x hx).1 (hz y hy).1 (hr x hx y hy he) with h|h
    · exact mem_union_left _ (hh x y hx hy he 0 (by norm_num) (by norm_num) h)
    exact mem_union_right _ (hh x y hx hy he _ (by norm_num) le_rfl h)
  have hu (c : ℝ) : (F c).card ≤ ∑ i ∈ I, edges R (A c i) := by
    simp only [← count_edges]
    exact card_biUnion_le
  have ht : edges R V ≤ (F 0).card + (F (1/2)).card := by
    rw [← count_edges]
    exact (card_le_card hs).trans (card_union_le _ _)
  rcases le_total (F 0).card (F (1/2)).card with h|h
  · exact ⟨1/2,by norm_num,le_trans (by omega : edges R V ≤ 2*(F (1/2)).card)
      (Nat.mul_le_mul_left _ (hu _))⟩
  exact ⟨0,le_rfl,le_trans (by omega : edges R V ≤ 2*(F 0).card) (Nat.mul_le_mul_left _ (hu _))⟩

end
end Liouville.ClusterPack
