import Liouville.ClusterPackOffset
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {β : Type} {Y d : ℕ}

theorem seeds {z : α → ℝ} {tag : α → β} {P : Finset β}
    (hR : ∀ x y, R x y → R y x) (hS : Closure k R S)
    (hz : ∀ x ∈ V, 0 ≤ z x ∧ z x ≤ 4*Y)
    (hr : ∀ x ∈ V, ∀ y ∈ V, R x y → |z x-z y| ≤ 1/10)
    (hp : ∀ x ∈ V, tag x ∈ P)
    (hi : ∀ x ∈ V, ∀ y ∈ V, tag x = tag y → |z x-z y| < 1/2 → x = y)
    (hd : 0 < d) (hn : 0 < P.card) (hy : 0 < Y)
    (hk : 2*(18*d)*(4*(2*(18*d))*k) ≤ P.card)
    (he : Y*P.card^2 ≤ d*edges R V) :
    ∃ (J : Finset ℕ) (B : ℕ → Finset α) (G : Finset β),
      (J : Set ℕ).PairwiseDisjoint B ∧
      (∀ i ∈ J, B i ⊆ V ∧ Clique S (B i) ∧ P.card ≤ cost (2*(18*d)) k * (B i).card) ∧
      Y ≤ 2*(18*d)*J.card ∧ G ⊆ P ∧ P.card ≤ 2*cost (2*(18*d)) k * G.card ∧
      ∀ r ∈ G, Y ≤ 2*(18*d)*(2*cost (2*(18*d)) k)*hits J B tag r := by
  obtain ⟨c,hc,hb⟩ := offset hz hr
  let I := range (8*Y+1)
  let A := bin V z c
  have hv (i) (_ : i ∈ I) (x) (hx : x ∈ A i) : tag x ∈ P := hp x (mem_filter.mp hx).1
  have hu (i) (_ : i ∈ I) : Set.InjOn tag (A i) := by
    intro x hx y hY hxy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hY,h₂⟩ := mem_filter.mp hY
    exact hi x hx y hY hxy (narrow (hz x hx).1 (hz y hY).1 hc (h₁.trans h₂.symm))
  have hsize : I.card = 8*Y+1 := card_range _
  have hm : I.card*P.card^2 ≤ 18*d*∑ i ∈ I, edges R (A i) := by
    have ha := Nat.mul_le_mul_right (P.card^2) (show I.card ≤ 9*Y by omega)
    change edges R V ≤ 2*∑ i ∈ I, edges R (A i) at hb
    linarith only [ha,he,Nat.mul_le_mul_left d hb]
  obtain ⟨J,_,B,G,hB,hJ,hG,hn',hG'⟩ := seed_bins hR hS I A P tag hv hu
    (by positivity) hn (card_pos.mp (by omega)) hk hm
  have hYI : Y ≤ I.card := by omega
  refine ⟨J,B,G,?_,?_,hYI.trans hJ,hG,hn',fun r h => hYI.trans (hG' r h)⟩
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hx hx'
    have ha : index c (z x) = i := (mem_filter.mp ((hB i hi).1 hx)).2
    have hh : index c (z x) = j := (mem_filter.mp ((hB j hj).1 hx')).2
    exact hij (ha.symm.trans hh)
  intro i hi
  exact ⟨(hB i hi).1.trans (filter_subset _ _),(hB i hi).2⟩

end
end Liouville.ClusterPack
