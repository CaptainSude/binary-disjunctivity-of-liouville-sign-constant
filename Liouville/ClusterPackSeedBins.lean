import Liouville.ClusterPackSeed
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {β ι : Type} {d : ℕ}

def hits (J : Finset ι) (B : ι → Finset α) (tag : α → β) (r : β) :=
  (J.filter fun i => r ∈ (B i).image tag).card

theorem double_count (J : Finset ι) (B : ι → Finset α) (P : Finset β) (tag : α → β)
    (hp : ∀ i ∈ J, ∀ x ∈ B i, tag x ∈ P)
    (hi : ∀ i ∈ J, Set.InjOn tag (B i)) :
    ∑ r ∈ P, hits J B tag r = ∑ i ∈ J, (B i).card := by
  simp only [hits,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i h
  rw [sum_boole,Nat.cast_id,show P.filter (fun r => r ∈ (B i).image tag) =
      (B i).image tag by
    ext r
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => image_subset_iff.mpr (hp i h) hx)]
  exact card_image_of_injOn (hi i h)

theorem seed_bins (hR : ∀ x y, R x y → R y x) (hS : Closure k R S)
    (I : Finset ι) (A : ι → Finset α) (P : Finset β) (tag : α → β)
    (hp : ∀ i ∈ I, ∀ x ∈ A i, tag x ∈ P)
    (hi : ∀ i ∈ I, Set.InjOn tag (A i))
    (hd : 0 < d) (hn : 0 < P.card) (hI : I.Nonempty)
    (hk : 2*d*(4*(2*d)*k) ≤ P.card)
    (he : I.card*P.card^2 ≤ d*∑ i ∈ I, edges R (A i)) :
    ∃ J ⊆ I, ∃ (B : ι → Finset α) (G : Finset β),
      (∀ i ∈ J, B i ⊆ A i ∧ Clique S (B i) ∧ P.card ≤ cost (2*d) k * (B i).card) ∧
      I.card ≤ 2*d*J.card ∧ G ⊆ P ∧ P.card ≤ 2*cost (2*d) k * G.card ∧
      ∀ r ∈ G, I.card ≤ 2*d*(2*cost (2*d) k)*hits J B tag r := by
  have hs (i) (h : i ∈ I) : (A i).card ≤ P.card :=
    card_le_card_of_injOn tag (hp i h) (hi i h)
  let J := popular I (fun i => edges R (A i)) d (P.card^2)
  have hj : I.card ≤ 2*d*J.card := many _ _ (by positivity) (fun i h => max_edges R (hs i h)) he
  have hs' : J ⊆ I := filter_subset _ _
  have hc (i) (h : i ∈ J) : ∃ B ⊆ A i, Clique S B ∧ P.card ≤ cost (2*d) k * B.card :=
    seed hR hS (by positivity) hn hk (hs i (hs' h)) (mem_filter.mp h).2
  choose! B hb hb' hl using hc
  have hx := double_count J B P tag (fun i h x hx => hp i (hs' h) x (hb i h hx))
    (fun i h => (hi i (hs' h)).mono (show ↑(B i) ⊆ (A i : Set α) from hb i h))
  have hm : P.card*J.card ≤ cost (2*d) k * ∑ r ∈ P, hits J B tag r := by
    rw [hx,mul_sum]
    apply le_trans _ (sum_le_sum hl)
    simp [mul_comm]
  have hn' : 0 < J.card := Nat.pos_of_mul_pos_left ((card_pos.mpr hI).trans_le hj)
  let G := popular P (hits J B tag) (cost (2*d) k) J.card
  have hu : P.card ≤ 2*cost (2*d) k * G.card :=
    many _ _ hn' (fun _ _ => card_filter_le _ _) hm
  refine ⟨J,hs',B,G,fun i h => ⟨hb i h,hb' i h,hl i h⟩,hj,filter_subset _ _,hu,?_⟩
  intro r h
  rw [mul_assoc (2*d)]
  exact hj.trans (Nat.mul_le_mul_left _ (mem_filter.mp h).2)

end
end Liouville.ClusterPack
