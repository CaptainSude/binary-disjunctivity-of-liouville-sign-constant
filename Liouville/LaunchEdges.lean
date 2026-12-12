import Liouville.LaunchStage
import Liouville.LaunchCount
import Liouville.LaunchBins

namespace Liouville.Launch
open Finset Sliding Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
    {M : Model P Γ} {X H q d k : ℕ} {S Q : Finset ℕ} {p η ε α : ℝ}
    {L : Finset (Test d)}

/-- Off the exceptional bins, the local sieve supplies a legal link in
every set of k+1 hits. Prime labels within each bin are distinct. -/
theorem plentiful {W : Set (Phase G)} {N : ℕ} {E : Finset Pair} {r : ℕ} {w : ℕ → Phase G}
    (hs : Spaced X H S) (hb : band p Q) (hu : 10 ≤ (H:ℝ)/p)
    (hy : 10 ≤ size X H) (hN : N ≤ span H p) (ha : 0 < α) (hk : 0 < k)
    (hn : 2*(k:ℝ) ≤ α/1000*Q.card) (he : α*size X H*Q.card ≤ (E.card:ℝ))
    (hE : E ⊆ S ×ˢ Q) (hw : ∀ x ∈ S, w x ∈ W)
    (hh : ∀ a ∈ E, hit H q sign η w a r) (ho : Outside L X H p α)
    (hl : SieveAt M W q η ε k N L) :
    fraction α k*height X H*((Q.card:ℝ)^2) ≤ (links M ε H p w S Q).card := by
  let B := (E.image (index H p)).filter fun j =>
    ∃ T ∈ L, mismatch T sign (origin H p j) (span H p)
  have hB : (B.card:ℝ) ≤ α/4*size X H := by
    apply ho B hu
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
    obtain ⟨h₃,h₄,_⟩ := bounds hs hb hu hy (hE ha)
    exact ⟨h₃,h₄,h₂⟩
  have hf (a) (ha : a ∈ E) : (index H p a:ℝ) ≤ 200*size X H :=
    (bounds hs hb hu hy (hE ha)).2.2
  have hc (j) : (E.filter fun a => index H p a = j).card ≤ Q.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro a h
      exact (mem_product.mp (hE (mem_filter.mp h).1)).2
    intro a ha b hb' he
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb'
    exact unique hs hb hu (hE ha) (hE hb') (ha'.trans hb''.symm) he
  have hfrac : fraction α k * height X H ≤
      (α/1000)^2/(16*(k:ℝ))^2 * size X H := by
    apply (mul_le_mul_of_nonneg_left (height_scale hy).2
      (by unfold fraction; positivity : 0 ≤ fraction α k)).trans
    unfold fraction
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)).trans
  apply count hy ha hk hn he hf hc hB
  intro j hj t ht ht'
  have hs' (a) (ha : a ∈ t) : a ∈ E ∧ index H p a = j := mem_filter.mp (ht ha)
  have hm (a) (ha : a ∈ t) : a ∈ S ×ˢ Q := hE (hs' a ha).1
  have hp (a) (ha : a ∈ t) :
      p ≤ a.2 ∧ (a.2:ℝ) < 2*p ∧ index H p a = j ∧
        w a.1 ∈ W ∧ hit H q sign η w a r := by
    obtain ⟨hx,hq⟩ := mem_product.mp (hm a ha)
    obtain ⟨_,h₁,h₂⟩ := (hb.2.2 _).mp hq
    exact ⟨h₁,h₂,(hs' a ha).2,hw _ hx,hh a (hs' a ha).1⟩
  have hu' (a) (ha : a ∈ t) (b) (hb' : b ∈ t) (he : a.2 = b.2) : a = b :=
    unique hs hb hu (hm a ha) (hm b hb') ((hs' a ha).2.trans (hs' b hb').2.symm) he
  rcases hl H p hb.1 hu hN w j r t ht' hp hu' with ⟨a,ha,b,hb',hne,hlegal⟩ | hbad
  · exact ⟨a,ha,b,hb',hne,mem_filter.mpr ⟨mem_product.mpr ⟨hm a ha,hm b hb'⟩,hlegal⟩⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < t.card by omega)
  exact (hj (mem_filter.mpr ⟨mem_image.mpr ⟨a,hs' a ha⟩,hbad⟩)).elim

end
end Liouville.Launch
