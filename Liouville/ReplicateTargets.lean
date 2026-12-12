import Liouville.ReplicateUniqueness
namespace Liouville.Replicate
open Finset Tower
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
  {P U : Finset ℕ} {C K r : ℕ}
  {R S Dsp : V × ℕ → V × ℕ → Prop}
  {cover : V × ℕ → Finset (V × ℕ)}

/-- A pair of strong edges carrying a source relation to two targets, with
the first prime label specified. -/
def rectangle (A : Part D) (R : V × ℕ → V × ℕ → Prop)
    (z w : V × ℕ) (p : ℕ) :=
  ∃ i ∈ A.links, ∃ j ∈ A.links, D.p i = p ∧ parallel D i j ∧
    D.dst i = z.1 ∧ D.dst j = w.1 ∧ R (D.src i,z.2) (D.src j,w.2)

def labels (A : Part D) (P : Finset ℕ) (R : V × ℕ → V × ℕ → Prop) (z w : V × ℕ) :=
  P.filter fun p => z ∈ A.verts ×ˢ P ∧ w ∈ A.verts ×ˢ P ∧ rectangle A R z w p

theorem weigh_images
    (hp : ∀ i ∈ A.links, D.p i ∈ P ∧ D.q i ∈ P)
    (hcl : ∀ x ∈ A.verts, ∀ z ∈ cover (x,r), ∀ w ∈ cover (x,r), R z w)
    {e : I} (he : e ∈ A.links) {z w}
    (hz : z ∈ images A P cover r e) (hw : w ∈ images A P cover r e) :
    D.p e ∈ labels A P R z w := by
  obtain ⟨hz',i,hi,h₁,h₂,h₃⟩ := mem_filter.mp hz
  obtain ⟨hw',j,hj,h₄,h₅,h₆⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨(hp e he).1,hz',hw',i,hi,j,hj,h₁.1.symm,
    ⟨h₁.1.symm.trans h₄.1,h₁.2.symm.trans h₄.2⟩,h₂,h₅,
    hcl _ (A.endpoints e he).1 _ h₃ _ h₆⟩

theorem make_frame (hu : Unique A) (hr : r ∈ P)
    (hp : ∀ i ∈ A.links, D.p i ∈ P ∧ D.q i ∈ P)
    (hroot : ∀ x ∈ A.verts, (x,r) ∈ cover (x,r))
    (hcl : ∀ x ∈ A.verts, ∀ z ∈ cover (x,r), ∀ w ∈ cover (x,r), R z w)
    (hsep : ∀ y ∈ A.verts, ∀ a ∈ P, ∀ b ∈ P,
      (A.verts.filter fun z => Dsp (y,a) (z,b)).card ≤ C)
    (hclose : ∀ z ∈ A.verts ×ˢ P, ∀ w ∈ A.verts ×ˢ P, ∀ p ∈ P,
      rectangle A R z w p → Dsp z w)
    (hrect : ∀ z ∈ A.verts ×ˢ P, ∀ w ∈ A.verts ×ˢ P, ∀ L ⊆ P, K < L.card →
      (∀ p ∈ L, rectangle A R z w p) → S z w) :
    ∃ F : Frame A.links A.verts P r (images A P cover r) S Dsp C K, F.dst = D.dst := by
  refine ⟨⟨D.dst,D.p,D.q,hr,fun i hi => (A.endpoints i hi).2,
    fun i hi => (hp i hi).2,fun i hi j hj hd h₁ h₂ => hu i hi j hj hd ⟨h₁,h₂⟩,
    labels A P R,?_,hsep,?_,fun _ _ => filter_subset _ _,?_,
    fun _ he _ hz _ hw => weigh_images hp hcl he hz hw⟩, rfl⟩
  · intro z w h
    by_contra! hmany
    obtain ⟨p,hp'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hmany)
    obtain ⟨_,hz,hw,_⟩ := mem_filter.mp hp'
    exact h (hrect z hz w hw _ (filter_subset _ _) hmany
      fun _ hq => (mem_filter.mp hq).2.2.2)
  · intro e he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(A.endpoints e he).2,hr⟩,e,he,⟨rfl,rfl⟩,
      rfl,hroot _ (A.endpoints e he).1⟩
  intro e he z hz w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp (weigh_images hp hcl he hz hw)
  exact hclose z h₂ w h₃ _ h₁ h₄

end
end Liouville.Replicate
