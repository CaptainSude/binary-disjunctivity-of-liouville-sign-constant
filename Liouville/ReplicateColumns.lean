import Liouville.ReplicateCapacity
import Liouville.TowerFans
namespace Liouville.Replicate
open Finset Tower
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
  {P U : Finset ℕ} {C K r : ℕ}
  {R S Dsp : V × ℕ → V × ℕ → Prop}
  {cover : V × ℕ → Finset (V × ℕ)}

def key (D : Network V I G) (cover : V × ℕ → Finset (V × ℕ)) (i : ℕ × I) :=
  (cover (D.src i.2,i.1),D.p i.2,D.q i.2)

def images (A : Part D) (P : Finset ℕ) (cover : V × ℕ → Finset (V × ℕ)) (r : ℕ) (i : I) :=
  (A.verts ×ˢ P).filter fun z =>
    ∃ j ∈ A.links, parallel D i j ∧ D.dst j = z.1 ∧ (D.src j,z.2) ∈ cover (D.src i,r)

def Unique (A : Part D) :=
  ∀ i ∈ A.links, ∀ j ∈ A.links, D.dst i = D.dst j → parallel D i j → i = j

theorem images_bound (hu : U ⊆ P) (hi : Unique A)
    (hh : ∀ x ∈ A.verts, ∀ s ∈ U, (x,s) ∈ cover (x,s)) (r : ℕ) (i : I) :
    (fibre U A.links (key D cover) (key D cover (r,i))).card ≤ (images A P cover r i).card := by
  apply eligible_fibres (fun t => (D.dst t.2,t.1))
  · intro s hs j hj he
    unfold key at he
    simp only [Prod.mk.injEq] at he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(A.endpoints j hj).2,hu hs⟩,j,hj,
      ⟨he.2.1.symm,he.2.2.symm⟩,rfl,he.1 ▸ hh _ (A.endpoints j hj).1 s hs⟩
  intro s _ j hj t _ k hk he hg
  unfold key at he
  simp only [Prod.mk.injEq] at he hg
  exact ⟨hg.2,hi j hj k hk hg.1 he.2⟩

end
end Liouville.Replicate
