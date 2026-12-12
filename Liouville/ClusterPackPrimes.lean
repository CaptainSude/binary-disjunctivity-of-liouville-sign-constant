import Liouville.ClusterPackLocation
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {Y d : ℕ} {p : ℝ} {A : Finset ℝ} {L : Finset ℕ}

theorem start_primes {R S : Point → Point → Prop} (h : Window A L p Y)
    (hR : ∀ x y, R x y → R y x) (hS : Closure k R S)
    (hr : ∀ x ∈ A ×ˢ L, ∀ y ∈ A ×ˢ L, R x y → |x.2*x.1-y.2*y.1| ≤ p/10)
    (hd : 0 < d) (hn : 0 < L.card) (hy : 0 < Y)
    (hk : 2*(18*d)*(4*(2*(18*d))*k) ≤ L.card)
    (he : Y*L.card^2 ≤ d*edges R (A ×ˢ L)) :
    ∃ G ⊆ L, L.card ≤ 2*cost (2*(18*d)) k * G.card ∧
      ∀ r ∈ G, ∃ X ⊆ A, Y ≤ 2*(18*d)*(2*cost (2*(18*d)) k)*X.card ∧
        ∀ x ∈ X, ∃ B ⊆ A ×ˢ L, (x,r) ∈ B ∧ Clique S B ∧
          L.card ≤ cost (2*(18*d)) k * B.card := by
  have hh (x) (hx : x ∈ A ×ˢ L) (y) (hy : y ∈ A ×ˢ L) (ht : R x y) :
      |location p x - location p y| ≤ 1/10 := by
    rw [location,location,← sub_div,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive]
    linarith only [hr x hx y hy ht]
  obtain ⟨J,B,G,hj,hb,_,hg,hl,hu⟩ :=
    seeds hR hS (fun _ => h.bounds) hh
      (fun _ hx => (mem_product.mp hx).2)
      (fun _ hx _ hy he hz => h.unique hx hy he (by linarith)) hd hn hy hk he
  refine ⟨G,hg,hl,?_⟩
  intro r hr
  let X := A.filter fun x => ∃ i ∈ J, (x,r) ∈ B i
  refine ⟨X,filter_subset _ _,?_,?_⟩
  · apply (hu r hr).trans
    apply Nat.mul_le_mul_left
    let F := J.filter fun i => r ∈ (B i).image Prod.snd
    have he (i) (hi : i ∈ F) : ∃ x : ℝ, (x,r) ∈ B i := by
      obtain ⟨⟨x,a⟩,hx,ha⟩ := mem_image.mp (mem_filter.mp hi).2
      exact ⟨x,by change a = r at ha; rwa [← ha]⟩
    choose! f hf using he
    have eq : hits J B Prod.snd r = F.card := by
      unfold hits F
      congr 2
      funext i
      congr 2
      exact Subsingleton.elim _ _
    rw [eq]
    apply card_le_card_of_injOn f
    · intro i hi
      have hj := (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨(mem_product.mp ((hb i hj).1 (hf i hi))).1,i,hj,hf i hi⟩
    intro i hi j hj' hij
    by_contra hne
    have hx := hf i hi
    change f i = f j at hij
    rw [hij] at hx
    exact disjoint_left.mp (hj (mem_filter.mp hi).1 (mem_filter.mp hj').1 hne) hx (hf j hj')
  intro x hx
  obtain ⟨_,i,hi,hx⟩ := mem_filter.mp hx
  exact ⟨B i,(hb i hi).1,hx,(hb i hi).2⟩

end
end Liouville.ClusterPack
