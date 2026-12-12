import Liouville.CoeffCoreLabels
import Liouville.CoeffThin
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}

theorem exclude {P : Finset ℕ} (hs : SrcUnique A)
    (hp : ∀ i ∈ A.links, D.p i ∈ P ∧ D.q i ∈ P) (x : V) (U : Finset ℕ) :
    (A.links.filter fun e => D.src e = x).card ≤
      (A.links.filter fun e => D.src e = x ∧ D.p e ∉ U ∧ D.q e ∉ U).card +
        2*U.card*P.card := by
  let S := A.links.filter fun e => D.src e = x
  let T := A.links.filter fun e => D.src e = x ∧ D.p e ∉ U ∧ D.q e ∉ U
  have hsub : T ⊆ S := by
    intro i hi
    obtain ⟨h,h',_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,h'⟩
  have hn : (S \ T).card ≤ ((U ×ˢ P) ∪ (P ×ˢ U)).card := by
    apply card_le_card_of_injOn (fun i => (D.p i,D.q i))
    · intro i hi
      obtain ⟨hm,ht⟩ := mem_sdiff.mp hi
      obtain ⟨ha,hx⟩ := mem_filter.mp hm
      obtain ⟨hp,hq⟩ := hp i ha
      apply mem_union.mpr
      by_cases h : D.p i ∈ U
      · exact Or.inl (mem_product.mpr ⟨h,hq⟩)
      have h' : D.q i ∈ U := by
        by_contra h'
        exact ht (mem_filter.mpr ⟨ha,hx,h,h'⟩)
      exact Or.inr (mem_product.mpr ⟨hp,h'⟩)
    intro i hi j hj he
    obtain ⟨hi,hx⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    obtain ⟨hj,hy⟩ := mem_filter.mp (mem_sdiff.mp hj).1
    exact hs i hi j hj (hx.trans hy.symm) (Prod.mk.inj he)
  have hc := hn.trans (card_union_le _ _)
  rw [card_product,card_product,Nat.mul_comm P.card] at hc
  change S.card ≤ T.card + _
  rw [← card_sdiff_add_card_eq_card hsub,add_comm _ T.card]
  apply Nat.add_le_add_left
  exact hc.trans_eq (by ring)

theorem admissible_card {P : Finset ℕ} (hs : SrcUnique A)
    (hp : ∀ i ∈ A.links, D.p i ∈ P ∧ D.q i ∈ P)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : Label V) (hz : z.2.1*z.2.2 ≠ 0) :
    (A.links.filter fun i => D.src i = z.1).card ≤
      (admissible D A z).card + 2*Nat.log 2 (z.2.1*z.2.2)*P.card := by
  let d := z.2.1*z.2.2
  let U := P.filter fun p => ¬ p.Coprime d
  have hc : U.card ≤ Nat.log 2 d := bad_card hP (Nat.pos_of_ne_zero hz) le_rfl
  apply (exclude hs hp z.1 U).trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
  apply card_le_card
  intro i hi
  obtain ⟨hi,he,ha,hb⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,he,?_,?_⟩
  · by_contra h
    exact ha (mem_filter.mpr ⟨(hp i hi).1,h⟩)
  by_contra h
  exact hb (mem_filter.mpr ⟨(hp i hi).2,h⟩)

variable [Group G]

theorem src_both (ho : Ordered A) (hu : Unique A) (hs : SrcUnique A) :
    SrcUnique (both A) := by
  rintro ⟨i,b⟩ hi ⟨j,c⟩ hj hd he
  have eq : b = c := same_tag ho hi hj he
  subst c
  refine Prod.ext ?_ rfl
  cases b
  · exact hs i (mem_both.mp hi) j (mem_both.mp hj) hd he
  exact hu i (mem_both.mp hi) j (mem_both.mp hj) hd he.symm

end
end Liouville.Coeff
