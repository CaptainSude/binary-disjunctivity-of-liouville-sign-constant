import Liouville.CoeffCoreLabels
import Liouville.CoeffThin
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
  {L Z : ℕ} {W : Finset (Label V)}

/-- For fixed new label and the two transported prime factors, target
uniqueness recovers the edge, and cancellation recovers the old label. -/
theorem next_card (hu : Replicate.Unique A)
    (hp : ∀ i ∈ A.links, (D.p i).Prime ∧ (D.q i).Prime)
    (hl : ∀ z ∈ W, L ≤ (admissible D A z).card)
    (hb : ∀ z ∈ next A W, 0 < z.2.1 ∧ z.2.1 ≤ Z ∧ 0 < z.2.2 ∧ z.2.2 ≤ Z) :
    L*W.card ≤ (Nat.log 2 Z)^2*(next A W).card := by
  let P (z : Label V) := z.2.1.primeFactors ×ˢ z.2.2.primeFactors
  let f (a : Σ _ : Label V, I) : Σ _ : Label V, ℕ × ℕ :=
    ⟨advance D a.1 a.2,D.p a.2,D.q a.2⟩
  calc
    _ ≤ (W.sigma (admissible D A)).card := by
      rw [card_sigma,mul_comm,← smul_eq_mul]
      exact card_nsmul_le_sum W _ L hl
    _ ≤ ((next A W).sigma P).card := by
      apply card_le_card_of_injOn f
      · rintro ⟨z,i⟩ hi
        obtain ⟨hz,hi⟩ := mem_sigma.mp hi
        have hm : advance D z i ∈ next A W :=
          mem_biUnion.mpr ⟨z,hz,mem_image_of_mem (advance D z) hi⟩
        obtain ⟨h₁,_,h₂,_⟩ := hb _ hm
        obtain ⟨hp,hq⟩ := hp i (mem_filter.mp hi).1
        exact mem_sigma.mpr ⟨hm,mem_product.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,h₁.ne'⟩,
            Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left _ _,h₂.ne'⟩⟩⟩
      rintro ⟨z,i⟩ hi ⟨w,j⟩ hj he
      obtain ⟨hi,hs,_⟩ := mem_filter.mp (mem_sigma.mp hi).2
      obtain ⟨hj,ht,_⟩ := mem_filter.mp (mem_sigma.mp hj).2
      have hx : advance D z i = advance D w j := congrArg Sigma.fst he
      have hy : (D.p i,D.q i) = (D.p j,D.q j) := congrArg (fun x => x.2) he
      simp only [advance,Prod.mk.injEq] at hx hy
      obtain rfl := hu i hi j hj hx.1 hy
      have hzw : z = w := Prod.ext (hs.symm.trans ht) (Prod.ext
        (Nat.mul_right_cancel (hp _ hi).1.pos hx.2.1)
        (Nat.mul_right_cancel (hp _ hi).2.pos hx.2.2))
      rw [hzw]
    _ ≤ _ := by
      rw [card_sigma,mul_comm,← smul_eq_mul]
      apply sum_le_card_nsmul
      intro z hz
      obtain ⟨_,h₁,_,h₂⟩ := hb _ hz
      rw [sq]
      exact (card_product _ _).le.trans (Nat.mul_le_mul (factor_card h₁) (factor_card h₂))

end
end Liouville.Coeff
