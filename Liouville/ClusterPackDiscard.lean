import Liouville.ClusterPackPrimes
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {Pr G : Finset ℕ} {a b Y : ℕ}

/-- Removing a small total set of exceptional pairs costs at most half the
roots and at most half of the guaranteed count on each retained root. -/
theorem discard (E : Finset (α × ℕ)) (f : ℕ → α → Prop)
    (hy : 0 < Y) (hg : G ⊆ Pr) (ha : Pr.card ≤ a * G.card)
    (hs : ∀ r ∈ G, ∃ H ⊆ V, Y ≤ b * H.card ∧ ∀ x ∈ H, f r x)
    (he : E.card * (4*a*b) ≤ Pr.card * Y) :
    ∃ U ⊆ Pr, Pr.card ≤ 2*a*U.card ∧
      ∀ r ∈ U, Y ≤ 2*b*(V.filter fun x => (x,r) ∉ E ∧ f r x).card := by
  let z := fun r => (E.filter fun x => x.2 = r).card
  let D := G.filter fun r => Y ≤ 2*b*z r
  have hm : D.card*Y ≤ 2*b*E.card := by
    have h₁ : ∑ r ∈ D, z r ≤ E.card :=
      (sum_card_fiberwise_eq_card_filter E D Prod.snd).trans_le (card_filter_le _ _)
    have h₂ (r) (hr : r ∈ D) : Y ≤ 2*b*z r := (mem_filter.mp hr).2
    have h₃ := Nat.mul_le_mul_left (2*b) h₁
    rw [mul_sum] at h₃
    simpa using (sum_le_sum h₂).trans h₃
  have hd : D ⊆ G := filter_subset _ _
  refine ⟨G \ D,sdiff_subset.trans hg,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hy
    have hc := card_sdiff_add_card_eq_card hd
    linarith only [he,Nat.mul_le_mul_left (2*a) hm,
      Nat.mul_le_mul_right Y ha,congrArg (fun q => a*q*Y) hc]
  intro r hr
  obtain ⟨hr,hh⟩ := mem_sdiff.mp hr
  have hz : 2*b*z r < Y := lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨hr,h⟩))
  obtain ⟨H,hh,hb,hf⟩ := hs r hr
  let F := H.filter fun x => (x,r) ∈ E
  have hF : F.card ≤ z r := by
    apply card_le_card_of_injOn (fun x => (x,r))
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
    intro x _ y _ he
    exact (Prod.mk.inj he).1
  have hsub : H \ F ⊆ V.filter fun x => (x,r) ∉ E ∧ f r x := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hh hx,fun h => he (mem_filter.mpr ⟨hx,h⟩),hf _ hx⟩
  have hc := card_sdiff_add_card_eq_card (show F ⊆ H from filter_subset _ _)
  apply le_trans _ (Nat.mul_le_mul_left (2*b) (card_le_card hsub))
  linarith only [hb,hz,Nat.mul_le_mul_left (2*b) hF,congrArg (fun q => b*q) hc]

end
end Liouville.ClusterPack
