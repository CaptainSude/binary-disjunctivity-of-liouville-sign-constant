import Liouville.ReplicatePairs
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {V : Finset α} {P : Finset β} {r : β} {C : ℕ}
  {B : ι → Finset (α × β)} {R₀ S₀ D : α × β → α × β → Prop}

namespace Frame
variable (F : Frame E V P r B R₀ D C K)

def failed (M : ℕ) :=
  E.filter fun e => M < 4*F.row e ∨ M^2 < 8*losses R₀ (B e)

theorem failed_budget (M : ℕ) :
    (F.failed M).card * M^2 ≤
      4*M*(C*K*V.card*P.card^2) + 8*(C^2*K*V.card*P.card^3) := by
  let cost (e : ι) := 4*M*F.row e + 8*losses R₀ (B e)
  trans ∑ e ∈ E, cost e
  · apply charge _ (filter_subset _ _)
    intro e he
    unfold cost
    rcases (mem_filter.mp he).2 with h|h
    · apply le_add_right
      nlinarith only [Nat.mul_le_mul_left M h.le]
    exact Nat.le_add_left_of_le h.le
  simp only [cost,sum_add_distrib,← mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ F.row_total) (Nat.mul_le_mul_left _ F.pair_total)

def Copies (x : α × β) (B : Finset (α × β)) (S : α × β → α × β → Prop) :=
  ∃ T ⊆ B, x ∈ T ∧ B.card ≤ 2*T.card ∧ ∀ y ∈ T, ∀ z ∈ T, S y z

theorem survives {M : ℕ} (hM : 2*K ≤ M) (hc : Close K R₀ S₀)
    {e : ι} (he : e ∈ E) (hn : e ∉ F.failed M) (hb : M ≤ (B e).card) :
    Copies (F.dst e,r) (B e) S₀ := by
  have h := mt (fun h => mem_filter.mpr ⟨he,h⟩) hn
  have h₁ := le_of_not_gt (not_or.mp h).1
  have h₂ := le_of_not_gt (not_or.mp h).2
  exact prune (F.root e he) (hM.trans hb) hc (h₁.trans hb)
    (h₂.trans (Nat.pow_le_pow_left hb 2))

end Frame

end
end Liouville.Replicate
