import Liouville.ReplicateBudget
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {V : Finset α} {P U : Finset β} {C M n : ℕ} {J : Finset κ}
  {B : κ → β → ι → Finset (α × β)} {R₀ S₀ D : κ → α × β → α × β → Prop}
  {dst : ι → α}


def listCost (J : Finset κ) (V : Finset α) (P : Finset β) (M C K : ℕ) :=
  J.card*(4*M*(C*K*V.card*P.card^2) + 8*(C^2*K*V.card*P.card^3))

def missing (J : Finset κ) (E : Finset ι) (dst : ι → α)
    (B : κ → β → ι → Finset (α × β)) (S : κ → α × β → α × β → Prop) (M : ℕ) (r : β) :=
  E.filter fun e => ∃ j ∈ J, M ≤ (B j r e).card ∧ ¬ Frame.Copies (dst e,r) (B j r e) (S j)

theorem missing_bound {r : β} (hM : 2*K ≤ M)
    (hc : ∀ j ∈ J, Close K (R₀ j) (S₀ j))
    (hf : ∀ j ∈ J, ∃ F : Frame E V P r (B j r) (R₀ j) (D j) C K, F.dst = dst) :
    (missing J E dst B S₀ M r).card * M^2 ≤ listCost J V P M C K := by
  let bad (j : κ) := E.filter fun e => M ≤ (B j r e).card ∧
    ¬ Frame.Copies (dst e,r) (B j r e) (S₀ j)
  have ht : missing J E dst B S₀ M r ⊆ J.biUnion bad := by
    intro e he
    obtain ⟨h₁,j,hj,h₂⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨h₁,h₂⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card ht).trans card_biUnion_le)).trans
  unfold listCost
  rw [sum_mul,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro j hj
  obtain ⟨F,hd⟩ := hf j hj
  apply le_trans _ (F.failed_budget M)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro e he
  obtain ⟨hh,hb,hn⟩ := mem_filter.mp he
  by_contra hx
  rw [← hd] at hn
  exact hn (F.survives hM (hc j hj) hh hx hb)

variable {σ : Type} {keys : κ → Finset σ} {f : κ → β × ι → σ} {cap : κ → σ → ℕ}

def uncovered (J : Finset κ) (E : Finset ι)
    (B : κ → β → ι → Finset (α × β)) (f : κ → β × ι → σ)
    (cap : κ → σ → ℕ) (n : ℕ) (r : β) :=
  E.filter fun e => ∃ j ∈ J, n*(B j r e).card < cap j (f j (r,e))

theorem uncovered_bound
    (hf : ∀ j ∈ J, ∀ r ∈ U, ∀ e ∈ E, f j (r,e) ∈ keys j)
    (hi : ∀ j ∈ J, ∀ r ∈ U, ∀ e ∈ E, (fibre U E (f j) (f j (r,e))).card ≤ (B j r e).card) :
    n*(∑ r ∈ U, (uncovered J E B f cap n r).card) ≤ ∑ j ∈ J, ∑ a ∈ keys j, cap j a := by
  let bad (j : κ) := sparse U E (f j) (cap j) n
  have ht (r : β) (hr : r ∈ U) : uncovered J E B f cap n r ⊆ J.biUnion (fun j => bad j r) := by
    intro e he
    obtain ⟨h₁,j,hj,h₂⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨h₁,lt_of_le_of_lt (Nat.mul_le_mul_left _ (hi _ hj _ hr _ h₁)) h₂⟩⟩
  apply (Nat.mul_le_mul_left n (sum_le_sum (fun r hr =>
    (card_le_card (ht r hr)).trans card_biUnion_le))).trans
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun j hj => sparse_budget _ _ _ (hf j hj))

end
end Liouville.Replicate
