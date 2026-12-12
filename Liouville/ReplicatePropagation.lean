import Liouville.ReplicateList
namespace Liouville.Replicate
open Finset
noncomputable section
open scoped Classical
variable {α β ι κ : Type} {R S : α → α → Prop} {A : Finset α} {K : ℕ}

variable {E : Finset ι} {V : Finset α} {P U : Finset β} {C M n : ℕ} {J : Finset κ}
  {B : κ → β → ι → Finset (α × β)} {R₀ S₀ D : κ → α × β → α × β → Prop}
  {dst : ι → α}

variable {σ : Type} {keys : κ → Finset σ} {f : κ → β × ι → σ} {cap : κ → σ → ℕ}

def cost (U : Finset β) (J : Finset κ) (V : Finset α) (P : Finset β)
    (M C K n : ℕ) (keys : κ → Finset σ) (cap : κ → σ → ℕ) (bad : β → Finset ι) :=
  M^2*((∑ j ∈ J, ∑ a ∈ keys j, cap j a) + n*(∑ r ∈ U, (bad r).card)) +
  n*U.card*listCost J V P M C K

theorem propagate (hU : U.Nonempty) (hM : 2*K ≤ M)
    (rev : ι → ι) (bad : β → Finset ι)
    (he : ∀ e ∈ E, rev e ∈ E) (hi : ∀ e ∈ E, rev (rev e) = e)
    (hc : ∀ j ∈ J, Close K (R₀ j) (S₀ j))
    (hF : ∀ r ∈ U, ∀ j ∈ J, ∃ F : Frame E V P r (B j r) (R₀ j) (D j) C K, F.dst = dst)
    (hf : ∀ j ∈ J, ∀ r ∈ U, ∀ e ∈ E, f j (r,e) ∈ keys j)
    (hs : ∀ j ∈ J, ∀ r ∈ U, ∀ e ∈ E, (fibre U E (f j) (f j (r,e))).card ≤ (B j r e).card) :
    ∃ r ∈ U, ∃ Q ⊆ E, (∀ e ∈ Q, rev e ∈ Q) ∧ (∀ e ∈ Q, e ∉ bad r) ∧
      n*M^2*U.card*(E \ Q).card ≤ 2*cost U J V P M C K n keys cap bad ∧
      ∀ j ∈ J, ∀ e ∈ Q, cap j (f j (r,e)) ≤ n*(B j r e).card ∧
        (M ≤ (B j r e).card → Frame.Copies (dst e,r) (B j r e) (S₀ j)) := by
  let Z := uncovered J E B f cap n
  let W := missing J E dst B S₀ M
  let A (r : β) := Z r ∪ bad r ∪ W r
  have hz : n*(∑ r ∈ U, (Z r).card) ≤ ∑ j ∈ J, ∑ a ∈ keys j, cap j a :=
    uncovered_bound hf hs
  have hw : (∑ r ∈ U, (W r).card)*M^2 ≤ U.card * listCost J V P M C K := by
    rw [sum_mul,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun r hr => missing_bound hM hc (hF _ hr)
  have htotal : n*M^2*(∑ r ∈ U, (A r).card) ≤ cost U J V P M C K n keys cap bad := by
    apply (Nat.mul_le_mul_left _ (sum_le_sum (s:=U) fun r _ =>
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))).trans
    rw [sum_add_distrib,sum_add_distrib,cost]
    nlinarith only [Nat.mul_le_mul_left (M^2) hz,Nat.mul_le_mul_left n hw]
  obtain ⟨r,hr,ha⟩ := choose_budget U hU A _ _ htotal
  obtain ⟨Q,hq,hh,hn,hy⟩ := both_directions E (A r) rev he hi
  refine ⟨r,hr,Q,hq,hy,fun e h => fun hbad =>
    hn e h (mem_union_left _ (mem_union_right _ hbad)),?_,?_⟩
  · apply (Nat.mul_le_mul_left _ hh).trans
    nlinarith only [ha]
  intro j hj e h
  constructor
  · exact le_of_not_gt (fun hlt => hn e h (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hq h,j,hj,hlt⟩))))
  intro hm
  by_contra hc'
  exact hn _ h (mem_union_right _ (mem_filter.mpr ⟨hq h,j,hj,hm,hc'⟩))

end
end Liouville.Replicate
