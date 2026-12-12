import Liouville.CoeffSparse
namespace Liouville.Coeff
open Finset Tower Filter Topology
noncomputable section
open scoped Classical
variable {V : Finset ℝ} {Q : Finset ℕ} {Y Z d e j n : ℕ} {p K ε : ℝ}
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {M : Model P Γ}
  {L ε₀ : ℝ} {S : Finset ℝ} {A : Part D} {r : ℝ → ℚ} {E : Finset I}
  {C N : ℕ}

def reject (D : Network ℝ I G) (E : Finset I) (r : ℝ → ℚ) (N : ℕ) :=
  E.filter fun i => N < (r (D.src i)).den

theorem Mixing.reject (h : Mixing D.vertices Q p Y Z K ε) (H : M.Region D Y Q p L ε₀)
    (hy : 0 < Y) (hs : (A.verts.card:ℝ) ≤ 2*Y) (hk : 0 ≤ K) (he : 0 ≤ ε)
    (sp : Sparse j n C N) (hz : ∀ x ∈ A.verts, (r x).den ≤ Z)
    (hu : E ⊆ A.links) (hc : Compatible D E r j) :
    n*((Coeff.reject D E r N).card:ℝ) ≤ (2*K+n*C*ε)*A.verts.card*(Q.card:ℝ)^2 := by
  let U := Coeff.reject D E r N
  let T := range (Z+1)
  have h₁ : ∀ x ∈ A.verts, (r x).den ∈ T :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hz x hx))
  have h₂ : ∀ i ∈ U, (r (D.src i)).den ∈ T :=
    fun i hi => h₁ _ (A.endpoints i (hu (mem_filter.mp hi).1)).1
  change (n:ℝ)*U.card ≤ _
  rw [card_eq_sum_card_fiberwise h₂, card_eq_sum_card_fiberwise h₁,
    Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro d hd
  change (n:ℝ)*(fibre D U r d).card ≤ (2*K+n*C*ε)*(cell A.verts r d).card*(Q.card:ℝ)^2
  by_cases hN : N < d
  · obtain ⟨e,hne,hdiv,hb,hr⟩ := sp d hN
    have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
    have hv : cell A.verts r d ⊆ A.verts := filter_subset _ _
    have hU : U ⊆ E := filter_subset _ _
    have hE := count_fibre H (hU.trans hu) (fun i hi => hc i (hU hi)) hdiv
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hE) (Nat.cast_nonneg n)).trans ?_
    exact h.thin (hv.trans A.vsub) hy ((Nat.cast_le.mpr (card_le_card hv)).trans hs)
      hk he ((Nat.le_of_dvd (by omega : 0 < d) hdiv).trans hd') _ hb hr
  have hf : fibre D U r d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    exact hN (hd ▸ (mem_filter.mp hi).2 : N < d)
  rw [hf,card_empty,Nat.cast_zero,mul_zero]
  positivity
end
end Liouville.Coeff
