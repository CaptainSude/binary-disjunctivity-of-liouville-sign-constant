import Liouville.CoeffReject
import Liouville.CoeffThinCompatible
import Liouville.CoeffCoreApprox
namespace Liouville.Coeff
open Finset Tower Filter Topology
noncomputable section
open scoped Classical
variable {V : Finset ℝ} {Q : Finset ℕ} {Y Z d e j n : ℕ} {p K ε : ℝ}
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {M : Model P Γ}
  {L ε₀ : ℝ} {S : Finset ℝ} {A : Part D} {r : ℝ → ℚ} {E : Finset I}
  {C N : ℕ}

variable {a : ℝ → ℝ} {b k P₀ t : ℕ} {F η : ℝ}

def Pinned (D : Network ℝ I G) (E : Finset I) (b : ℕ) (F : ℝ) (a : ℝ → ℝ) :=
  ∀ i ∈ E, Near b F (a (D.src i)) ∧ Near b F (a (D.dst i))

theorem Mixing.retain (h : Mixing D.vertices Q p Y Z K ε) (H : M.Region D Y Q p L ε₀)
    (hy : 0 < Y) (hs : (A.verts.card:ℝ) ≤ 2*Y) (hk : 0 ≤ K) (he : 0 ≤ ε)
    (sp : Sparse j n C N) (hb : 0 < b)
    (hz : ∀ x ∈ A.verts, (r x).den ≤ Z ∧ |(b:ℝ)*a x-r x| ≤ F)
    (hu : E ⊆ A.links) (hc : Compatible D E r j) :
    ∃ U ⊆ E, (n:ℝ)*((E.card:ℝ)-U.card) ≤ (2*K+n*C*ε)*A.verts.card*(Q.card:ℝ)^2 ∧
      Pinned D U (b*N.factorial) F a := by
  have hv : Coeff.reject D E r N ⊆ E := filter_subset _ _
  refine ⟨E \ Coeff.reject D E r N,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset hv,Nat.cast_sub (card_le_card hv),sub_sub_cancel]
    exact h.reject H hy hs hk he sp (fun x hx => (hz x hx).1) hu hc
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hl : (r (D.src i)).den ≤ N := le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hi,he⟩))
  have hr : (r (D.dst i)).den ≤ N := (hc i hi).1.symm.le.trans hl
  obtain ⟨hx,hy⟩ := A.endpoints _ (hu hi)
  exact ⟨near_factorial hb hl (hz _ hx).2,near_factorial hb hr (hz _ hy).2⟩
end
end Liouville.Coeff
