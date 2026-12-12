import Liouville.ClusterPackSchedule
import Liouville.ReplicateLaws
namespace Liouville.Tower
open Finset ClusterPack
open scoped Classical
noncomputable section

variable {V G I : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network V I G} {X : State D P Γ} {Pr : Finset ℕ}
  {J u n m k d Y C K : ℕ} {p : ℝ}

def Part.incident (B : Part D) (x y : V × ℕ) :=
  ∃ i ∈ B.links, ((D.src i,D.p i) = x ∧ (D.dst i,D.q i) = y) ∨
    ((D.src i,D.p i) = y ∧ (D.dst i,D.q i) = x)

omit [Group G] in
theorem Part.symm (B : Part D) (x y : V × ℕ) (h : B.incident x y) :
    B.incident y x := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,h.symm⟩

namespace Schedule
variable {A : Schedule X Pr J u n m}

theorem Laws.links_le_edges (H : A.Laws C K) {R : V × ℕ → V × ℕ → Prop}
    (hr : ∀ i ∈ X.A.links, R (D.src i,D.p i) (D.dst i,D.q i)) :
    X.A.links.card ≤ edges R (X.A.verts ×ˢ Pr) := by
  let f := fun i => (D.dst i,D.q i)
  have hm : Set.MapsTo f X.A.links (X.A.verts ×ˢ Pr : Finset _) := by
    intro i hi
    exact mem_product.mpr ⟨(X.A.endpoints _ hi).2,(H.mem i hi).2⟩
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro y _
  apply card_le_card_of_injOn (fun i => (D.src i,D.p i))
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(X.A.endpoints _ hi).1,(H.mem i hi).1⟩,?_⟩
    rw [← he]
    exact hr i hi
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hs,hp⟩ := Prod.mk.inj he
  exact H.src i hi j hj hs ⟨hp,congrArg Prod.snd (hi'.trans hj'.symm)⟩

theorem Laws.incident_edges (H : A.Laws C K) :
    X.A.links.card ≤ edges X.A.incident (X.A.verts ×ˢ Pr) :=
  H.links_le_edges (fun i hi => ⟨i,hi,.inl ⟨rfl,rfl⟩⟩)

section
variable {D' : Network ℝ I G} {X' : State D' P Γ}
  (A' : Schedule X' Pr J u n m) (H : A'.Laws C K)

include H in
theorem start_links (E : Finset Point) (h : Window X'.A.verts Pr p Y)
    (hS : Closure k X'.A.incident (A'.R 0))
    (hr : ∀ i ∈ X'.A.links, |D'.p i*D'.src i - D'.q i*D'.dst i| ≤ p/10)
    (hd : 0 < d) (hn : 0 < Pr.card) (hy : 0 < Y)
    (hk : 2*(18*d)*(4*(2*(18*d))*k) ≤ Pr.card)
    (he : Y*Pr.card^2 ≤ d*X'.A.links.card)
    (hθ : cost (2*(18*d)) k * A'.θ 0 ≤ Pr.card)
    (hexc : E.card * (4*rootCost d k*vertexCost d k) ≤ Pr.card * Y)
    {β : ℝ} (hβ : β*(6*(vertexCost d k:ℝ)) ≤ 1) :
    ∃ U ⊆ Pr, Pr.card ≤ 2*rootCost d k*U.card ∧
      ∀ r ∈ U, β*X'.A.verts.card ≤ ((A'.starts E r).card:ℝ) := by
  apply A'.start_density E h X'.A.symm hS _ hd hn hy hk
    (he.trans (Nat.mul_le_mul_left d H.incident_edges)) hθ hexc hβ
  rintro x _ y _ ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hr i hi
  rw [abs_sub_comm]
  exact hr i hi
end

end Schedule
end
end Liouville.Tower
