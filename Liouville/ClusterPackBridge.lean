import Liouville.ClusterPackUnique
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

def allLarge (V : Finset α) (R : α → α → Prop) (u : ℕ) :=
  V.powerset.filter fun A => u ≤ A.card ∧ Clique R A

theorem mem_allLarge {A : Finset α} :
    A ∈ allLarge V R u ↔ A ⊆ V ∧ u ≤ A.card ∧ Clique R A := by
  simp only [allLarge,mem_filter,mem_powerset]

theorem bookkeeping (V : Finset α) (hu : 0 < u) (hk : k ≤ u) (hl : l ≤ u)
    (hN : 2*k*N ≤ u^2)
    (h₁ : Closure k R S) (h₂ : Closure l S T) (h₃ : Closure t T W)
    (hball : ∀ x ∈ V, (ball V T x).card ≤ N) :
    ∃ (Q : Finset (Finset α)) (E : Finset α),
      (∀ A ∈ Q, A ⊆ V ∧ u ≤ A.card ∧ Clique T A) ∧
      mass Q ≤ 3*V.card ∧ Covers (allLarge V R u) Q ∧
      E ⊆ V ∧ u^2*E.card ≤ 4*t*N*V.card ∧
      ∀ x ∉ E, Clique W (through (allLarge V R u) x) := by
  let F := allLarge V R u
  obtain ⟨P,hp,hs,hd⟩ := greedy F (fun A ha => hk.trans (mem_allLarge.mp ha).2.1)
  have hv (A) (ha : A ∈ P) : shell F k A ⊆ V := by
    intro x hx
    obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hx
    exact (mem_allLarge.mp (mem_filter.mp hB).1).1 hx
  have h : Control P (shell F k) T V k u N := by
    refine ⟨hs,?_,hv,?_,hball,fun A ha => (mem_allLarge.mp (hp ha)).2.1,hN,hu⟩
    · intro A ha
      exact reflexive (hp ha) (hk.trans (mem_allLarge.mp (hp ha)).2.1)
    intro A ha
    exact enlarge (fun B hb => (mem_allLarge.mp hb).2.2) h₁ h₂ (hp ha)
      (hl.trans (mem_allLarge.mp (hp ha)).2.1)
  obtain ⟨Q,hQ,hm,hv'⟩ := cover h hd
  refine ⟨Q,bad P (shell F k) t,hv',hm,hQ,?_,h.bad_size t,fun _ hx =>
      unambiguous hd h.prop h₃ hx⟩
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
  obtain ⟨B,_,hx⟩ := mem_biUnion.mp hx
  unfold thin at hx
  split at hx
  · exact hv A hA (mem_inter.mp hx).1
  simp at hx

end
end Liouville.ClusterPack
