import Liouville.RigidCorners

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

theorem Corners.patterns (hc : Corners X Q coord N b p L C R d B) :
    Nonempty (Patterns X R (fun x => L*x) L d B (Closure.rel X Q coord N b p L C) r) := by
  obtain ⟨A,E,h⟩ := pick X Q coord N b p L C
  refine ⟨⟨A,E,fun x y hw => (h x y hw).2,?_,?_⟩⟩
  · intro x a b ha hb hab
    exact hc.triangle _ _ _ _ _ _ (h _ _ ha).1 (h _ _ hb).1 (h _ _ hab).1
  intro i hi j hj hp s ha hb
  exact hc.square i hi j hj hp r s _ _ (h _ _ ha).1 (h _ _ hb).1

theorem realize_rel (A₀ : Schedule X Q J u n m)
    (ht : Tests R (fun x => L*x) L d B Q D bad)
    (hQ : ∀ i ∈ X.A.links, D.q i ∈ Q) (he : X.A.links ⊆ (clean D bad).links)
    (hp : ∀ p ∈ Q, Nat.Prime p) (hu : (2*K+1)*(2*H+1) < u)
    (hb : ∀ v, (bad v).card ≤ K) (geo : Window X.A.verts Q p Y) (bound : C ≤ H*p)
    (hc : Corners X Q coord N b p L C R d B) :
    ∀ r ∈ Q, ∃ F : Fans X r u, ∀ x ∈ X.A.verts,
      Clique (Closure.rel X Q coord N b p L C) (A₀.pool r x) → A₀.pool r x ⊆ F.pool x :=
  realize A₀ ht hQ he hp hu hb (fun _ _ _ _ h => multiplicity geo bound h)
    (fun _ _ => Classical.choice hc.patterns)

end
end Liouville.Tower.Priming
