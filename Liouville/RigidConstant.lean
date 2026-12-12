import Liouville.RigidWindow

namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {m z : ℕ}
  {a A B d : ℕ} {L x : ℝ} {g U : ℝ → G}
  {R : Layer Γ m z} {p : ℝ[X]} {F : ℝ → ℝ}

def Layer.Control (R : Layer Γ m z) (d a B : ℕ) (x L : ℝ) (U : ℝ → G) :=
  R.Horizontal d U ∧
  (∀ j, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, R.ver (U t) j = p.eval t) ∧
  ∀ t : ℝ, (a:ℝ)*t ∈ window x L →
    (∀ i, |R.hor (U t) i| ≤ B) ∧ (∀ j, |R.ver (U t) j| ≤ B)

theorem Layer.Control.small (ha : 0 < a) (hl : 0 < L)
    (h : R.Control d a B x L U) : R.Small d a B (L*x) L U :=
  ⟨fun i => Short.of_window ha hl (h.1 i) (fun t ht => (h.2.2 t ht).1 i),
   fun j => Short.of_window ha hl (h.2.1 j) (fun t ht => (h.2.2 t ht).2 j)⟩

theorem constant_of_rigid {Y : ℝ → G} (hr : Rigid Γ Y U)
    (hi : ∀ n : ℤ, (Y n)⁻¹*U n*Y n ∈ Γ) :
    ∃ z ∈ Γ, z ∈ Subgroup.center G ∧ ∀ t, U t = z := by
  obtain ⟨z,hz,hc,he⟩ := hr (by intro n; rw [one_mul]; exact hi n)
  refine ⟨z,hz,hc,fun t => ?_⟩
  have hh : (Y t)⁻¹*U t*Y t = z := he t
  calc
    U t = Y t * ((Y t)⁻¹*U t*Y t) * (Y t)⁻¹ := by group
    _ = z := by rw [hh,Subgroup.mem_center_iff.mp hc]; group

theorem Layer.uniqueness (Q : Finset ℕ) (hs : Room A B d L) (hl : 0 < L)
    (hg : R.Horizontal d g) (hx : R.Aperiodic g d B x L) :
    ∃ D ⊆ Q, D.card ≤ (2*B+1)^m*z ∧
      ∀ a : ℕ, 0 < a → a ≤ A → (∀ p : ℕ, p.Prime → p ∣ a → p ∈ Q) →
      (∀ p ∈ D, ¬ p ∣ a) → ∀ U, R.Control d a B x L U →
      ∀ η ∈ lattice Γ 1, (∀ n : ℤ, ((g*η) (a*n))⁻¹ * U n * (g*η) (a*n) ∈ Γ) →
      ∃ u ∈ Γ, u ∈ Subgroup.center G ∧ ∀ t, U t = u := by
  obtain ⟨D,hd,hc,h⟩ := R.adjusted Q hs hg (hx.excludes hl hg)
  refine ⟨D,hd,hc,fun a ha ht hp hn U hu η hη hi => ?_⟩
  exact constant_of_rigid (h a ha ht hp hn U (hu.small ha hl) η hη) hi

end
end Liouville.Tower.Priming
