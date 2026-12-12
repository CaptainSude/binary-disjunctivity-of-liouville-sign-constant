import Liouville.RigidMultiplicity

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

def Trajectory (X : State D P Γ) (Q : Finset ℕ) (coord : G → Fin k → ℝ) (N : ℕ)
    (b p L C : ℝ) (a e : Point) (f : ℝ → G) :=
  a ∈ X.A.verts ×ˢ Q ∧ e ∈ X.A.verts ×ˢ Q ∧ Closure.near C a e ∧
    Closure.Arrow X coord N b p L a e f

structure Corners (X : State D P Γ) (Q : Finset ℕ) (coord : G → Fin k → ℝ) (N : ℕ)
    (b p L C : ℝ) (R : Layer Γ h z) (d B : ℕ) : Prop where
  triangle : ∀ a e f : Point, ∀ A E F,
    Trajectory X Q coord N b p L C a e A →
    Trajectory X Q coord N b p L C a f E →
    Trajectory X Q coord N b p L C e f F →
    R.Small d (e.2*f.2) B (L*a.1) L
      (scale f.2 A * scale a.2 F * (scale e.2 E)⁻¹)
  square : ∀ i ∈ X.A.links, ∀ j ∈ X.A.links, parallel D i j → ∀ r s : ℕ,
    ∀ A E, Trajectory X Q coord N b p L C (D.src i,r) (D.src j,s) A →
    Trajectory X Q coord N b p L C (D.dst i,r) (D.dst j,s) E →
    R.Small d (s*D.q i) B (L*D.src i) L
      (scale (D.q i) A * scale r (D.left j) * (scale (D.p i) E)⁻¹ * (scale s (D.left i))⁻¹)

theorem pick (X : State D P Γ) (Q : Finset ℕ) (coord : G → Fin k → ℝ) (N : ℕ)
    (b p L C : ℝ) :
    ∃ A E : Point → Point → ℝ → G, ∀ x y, Closure.rel X Q coord N b p L C x y →
      Trajectory X Q coord N b p L C x y (A x y) ∧
      E x y ∈ valid P Γ X.M ∧
      scale y.2 (X.current x.1) = A x y * scale x.2 (X.current y.1) * E x y := by
  have h (x y : Point) : ∃ A E : ℝ → G, Closure.rel X Q coord N b p L C x y →
      Trajectory X Q coord N b p L C x y A ∧ E ∈ valid P Γ X.M ∧
      scale y.2 (X.current x.1) = A * scale x.2 (X.current y.1) * E := by
    by_cases hw : Closure.rel X Q coord N b p L C x y
    · obtain ⟨hx,hy,hc,A,hA,he⟩ := hw
      obtain ⟨f,hf,hf'⟩ := he.2.2
      exact ⟨A,f,fun _ => ⟨⟨hx,hy,hc,hA,he⟩,hf,hf'⟩⟩
    exact ⟨1,1,fun hg => False.elim (hw hg)⟩
  choose A E he using h
  exact ⟨A,E,he⟩

end
end Liouville.Tower.Priming
