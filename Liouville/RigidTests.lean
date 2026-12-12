import Liouville.RigidClique

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K C J u n m : ℕ} {L : ℝ} {D : Network V I G} {X : State D P Γ}
  {R : Layer Γ h z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}
  {E : Finset (V × ℕ)} {W : V × ℕ → V × ℕ → Prop}

def Tests (R : Layer Γ h z) (c : V → ℝ) (L : ℝ) (d B : ℕ)
    (Q : Finset ℕ) (D : Network V I G) (bad : V → Finset ℕ) :=
  ∀ x ∈ D.vertices, ∀ s ∈ Q \ bad x, ∀ q ∈ Q \ bad x, ∀ U, R.Small d (s*q) B (c x) L U →
    ∀ η ∈ lattice Γ 1, Rigid Γ (scale s (scale q (D.path x*η))) U

theorem screen_vertices (ho : Ordered D Q) (hp : ∀ p ∈ Q, Nat.Prime p)
    (hl : ∀ p ∈ Q, ∀ q ∈ Q, p*q ≤ A) (hs : Room A B d L)
    (hg : ∀ v ∈ D.vertices, R.Horizontal d (D.path v))
    (hx : ∀ v ∈ D.vertices, R.Excludes d B (c v) L (D.path v)) :
    ∃ bad : V → Finset ℕ, (∀ v, bad v ⊆ Q ∧ (bad v).card ≤ (2*B+1)^h*z) ∧
      D.edges.card ≤ (clean D bad).links.card + 2*D.vertices.card*Q.card*((2*B+1)^h*z) ∧
      Tests R c L d B Q D bad := by
  choose bad hb hc ht using fun v : ↥D.vertices =>
    R.pairs Q hp hl hs (hg v.val v.property) (hx v.val v.property)
  let f := fun v => if h : v ∈ D.vertices then bad ⟨v,h⟩ else ∅
  have hf (v : V) : f v ⊆ Q ∧ (f v).card ≤ (2*B+1)^h*z := by
    by_cases hv : v ∈ D.vertices
    · rw [show f v = _ from dif_pos hv]
      exact ⟨hb _,hc _⟩
    simp [f,hv]
  refine ⟨f,hf,clean_cost ho (fun v => (hf v).2),?_⟩
  intro x hx
  rw [show f x = _ from dif_pos hx]
  exact ht ⟨x,hx⟩

theorem screening (ho : Ordered D Q) (hp : ∀ p ∈ Q, Nat.Prime p)
    (hl : ∀ p ∈ Q, ∀ q ∈ Q, p*q ≤ A) (hs : Room A B d L)
    (hg : ∀ v, R.Horizontal d (D.path v)) (hx : ∀ v, R.Excludes d B (c v) L (D.path v)) :
    ∃ bad : V → Finset ℕ, (∀ v, bad v ⊆ Q ∧ (bad v).card ≤ (2*B+1)^h*z) ∧
      D.edges.card ≤ (clean D bad).links.card + 2*D.vertices.card*Q.card*((2*B+1)^h*z) ∧
      Tests R c L d B Q D bad :=
  screen_vertices ho hp hl hs (fun v _ => hg v) (fun v _ => hx v)

theorem Tests.rigid (ht : Tests R c L d B Q D bad)
    (X : State D P Γ) (x : V) (hx : x ∈ X.A.verts) {s q : ℕ} (hs : s ∈ Q \ bad x)
    (hq : q ∈ Q \ bad x) {U : ℝ → G} (hu : R.Small d (s*q) B (c x) L U) :
    Rigid Γ (scale s (scale q (X.current x))) U :=
  ht x (X.A.vsub hx) _ hs _ hq _ hu _ (level_one one_pos (X.adjusted x).2)

structure Patterns (X : State D P Γ) (R : Layer Γ h z) (c : V → ℝ)
    (L : ℝ) (d B : ℕ) (W : V × ℕ → V × ℕ → Prop) (r : ℕ) where
  left : V × ℕ → V × ℕ → ℝ → G
  right : V × ℕ → V × ℕ → ℝ → G
  link : ∀ a b, W a b → right a b ∈ valid P Γ X.M ∧
    scale b.2 (X.current a.1) = left a b * scale a.2 (X.current b.1) * right a b
  triangle : ∀ x a b, W (x,r) a → W (x,r) b → W a b →
    R.Small d (a.2*b.2) B (c x) L
      (scale b.2 (left (x,r) a) * scale r (left a b) * (scale a.2 (left (x,r) b))⁻¹)
  square : ∀ i ∈ X.A.links, ∀ j ∈ X.A.links, parallel D i j → ∀ s : ℕ,
    W (D.src i,r) (D.src j,s) → W (D.dst i,r) (D.dst j,s) →
    R.Small d (s*D.q i) B (c (D.src i)) L
      (scale (D.q i) (left (D.src i,r) (D.src j,s)) * scale r (D.left j) *
        (scale (D.p i) (left (D.dst i,r) (D.dst j,s)))⁻¹ * (scale s (D.left i))⁻¹)

end
end Liouville.Tower.Priming
