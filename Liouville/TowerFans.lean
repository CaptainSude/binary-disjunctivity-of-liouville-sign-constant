import Liouville.TowerPassage
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}

def parallel (D : Network V I G) (i j : I) := D.p i = D.p j ∧ D.q i = D.q j

def Echo (X : State D P Γ) (pool : V → Finset (V × ℕ)) (u : ℕ) (i : I) :=
  ∃ B ⊆ pool (D.dst i), u ≤ B.card ∧
    ∀ z ∈ B, ∃ j ∈ X.A.links, parallel D i j ∧ D.dst j = z.1 ∧ (D.src j,z.2) ∈ pool (D.src i)

/-- Only local data on the union of clusters at each root. Empty pools are allowed. -/
structure Fans (X : State D P Γ) (r u : ℕ) where
  pool : V → Finset (V × ℕ)
  safe : V → ℕ → Prop
  few : ∀ x y, ((pool x).filter (fun z => ¬ (safe x z.2 ∧ safe y z.2))).card < u
  good : ∀ x s, safe x s → 0 < s ∧ s.Coprime r
  E : V → V × ℕ → ℝ → G
  γ : V → V × ℕ → ℝ → G
  link : ∀ x, ∀ z ∈ pool x, safe x z.2 → γ x z ∈ valid P Γ X.M ∧
    scale z.2 (X.current x) = E x z * scale r (X.current z.1) * γ x z
  triangle : ∀ x, ∀ z ∈ pool x, safe x z.2 → ∀ w ∈ pool x, safe x w.2 →
    ∃ L T : ℝ → G, T ∈ level Γ X.M ∧
    scale w.2 (X.current z.1) = L * scale z.2 (X.current w.1) * T ∧
    Rigid Γ (scale z.2 (scale w.2 (X.current x)))
      (scale w.2 (E x z) * scale r L * (scale z.2 (E x w))⁻¹)
  square : ∀ i ∈ X.A.links, ∀ j ∈ X.A.links, parallel D i j → ∀ s : ℕ,
    (D.src j,s) ∈ pool (D.src i) → (D.dst j,s) ∈ pool (D.dst i) →
    safe (D.src i) s → safe (D.dst i) s →
    Rigid Γ (scale s (scale (D.q i) (X.current (D.src i))))
      (scale (D.q i) (E (D.src i) (D.src j,s)) * scale r (D.left j) *
        (scale (D.p i) (E (D.dst i) (D.dst j,s)))⁻¹ * (scale s (D.left i))⁻¹)

namespace Fans
variable (F : Fans X r u)
theorem select (x y : V) {B : Finset (V × ℕ)} (hs : B ⊆ F.pool x) (hb : u ≤ B.card) :
    ∃ z ∈ B, F.safe x z.2 ∧ F.safe y z.2 := by
  by_contra! h
  apply (F.few x y).not_ge
  exact hb.trans (card_le_card (fun z hz => mem_filter.mpr ⟨hs hz,fun a => h z hz a.1 a.2⟩))

def cluster (x : V) (hx : u ≤ (F.pool x).card) : Cluster P Γ X.M r (X.current x) where
  index := {z : V × ℕ // z ∈ F.pool x ∧ F.safe x z.2}
  inhabited := by
    obtain ⟨z,hz,ha,_⟩ := F.select x x Subset.rfl hx
    exact ⟨⟨z,hz,ha⟩⟩
  s z := z.val.2
  path z := X.current z.val.1
  left z := F.E x z.val
  right z := F.γ x z.val
  positive z := (F.good x _ z.property.2).1
  coprime z := (F.good x _ z.property.2).2
  rational z := (F.link x _ z.property.1 z.property.2).1
  link z := (F.link x _ z.property.1 z.property.2).2
  related z w := F.triangle x _ z.property.1 z.property.2 _ w.property.1 w.property.2
end Fans
end
end Liouville.Tower
