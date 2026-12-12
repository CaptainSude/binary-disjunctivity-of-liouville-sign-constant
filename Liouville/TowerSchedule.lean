import Liouville.TowerGardens
import Liouville.ReplicateUniqueness
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}
open ClusterPack Replicate
variable {n m : ℕ} {Pr : Finset ℕ}

/-- The relations may deteriorate between stages. Only a single
terminal relation is needed to assemble simultaneous corrections. -/
structure Schedule (X : State D P Γ) (Pr : Finset ℕ) (J u n m : ℕ) where
  θ : ℕ → ℕ
  R : ℕ → V × ℕ → V × ℕ → Prop
  S : ℕ → V × ℕ → V × ℕ → Prop
  Z : V × ℕ → V × ℕ → Prop
  beds : ∀ j, Bed (X.A.verts ×ˢ Pr) (R j) (S j) (θ j)
  positive : 0 < n
  decrease : ∀ j ≤ 2*J, n * max m (2*θ (j+1)) ≤ θ j
  lower : ∀ j ≤ 2*J+1, u ≤ θ j
  weak : ∀ j ≤ 2*J+1, ∀ x y, R j x y → Z x y
  pass : ∀ j ≤ 2*J, ∀ x y, S j x y → Z x y
  ordered : Ordered X.A

namespace Schedule
variable (A : Schedule X Pr J u n m)

def large (j : ℕ) (r : ℕ) (x : V) :=
  Rooted (X.A.verts ×ˢ Pr) (A.R j) (A.θ j) (x,r)
def pool (r : ℕ) (x : V) :=
  through (allLarge (X.A.verts ×ˢ Pr) A.Z u) (x,r)
def img (j r : ℕ) := images (both X.A) Pr (A.beds j).pick r

theorem covered {j : ℕ} (hj : j ≤ 2*J+1) {x : V} (hl : A.large j r x) :
    u ≤ (A.pool r x).card := by
  obtain ⟨B,hb,hx⟩ := hl
  have hb' := allLarge.weaken (A.lower j hj) (A.weak j hj) hb
  exact (mem_allLarge.mp hb').2.1.trans (card_le_card (Rooted.subset hb' hx))

theorem picked {j : ℕ} (hj : j ≤ 2*J) {x : V} (hl : A.large j r x) :
    (A.beds j).pick (x,r) ⊆ A.pool r x := by
  have hb := (A.beds j).enough _ hl
  obtain ⟨B,hc,hy⟩ := hl
  exact Rooted.subset (allLarge.weaken (A.lower j (by omega)) (A.pass j hj) hb)
    ((A.beds j).has _ ((mem_allLarge.mp hc).1 hy))

def Passed (j r : ℕ) (e : I × Bool) :=
  ((A.beds j).pick ((oriented D).src e,r)).card ≤ n*(A.img j r e).card ∧
    (m ≤ (A.img j r e).card →
      Frame.Copies ((oriented D).dst e,r) (A.img j r e) (A.R (j+1)))

theorem next {j : ℕ} (hj : j ≤ 2*J) {e : I × Bool} (h : A.Passed j r e)
    (hl : A.large j r ((oriented D).src e)) :
    A.large (j+1) r ((oriented D).dst e) ∧
      ∃ B ⊆ A.img j r e, u ≤ B.card ∧ B ⊆ A.pool r ((oriented D).dst e) := by
  have hp := ((mem_allLarge.mp ((A.beds j).enough _ hl)).2.1).trans h.1
  have hb := Nat.le_of_mul_le_mul_left ((A.decrease j hj).trans hp) A.positive
  obtain ⟨B,hB,ht,hc,hR⟩ := h.2 ((le_max_left _ _).trans hb)
  have hs : A.θ (j+1) ≤ B.card := by
    have := (le_max_right _ _).trans (hb.trans hc)
    omega
  have ha : B ∈ allLarge (X.A.verts ×ˢ Pr) (A.R (j+1)) (A.θ (j+1)) :=
    mem_allLarge.mpr ⟨hB.trans (filter_subset _ _),hs,hR⟩
  have h₁ := A.lower (j+1) (by omega)
  exact ⟨⟨B,ha,ht⟩,B,hB,h₁.trans hs,Rooted.subset
    (allLarge.weaken h₁ (A.weak (j+1) (by omega)) ha) ht⟩
end Schedule
end
end Liouville.Tower
