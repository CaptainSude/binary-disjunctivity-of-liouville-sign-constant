import Liouville.TowerDensity
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical

omit [Group G] in
theorem thin {A : Finset V} {R : ℕ → Finset V} (hj : 0 < J)
    (h : ∀ i, R i ⊆ A) (hK : 0 < K)
    (hb : K*A.card ≤ J*τ) :
    ∃ i, i+2 ≤ 2*J ∧ K*((R (i+2)).card - ((R i).card:ℝ)) ≤ τ := by
  by_contra! hn
  have hg (j : ℕ) (hj' : j ≤ J) (hp : 0 < j) :
      (j:ℝ)*τ < K*(R (2*j)).card := by
    induction j with
    | zero => omega
    | succ j ih =>
      have ha := hn (2*j) (by omega)
      rw [Nat.mul_succ,Nat.cast_succ]
      by_cases hz : j = 0
      · subst j
        push_cast at *
        linarith only [ha,show 0 ≤ K*((R (2*0)).card:ℝ) by positivity]
      linarith only [ha,ih (by omega) (by omega)]
  exact (hg J le_rfl hj).not_ge ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (h _))) hK.le).trans hb)

def Part.keep (A : Part D) (Q : Finset I) (S : Finset V) (h : S ⊆ A.verts) : Part D where
  verts := S
  links := A.links.filter (fun e => e ∈ Q ∧ D.src e ∈ S ∧ D.dst e ∈ S)
  vsub := h.trans A.vsub
  esub := (filter_subset _ _).trans A.esub
  endpoints _ he := (mem_filter.mp he).2.2

def Network.between (D : Network V I G) (B C : Finset V) :=
  D.edges.filter (fun e => (D.src e ∈ B ∧ D.dst e ∈ C) ∨ (D.dst e ∈ B ∧ D.src e ∈ C))

structure Growth (D : Network V I G) (Y W K τ ρ : ℝ) : Prop where
  size : (D.vertices.card:ℝ) ≤ 2*Y
  inner : ∀ A : Part D, A.density W ≤ K*A.mass Y + τ/4
  cross : ∀ B C : Finset V, B ⊆ D.vertices → C ⊆ D.vertices →
    ((D.between B C).card:ℝ) ≤ K*B.card*C.card*W/Y + ρ

structure Layers (A : Part D) (J : ℕ) where
  Q : Finset I
  R : ℕ → Finset V
  inside : ∀ i, R i ⊆ A.verts
  nested : Monotone R
  adjacent : ∀ e ∈ A.links, e ∈ Q → ∀ i < 2*J,
    (D.src e ∈ R i → D.dst e ∈ R (i+1)) ∧
    (D.dst e ∈ R i → D.src e ∈ R (i+1))
end
end Liouville.Tower
