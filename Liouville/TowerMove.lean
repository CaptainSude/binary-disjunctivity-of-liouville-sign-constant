import Liouville.TowerState
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ Y W K c : ℝ} {L T : ℕ}
variable {D : Network V I G}

theorem Ready.advance {X : State D P Γ} {B : Part D} (h : Ready X B r) (H : System P Γ)
    (hr : 0 < r) (hs : B.links ⊆ X.A.links) :
    ∃ Z : State D P Γ, Z.A = B ∧ Z.M = X.M*r := by
  classical
  obtain ⟨A,ha⟩ := h
  obtain ⟨θ,ht,he⟩ := lift_graph H X.pos hr (fun x : ↥B.verts => X.current x.val) A
    B.source B.target (fun i => D.p i.val) (fun i => D.q i.val) (fun i => D.left i.val)
    (fun i => X.good i.val (hs i.property)) ha
  let ψ (v : V) := if hv : v ∈ B.verts then θ ⟨v,hv⟩ else 1
  have hv (v : V) : ψ v ∈ valid P Γ 1 := by
    unfold ψ
    split
    · rename_i hp
      exact ⟨(ht ⟨v,hp⟩).1,by
        rw [level,Nat.cast_one,div_one]
        exact level_one X.pos (ht ⟨v,hp⟩).2⟩
    exact (valid P Γ 1).one_mem
  refine ⟨⟨B,X.M*r,mul_pos X.pos hr,fun v => X.η v * ψ v,
    fun v => (valid P Γ 1).mul_mem (X.adjusted v) (hv v),?_⟩,rfl,rfl⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := B.endpoints i hi
  rw [← mul_assoc,← mul_assoc]
  simp only [ψ,dif_pos h₁,dif_pos h₂]
  exact he ⟨i,hi⟩

def Move (X : State D P Γ) (L : ℕ) (ξ W : ℝ) :=
  ∃ B : Part D, B.verts ⊆ X.A.verts ∧ B.links ⊆ X.A.links ∧
    ((∃ r ≥ L, Ready X B r ∧ (1-ξ)*X.A.density W ≤ B.density W) ∨
      (B.verts.card < X.A.verts.card ∧ (X.A.density W ≤ B.density W ∨
       (2*B.verts.card ≤ X.A.verts.card ∧ 3*X.A.density W/4 ≤ B.density W))))
end
end Liouville.Tower
