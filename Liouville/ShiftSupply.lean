import Liouville.ShiftPalette
namespace Liouville.Collision.Graph
open Finset Filter Topology
noncomputable section

variable {A : Mesh} {B : ℕ}

def Active (A : Mesh) := ∀ v, ∃ x ∈ A.S, (A.pieces v x).Nonempty

theorem Active.card (h : Active A) (hf : Fine A B) : (A.V:ℝ) ≤ A.Y^(B+1) := by
  have hy := A.positive
  have hl (v : Fin A.V) : 1/A.Y^(B+1) ≤ A.mass v := by
    obtain ⟨x,hx,i,hi⟩ := h v
    have hp (j) (hj : j ∈ A.pieces v x) : 0 ≤ (A.cells x).width j :=
      (by positivity : 0 ≤ 1/A.Y^B).trans (hf v x hx j hj)
    rw [pow_succ,← div_div]
    apply div_le_div_of_nonneg_right _ hy.le
    apply le_trans _ (single_le_sum (A.nonneg v) hx)
    rw [A.length v x hx]
    exact (hf v x hx i hi).trans (single_le_sum hp hi)
  have ht := (sum_le_sum (s := univ) fun v _ => hl v).trans A.mass_total
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),one_mul] at ht
  exact ht

def Supplied (M : ℕ → Mesh) :=
  Tendsto (fun i => (M i).Y) atTop atTop ∧ Tendsto (fun i => (M i).mesh) atTop (𝓝 0) ∧
  ∃ (B b D C : ℕ) (K ρ κ : ℝ) (ε : ℕ → ℝ), 0 < D ∧ 0 < K ∧ 0 < ρ ∧ 0 < κ ∧
    Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ ε i ∧
      Fine (M i) B ∧ Active (M i) ∧ CompatibleColors (M i) b D C ∧
      ∃ G : Graph (M i), G.Colored ∧ G.Supply ρ κ ∧
        (∀ v ∈ (M i).pairs, (M i).overlap v = G.avg v) ∧ G.ContinuousMix (B+1) K (ε i)

theorem Supplied.system {M : ℕ → Mesh} (h : Supplied M) : System M := by
  obtain ⟨hy,hm,B,b,D,C,K,ρ,κ,ε,hd,hk,hr,hc,he,hu⟩ := h
  letI : NeZero D := ⟨hd.ne'⟩
  refine ⟨hy,hm,B,Fintype.card (ColorCode b D C),K,ρ,κ,ε,Fintype.card_pos,hk,hr,hc,he,?_⟩
  filter_upwards [hu] with i hi
  obtain ⟨hp,hf,ha,hw,G,hg,hs,ho,hmix⟩ := hi
  exact ⟨hp,G,hf,ha.card hf,hg,hw.degree,hs,ho,hmix⟩

end
end Liouville.Collision.Graph
