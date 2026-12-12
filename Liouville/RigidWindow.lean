import Liouville.RigidGeometry
import Liouville.HorizontalTransfer

namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {m z : ℕ}
  {a A B d : ℕ} {L x : ℝ} {g U : ℝ → G}
  {R : Layer Γ m z} {p : ℝ[X]} {F : ℝ → ℝ}

def window (x L : ℝ) := {t : ℝ | |t/L-x| ≤ 1}

theorem mem_window {t : ℝ} (hl : 0 < L) :
    t ∈ window x L ↔ |t - L*x| ≤ L := by
  change |t/L-x| ≤ 1 ↔ _
  rw [show t/L-x = (t-L*x)/L by field_simp,abs_div,abs_of_pos hl,div_le_iff₀ hl,one_mul]

theorem Short.of_window (ha : 0 < a) (hl : 0 < L)
    (hf : ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, F t = p.eval t)
    (hb : ∀ t : ℝ, (a:ℝ)*t ∈ window x L → |F t| ≤ B) :
    Short d a B (L*x) L F := by
  obtain ⟨p,hp,h⟩ := hf
  refine ⟨p.comp (C ((a:ℝ)⁻¹)*X),?_,?_,?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ X)).trans (by simpa using hp)
  · intro t ht
    rw [eval_comp,eval_mul,eval_C,eval_X,← h]
    apply hb
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,mem_window hl]
    exact ht
  intro t
  rw [eval_comp,eval_mul,eval_C,eval_X,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul,h]

theorem Weak.horizontal (hl : 0 < L) (hp : p.natDegree ≤ d) (hf : ∀ t, F t = p.eval t)
    (h : Weak F (L*x) L B d 1) : Collision.Horizontal p (window x L) d B := by
  obtain ⟨q,hq,hi,hb⟩ := h
  refine ⟨p-q,q,(natDegree_sub_le _ _).trans (max_le hp hq),hq,by ring,?_,?_⟩
  · intro n
    simpa using hi n
  intro t ht
  rw [eval_sub,← hf]
  exact hb t ((mem_window hl).mp ht)

def Layer.Aperiodic (R : Layer Γ m z) (g : ℝ → G) (d B : ℕ) (x L : ℝ) :=
  ∀ k ∈ R.tests B, ∀ p : ℝ[X], (∀ t, R.FormValue g k t = p.eval t) →
    ¬ Collision.Horizontal p (window x L) d B

theorem Layer.Aperiodic.excludes (hl : 0 < L) (hg : R.Horizontal d g)
    (hx : R.Aperiodic g d B x L) : R.Excludes d B (L*x) L g := by
  intro k hk hw
  obtain ⟨p,hp,hf⟩ := R.value (k:=k) hg
  exact hx k hk p hf (hw.horizontal hl hp hf)

end
end Liouville.Tower.Priming
