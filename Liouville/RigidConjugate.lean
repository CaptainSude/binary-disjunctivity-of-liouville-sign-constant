import Liouville.RigidHorizontal
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {G : Type} [Group G] {Γ : Subgroup G} {m r : ℕ} {A B : ℕ} {L : ℝ}
  {g U : ℝ → G}

namespace Layer
variable (R : Layer Γ m r)

theorem weak_form {u : Fin m → ℤ} (hg : R.Horizontal d g)
    (h : R.Small d a B x L U) (hi : Stab g U a Γ)
    (hu : ∀ t i, R.hor (U t) i = (u i:ℝ)) (j : Fin r) :
    Weak (R.FormValue g (R.forms u j)) x L B d a := by
  obtain ⟨p,hp,hf⟩ := R.value (k:=R.forms u j) hg
  obtain ⟨q,hq,hb,he⟩ := h.2 j
  dsimp only at he
  refine ⟨q+p,(natDegree_add_le _ _).trans (max_le hq hp),?_,?_⟩
  · intro n
    have hw := R.integral_v _ (hi.at_int n) j
    rw [R.conjugate_v _ _ u (hu n)] at hw
    change Integer (R.ver (U n) j+R.FormValue g (R.forms u j) (a*n)) at hw
    rw [hf,he] at hw
    rwa [eval_add]
  intro t ht
  rw [hf,eval_add,show p.eval t-(q.eval t+p.eval t) = -q.eval t by ring,abs_neg]
  exact hb t ht

theorem rigid {u : Fin m → ℤ} (h : R.Small d a B x L U) (hs : Room A B d L)
    (ha : 0 < a) (hl : a ≤ A) (hi : Stab g U a Γ)
    (hu : ∀ t i, R.hor (U t) i = (u i:ℝ)) (he : ∀ j, R.forms u j = 0) :
    ∃ z ∈ Γ, z ∈ Subgroup.center G ∧ ∀ t, ((scale a g)⁻¹*U*scale a g) t = z := by
  have hc (t : ℝ) := R.center (hu t) he
  have hh (t : ℝ) : (g (a*t))⁻¹ * U t * g (a*t) = U t := by
    rw [Subgroup.mem_center_iff.mp (hc t) (g (a*t))⁻¹]
    group
  have hw (n : ℤ) : U n ∈ Γ := by
    have hl' := hi.at_int n
    rwa [hh] at hl'
  refine ⟨_,hw 0,hc _,fun t => (hh t).trans ?_⟩
  apply R.separate
  · exact funext fun i => (hu t i).trans (hu _ i).symm
  funext j
  obtain ⟨z,_,hz⟩ := (h.2 j).flat hs ha hl (fun n => R.integral_v _ (hw n) j)
  exact (hz t).trans (hz _).symm
end Layer
end
end Liouville.Tower.Priming
