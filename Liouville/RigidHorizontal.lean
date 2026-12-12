import Liouville.RigidLayer
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {G : Type} [Group G] {Γ : Subgroup G} {m r : ℕ} {A B : ℕ} {L : ℝ}
  {g U : ℝ → G}

theorem Room.single (hs : Room A B d L) (ha : 0 < a) (hl : a ≤ A) :
    (a:ℝ)*(span d B:ℝ) ≤ L := by
  unfold Room at hs
  refine le_trans ?_ hs
  have he : a ≤ A*A := hl.trans (Nat.le_mul_of_pos_left _ (ha.trans_le hl))
  have hw : span d B ≤ span d (2*B) := by
    unfold span
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  exact mul_le_mul (by exact_mod_cast he) (Nat.cast_le.mpr hw) (by positivity) (by positivity)

def Short (d a B : ℕ) (x L : ℝ) (F : ℝ → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ Bounded p x L B ∧ ∀ t, F t = p.eval (a*t)

theorem Short.flat {F : ℝ → ℝ} (h : Short d a B x L F) (hs : Room A B d L)
    (ha : 0 < a) (hl : a ≤ A) (hi : ∀ n : ℤ, Integer (F n)) :
    ∃ z : ℤ, z ∈ Icc (-(B:ℤ)) (B:ℤ) ∧ ∀ t, F t = z := by
  obtain ⟨p,hp,hb,hf⟩ := h
  have hg : Grid p a := fun n => by rw [← hf]; exact hi n
  obtain ⟨z,h₁,h₂,hz⟩ := Priming.flat hp hg ha hb (hs.single ha hl)
  exact ⟨z,mem_Icc.mpr ⟨h₁,h₂⟩,fun t => (hf t).trans (hz _)⟩

namespace Layer
variable (R : Layer Γ m r)

def Small (d a B : ℕ) (x L : ℝ) (U : ℝ → G) :=
  (∀ i, Short d a B x L (fun t => R.hor (U t) i)) ∧
  (∀ j, Short d a B x L (fun t => R.ver (U t) j))

def Stab (g U : ℝ → G) (a : ℕ) (Γ : Subgroup G) :=
  (scale a g)⁻¹*U*scale a g ∈ lattice Γ 1

theorem Stab.at_int (h : Stab g U a Γ) (n : ℤ) :
    (g (a*n))⁻¹*U n*g (a*n) ∈ Γ := by
  have he := h n
  rw [one_mul] at he
  exact he

theorem fixed_hor (h : R.Small d a B x L U) (hs : Room A B d L)
    (ha : 0 < a) (hl : a ≤ A) (hi : Stab g U a Γ) :
    ∃ u ∈ Family (m:=m) B, ∀ t i, R.hor (U t) i = (u i:ℝ) := by
  have ht (i : Fin m) (n : ℤ) : Integer (R.hor (U n) i) := by
    have he := R.integral_h _ (hi.at_int n) i
    rwa [R.conjugate_h] at he
  choose f hf he using fun i => (h.1 i).flat hs ha hl (ht i)
  exact ⟨f,Fintype.mem_piFinset.mpr hf,fun t i => he i t⟩

end Layer
end
end Liouville.Tower.Priming
