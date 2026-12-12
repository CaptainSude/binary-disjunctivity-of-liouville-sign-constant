import Liouville.WaveExtraction
namespace Liouville.Abelian
open Finset Polynomial Sliding Fit Collision
noncomputable section

variable {b q : ℕ}

theorem eval_residue (P : ℤ[X]) (n q : ℕ) :
    ∃ k : ℤ, P.eval (n:ℤ) = P.eval ((n%q:ℕ):ℤ) + (q:ℤ)*k := by
  obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := ((n%q:ℕ):ℤ))
  have h := congrArg (eval (n:ℤ)) hQ
  simp only [eval_sub,eval_mul,eval_X,eval_C] at h
  have he : (n:ℤ)-((n%q:ℕ):ℤ) = (q:ℤ)*((n/q:ℕ):ℤ) := by
    have hl := congrArg (fun i : ℕ => (i:ℤ)) (Nat.mod_add_div n q)
    simp only [Nat.cast_add,Nat.cast_mul] at hl
    linarith
  rw [he] at h
  exact ⟨((n/q:ℕ):ℤ)*Q.eval (n:ℤ),by linarith⟩

def shift (P : Fin b → ℤ[X]) (r : Fin q) : Fin b → ℝ :=
  fun j => (P j).eval (r.val:ℤ) * (2*Real.pi)/(q:ℝ)

theorem rational_wrap {a f : Fin b → ℝ} (P : Fin b → ℤ[X]) (hq : 0 < q)
    (n : ℕ) (h : ∀ j, ∃ l : ℤ, a j = f j +
      (((P j).eval (n:ℤ):ℤ):ℝ)*(2*Real.pi)/(q:ℝ) + l*(2*Real.pi)) :
    wrap a = wrap (f + shift P (residue hq n)) := by
  funext j
  obtain ⟨l,hl⟩ := h j
  obtain ⟨k,hk⟩ := eval_residue (P j) n q
  have he : a j = (f + shift P (residue hq n)) j + ((k+l:ℤ):ℝ)*(2*Real.pi) := by
    rw [hl,hk,Pi.add_apply]
    unfold shift residue
    push_cast
    field_simp
    ring
  simp only [wrap,he,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

def Smooth (g : ℝ → Fin b → ℝ) (E : ℝ) :=
  ∀ t u : ℝ, |t| ≤ 2 → |u| ≤ 2 → ∀ j, |g t j-g u j| ≤ E*|t-u|

theorem Smooth.corrected {g : ℝ → Fin b → ℝ} {E : ℝ} (h : Smooth g E)
    (P : Fin b → ℤ[X]) (a : ℝ → Fin b → ℝ) :
    Corrected a (fun r : Fin q => fun t => a t + g t + shift P r) E := by
  intro r t u ht hu j
  apply le_trans _ (h t u ht hu j)
  simp only [Pi.sub_apply,Pi.add_apply]
  exact le_of_eq (by congr 1; ring)

end
end Liouville.Abelian
