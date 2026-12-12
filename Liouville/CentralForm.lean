import Liouville.DriftTube
import Mathlib.Analysis.Calculus.MeanValue
namespace Liouville.Collision
open Finset Polynomial
noncomputable section

variable {b : ℕ}

def form (J : Fin b → Fin b → ℤ) (d : Fin b → ℝ) := fun i => liftZ (J i) ⬝ᵥ d

def bracket (J : Fin b → Fin b → ℤ) (a d : Fin b → ℝ) := a ⬝ᵥ form J d

theorem central_identity (J : Fin b → Fin b → ℤ) (a d : Fin b → ℝ) (l : Fin b → ℤ)
    (z c : ℝ) : z - bracket J a d/2 - bracket J (liftZ l) d - c =
    (z + bracket J a d/2 - c) - form J d ⬝ᵥ (a+liftZ l) := by
  unfold bracket
  rw [dotProduct_comm (form J d),add_dotProduct]
  ring

def residual (b : ℕ) (K : ℝ) := K + b*((b*(K*K))*K)

theorem central_residual {J : Fin b → Fin b → ℤ} {a d w : Fin b → ℝ}
    {l : Fin b → ℤ} {z c K : ℝ}
    (hj : ∀ i j, |(J i j:ℝ)| ≤ K) (ha : ∀ j, |(a+liftZ l) j| ≤ K)
    (hd : ∀ j, |(d-w) j| ≤ K)
    (hc : |z - bracket J a d/2 - bracket J (liftZ l) d - c| ≤ K) :
    |(z + bracket J a d/2 - c) - form J w ⬝ᵥ (a+liftZ l)| ≤ residual b K := by
  have hu (i) : |(form J d - form J w) i| ≤ b*(K*K) := by
    simp only [Pi.sub_apply,form,← dotProduct_sub]
    exact pair_bound (hj i) hd
  have hv := pair_bound hu ha
  rw [sub_dotProduct] at hv
  rw [central_identity] at hc
  apply le_trans _ (add_le_add hc hv)
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (by congr 1; ring)

theorem form_dichotomy {J : Fin b → Fin b → ℤ} {w : Fin b → ℝ} {K H : ℝ}
    (hj : ∀ i j, |(J i j:ℝ)| ≤ K) (hn : ∃ i, J i ≠ 0) (hh : 0 ≤ H) :
    Slow w K H ∨ ∃ (T : ℝ) (v : Fin b → ℝ), H < T ∧
      (∀ j, |v j| ≤ 1) ∧ (∃ j, |v j| = 1) ∧ form J w = T • v := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,_,hm⟩ := univ.exists_max_image (fun k => |form J w k|) ⟨i,mem_univ _⟩
  let T := |form J w j|
  rcases le_or_gt T H with hl|hl
  · exact Or.inl ⟨J i,hi,hj i,(hm i (mem_univ _)).trans hl⟩
  have ht : 0 < T := hh.trans_lt hl
  refine Or.inr ⟨T,fun k => form J w k/T,hl,?_,⟨j,?_⟩,?_⟩
  · intro k
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    exact hm k (mem_univ _)
  · rw [abs_div,abs_of_pos ht]
    exact div_self ht.ne'
  ext k
  simp [mul_div_cancel₀ _ ht.ne']

structure Central (A : Mesh) (v : Fin A.V) (x b n : ℕ) (K : ℝ) (w : Fin b → ℝ) where
  J : Fin b → Fin b → ℤ
  nonzero : ∃ i, J i ≠ 0
  bounded : ∀ i j, |(J i j:ℝ)| ≤ K
  a : ℝ → Fin b → ℝ
  d : ℝ → Fin b → ℝ
  l : ℕ → Fin b → ℤ
  z : ℝ → ℝ
  c : ℝ
  p : ℝ[X]
  degree : p.natDegree ≤ n
  formula : ∀ t, |t| ≤ 2 → p.eval (coord A.Y t) = z t + bracket J (a t) (d t)/2 - c
  diff : ∀ j t, HasDerivAt (fun s => a s j) (d t j) t
  horizontal : ∀ j, ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ t, q.eval (coord A.Y t) = d t j - w j
  normalized : ∀ i ∈ A.pieces v x, ∀ t ∈ Set.Icc ((A.cells x).left i) ((A.cells x).right i),
    (∀ j, |(a t+liftZ (l i)) j| ≤ K) ∧ (∀ j, |(d t-w) j| ≤ K) ∧
    |z t - bracket J (a t) (d t)/2 - bracket J (liftZ (l i)) (d t) - c| ≤ K

end
end Liouville.Collision
