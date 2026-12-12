import Liouville.SampleBounds
namespace Liouville.Sample
open Residues Finset Filter Topology
noncomputable section

abbrev Kind := Option ℕ ⊕ Option (Option ℕ)
def restricted (a : ℝ) (x j : ℕ) (f : ℕ → ℝ) (t : ℕ) :=
  if (univ.filter fun i => bandPrimes (radius a x) i ∣ t).card = j+1 then
    (lowerOp a x j f t)^2 else 0

def stat (a : ℝ) (x : ℕ) (f g : ℕ → ℝ) : Kind → ℝ
  | .inl j => observe a x (fun t => sign t*f t) j
  | .inr none => mixedMean a x f g
  | .inr (some none) => meanOn x (fun t => f t*g t)
  | .inr (some (some j)) => conditional a (j+1) x (restricted a x j f)

theorem restricted_eq (a : ℝ) (x j : ℕ) (f : ℕ → ℝ) :
    conditional a (j+1) x (restricted a x j f) =
    conditional a (j+1) x (fun t => (lowerOp a x j f t)^2) := by
  unfold conditional countMoment
  congr 2
  funext t
  rw [indicator_eq,restricted]
  split <;> simp

variable {a δ : ℝ} {x : ℕ} {f g u v : ℕ → ℝ}

theorem stat_bound (hx : 2 ≤ x) (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1)
    (k : Kind) : |stat a x f g k| ≤ 1 := by
  have hp (t l : ℕ) : |f t*g l| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg l)).trans (hf t)
  rcases k with j|(_|(_|j)) <;> simp only [stat]
  · apply observe_bound hx
    intro t
    rw [abs_mul,sign_abs,one_mul]; exact hf t
  · exact joint_bound (bandPrimes (radius a x)) hx (f := fun t l => f t*g l) zero_le_one hp
  · exact mean_bound hx (fun t => hp t t)
  · apply conditional_bound hx
    intro t
    unfold restricted
    split
    · rename_i h
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (lower_unit hf a x j t h)
    simp

theorem stat_diff (hx : 2 ≤ x) (hd : 0 ≤ δ)
    (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) (hu : ∀ t, |u t| ≤ 1)
    (h : ∀ t, |f t-u t| ≤ δ) (h' : ∀ t, |g t-v t| ≤ δ) (k : Kind) :
    |stat a x f g k - stat a x u v k| ≤ 2*δ := by
  rcases k with j|(_|(_|j))
  · simp only [stat]
    apply observe_diff hx a (by positivity)
    intro t
    rw [← mul_sub,abs_mul,sign_abs,one_mul]
    linarith [h t]
  · exact mixed_diff a hx hd hg hu h h'
  · exact observe_diff hx a (by positivity : 0 ≤ 2*δ)
      (f := fun t => f t*g t) (g := fun t => u t*v t)
      (fun t => product_diff (hg t) (hu t) (h t) (h' t)) none
  · apply observe_diff hx a (f := restricted a x j f) (g := restricted a x j u)
      (by positivity : 0 ≤ 2*δ) _ (some (j+1))
    intro t
    unfold restricted
    split
    · rename_i he
      simp only [sq]
      exact product_diff (lower_unit hf a x j t he) (lower_unit hu a x j t he)
        (lower_diff h a j t he) (lower_diff h a j t he)
    simp [hd]

end
end Liouville.Sample
