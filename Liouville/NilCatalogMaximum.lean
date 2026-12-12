import Liouville.NilCatalogShifted
namespace Liouville.Sliding
open Finset Filter Fit
noncomputable section

/-- Maximal subinterval form. Only forward translates of the tested rows
must be covered by the family for which the whole-interval estimate holds. -/
theorem Few.maximal {F G : Set Row} (h : Few G)
    (hu : ∀ f ∈ F, ∀ i, |f i| ≤ 1)
    (ht : ∀ f ∈ F, ∀ t : ℕ, (fun i => f (t+i)) ∈ G)
    (A : Scales) {η : ℝ} (he : 0 < η) :
    Rare A (fun n x => ∃ f ∈ F, ∃ a b : ℕ, a ≤ b ∧ b ≤ A.H n ∧
      η*A.H n < |∑ i ∈ Ico a b, sign (x+1+i)*f i|) := by
  intro δ hd
  obtain ⟨d,hd'⟩ := exists_nat_gt (max (2:ℝ) (2/η))
  have hd₂ : 2 ≤ d := by exact_mod_cast ((le_max_left _ _).trans hd'.le)
  have hp : 0 < d := by omega
  have hdη : 1 ≤ η/2*d := by
    have := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hd')
    linarith
  have h₁ := h (A.dyad hp one_pos) (η/2) (δ/(6*d)) (half_pos he) (by positivity)
  have h₂ := h (A.dyad hp (by decide : 0 < 2)) (η/2) (δ/(6*d)) (half_pos he) (by positivity)
  simp only [Scales.dyad,Scales.transfer,one_mul] at h₁ h₂
  filter_upwards [h₁,h₂,A.eventually_le,A.long.eventually (eventually_ge_atTop d)]
    with n ha hb hx hh
  let m := A.H n / d
  have hm : 0 < m := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hh)
  have hdm : d*m ≤ A.H n := Nat.mul_div_le _ _
  have hl : 2*m ≤ A.H n := (Nat.mul_le_mul_right _ hd₂).trans hdm
  have hh' : A.H n ≤ 2*d*m := calc
    _ ≤ d*(m+1) := (Nat.lt_mul_div_succ (A.H n) hp).le
    _ ≤ d*(2*m) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hmη : (m:ℝ) ≤ η/2*A.H n := calc
    _ ≤ η/2*d*m := le_mul_of_one_le_left (by positivity) hdη
    _ = η/2*((d*m:ℕ):ℝ) := by rw [Nat.cast_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdm) (by positivity)
  intro S hs hu'
  apply Maximum.shifted (P := Hit G m (η/2)) hp hm hl hh' hx ha hb S hs
  exact fun x hy => Maximum.hit hu ht he hm hmη (hu' x hy)

end
end Liouville.Sliding
