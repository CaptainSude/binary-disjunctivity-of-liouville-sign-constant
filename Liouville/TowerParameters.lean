import Liouville.TowerParametersFit
namespace Liouville.Tower
open Schedule
noncomputable section
variable {W J d k H a B u n : ℕ}

/-- Uniform construction for every allowance a. The necessary number of
primes is polynomial in a, with all other parameters held fixed. -/
theorem parameters (J d k H B : ℕ) :
    ∃ c r : ℕ, ∀ a W : ℕ, 0 < a → c*a^r ≤ W → ∃ u n : ℕ, Parameters W J d k H a B u n := by
  let R := Parameters.scale J d k H B
  let A := 32*(2*J+1)*(2*rootCost d k)
  let s := ClusterPack.cost (2*(18*d)) k
  let l := 2*J+1
  let D := (s+1)*(2*(A+1))^l
  refine ⟨4*R*D^2,2*l+1,?_⟩
  intro a W ha hw
  let n := A*a+1
  let Q := D*a^l
  have hn : 0 < n := by unfold n; positivity
  have hQ : 0 < Q := by unfold Q D; positivity
  have hR : 0 < R := Parameters.scale_pos
  have hw' : 4*(R*a)*Q^2 ≤ W := by
    unfold Q
    rw [pow_succ a (2*l),mul_comm 2 l, pow_mul] at hw
    exact le_trans (le_of_eq (by ring)) hw
  obtain ⟨u,hu,hl,hq,ht⟩ := Parameters.fit hQ (Nat.mul_pos hR ha) hw'
  have hn' : 2*n ≤ 2*(A+1)*a := by
    unfold n
    linarith only [ha]
  have hb : s*(2*n)^l ≤ Q := by
    apply (Nat.mul_le_mul (Nat.le_succ s) (Nat.pow_le_pow_left hn' l)).trans
    rw [mul_pow (2*(A+1)) a,← mul_assoc]
  refine ⟨u,n,Parameters.assemble ha hn ?_ hu hl hq ?_⟩
  · unfold n A
    exact le_trans (le_of_eq (by ring)) (Nat.le_succ _)
  unfold levelSize
  rw [Nat.sub_zero, mul_comm u, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hb).trans ht
end
end Liouville.Tower
