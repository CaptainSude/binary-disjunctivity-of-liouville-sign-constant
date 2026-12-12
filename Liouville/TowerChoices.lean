import Liouville.TowerRates
namespace Liouville.Tower
open Schedule
noncomputable section
variable {K τ : ℝ} {d k T c a D A : ℕ}

theorem Rates.enlarge {ξ β : ℝ} (h : Rates K τ d k T c a ξ β)
    (hc : 0 < c) (ht : 0 < T) (hD : c ≤ D) :
    Rates K τ d k T D a ξ β := by
  have hq : 0 < (c:ℝ)*T := by positivity
  have hl : (c:ℝ)*T ≤ (D:ℝ)*T :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (Nat.cast_nonneg _)
  refine ⟨h.xp,h.bp,h.ap,h.loss,h.thin,h.frequent,h.allowance,
    h.ale.trans (Nat.mul_le_mul_right T hD), (one_div_le_one_div_of_le hq hl).trans h.ble,?_⟩
  intro ρ Y W hy hw hr
  exact h.remainder hy hw (hr.trans (div_le_div_of_nonneg_left (mul_nonneg hy hw) hq hl))

/-- A single polynomial lower bound on the band cardinality, uniform in
the iteration count T, suffices for all finite-scale choices. -/
theorem choices (hk : 0 < K) (ht : 0 < τ) (J d k H B : ℕ) :
    ∃ c r : ℕ, 0 < c ∧ ∀ T W : ℕ, 0 < T → c*T^r ≤ W →
      ∃ (a u n : ℕ) (ξ β : ℝ), Rates K τ d k T c a ξ β ∧ Parameters W J d k H a B u n := by
  obtain ⟨p,r,hp⟩ := parameters J d k H B
  obtain ⟨c,hc,hr⟩ := rates hk ht d k
  refine ⟨c+p*c^r,r,by positivity,?_⟩
  intro T W hT hW
  obtain ⟨a,ξ,β,ha⟩ := hr T hT
  have h : p*a^r ≤ W := by
    apply (Nat.mul_le_mul_left p (Nat.pow_le_pow_left ha.ale r)).trans
    rw [mul_pow, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ c)).trans hW
  obtain ⟨u,n,hn⟩ := hp a W ha.ap h
  exact ⟨a,u,n,ξ,β,ha.enlarge hc hT (Nat.le_add_right _ _),hn⟩
end
end Liouville.Tower
