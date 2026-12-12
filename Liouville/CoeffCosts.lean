import Liouville.TowerSequence
namespace Liouville.Coeff
open Tower Filter Residues.Cyclic
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {δ : ℝ}

/-- Separate costs for the walk branching threshold and avoidance of
previously used prime factors. -/
private theorem estimate {p P₀ Q j L : ℝ} (hd : 0 < δ) (hp : 0 < p)
    (hQ : 0 ≤ Q) (hj : 0 ≤ j) (hL : 1 ≤ L) (hm : P₀ ≤ 3*p)
    (h₁ : 864/δ * L^2 ≤ p^(1/2:ℝ))
    (h₂ : 64*(6*j+7)/δ * L^2 ≤ Q)
    (h₃ : p^(1-1/4:ℝ) ≤ Q) :
    (3*L)^2*P₀ + 2*((6*j+7)*L)*Q ≤ δ*Q^2/16 := by
  have hh : p^(1/2:ℝ)*p ≤ Q^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) h₃ 2)
    rw [← Real.rpow_mul_natCast hp.le,show (1-(1:ℝ)/4)*(↑(2:ℕ)) = 1/2+1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h₁ h₂
  have ha : (3*L)^2*P₀ ≤ δ*Q^2/32 := by
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg L),
      mul_le_mul_of_nonneg_right h₁ hp.le, mul_le_mul_of_nonneg_left hh hd.le]
  have hb : 64*(6*j+7)*L ≤ Q*δ := by
    have hs : L ≤ L^2 := by nlinarith only [hL]
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 64*(6*j+7))).trans h₂
  linarith only [ha,mul_le_mul_of_nonneg_right hb hQ]

theorem costs (A : M.Sequence I) (pnt : PrimeAsymptotics) (j : ℕ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∃ P₀ t : ℕ, 2 ≤ P₀ ∧ P₀ ≤ A.Y i ∧ (∀ q ∈ A.Q i, q ≤ P₀) ∧
      (3*(Nat.log 2 (A.Y i)+1))^2*P₀ ≤ t ∧
      ((t + 2*((6*j+7)*(Nat.log 2 (A.Y i)+1))*(A.Q i).card:ℕ):ℝ) ≤
        δ*((A.Q i).card:ℝ)^2/16 := by
  filter_upwards [A.bands.1.eventually (eventually_ge_atTop 2),A.bands.2.2,A.slow,
    height_small A.grows A.bands (by norm_num : 0 < (1/2:ℝ)) 1 (864/δ),
    A.abundant pnt 1 (64*(6*(j:ℝ)+7)/δ),band_card_power pnt A.bands (1/4) (by norm_num)]
      with i hp hb hs h₁ h₂ h₃
  let P₀ := ⌈2*A.p i⌉₊
  have hp' : 0 < A.p i := by linarith
  have hl : 2*A.p i ≤ (P₀:ℝ) := Nat.le_ceil _
  have hm : (P₀:ℝ) ≤ 3*A.p i := by
    have he : (P₀:ℝ) < 2*A.p i+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨P₀,(3*(Nat.log 2 (A.Y i)+1))^2*P₀,?_,?_,?_,le_rfl,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ P₀ by linarith)
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp 2
    have hx : (P₀:ℝ) ≤ A.Y i := by
      linarith only [hm,hs,hp,mul_le_mul_of_nonneg_right hh hp'.le]
    exact_mod_cast hx
  · intro q hq
    exact Nat.cast_le.mp (((hb q).mp hq).2.2.le.trans hl)
  rw [pow_one,height] at h₁ h₂
  push_cast at h₁ h₂ ⊢
  exact estimate hd hp' (Nat.cast_nonneg _) (Nat.cast_nonneg j) (by simp) hm h₁ h₂ h₃
end
end Liouville.Coeff
