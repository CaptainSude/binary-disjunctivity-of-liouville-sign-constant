import Liouville.MellinEnergy
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

theorem window_bound (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1) (k : ℤ) :
    ‖Spectrum.coeff (kernel X H u) k‖ ≤ (H:ℝ)/X ∧
    ‖Spectrum.coeff (kernel X H u) k‖ ≤ 2/den k := by
  have hc := ratio_bounds hh hu
  have hn := Real.log_nonneg hc.1
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hc.1)
  have hs : Collision.SimpleSet 1 0 (Set.Icc (-Real.log (ratio X H u)) 0) := by
    refine ⟨?_,{(0,0)},fun _ => -Real.log (ratio X H u),fun _ => 0,by simp,by simp⟩
    intro t ht
    constructor <;> linarith [ht.1,ht.2,hc.2]
  have h := Spectrum.profile zero_lt_one (T:=32) (by norm_num) hs
  rw [Real.volume_real_Icc_of_le (by linarith),zero_sub,neg_neg] at h
  have hb := h.unit k
  unfold kernel
  constructor
  · unfold ratio at *
    linarith [mul_le_of_le_one_left (show 0 ≤ (H:ℝ)/X by positivity) hu.2]
  · by_cases hk : k = 0
    · subst k
      simp [den]
      linarith [hc.2]
    · simpa using h.high k hk

theorem poly_norm (χ : DirichletCharacter ℂ q) (Q : Finset ℕ) (v : ℝ) :
    ‖poly χ Q v‖ ≤ (Q.card:ℝ) := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s:=Q) (fun p _ => mode_norm χ v p)

def term (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (X H J : ℕ) (u : ℝ) (k : ℤ) :=
  ‖Spectrum.coeff (kernel X H u) k‖^2 *
    (‖poly χ Q (v-spacing*k)‖^2 * ‖poly χ (mids X J) (v-spacing*k)‖^2)

theorem term_bound (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (J : ℕ)
    (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1) (k : ℤ) :
    term χ v Q X H J u k ≤ 64 * (X:ℝ)^2 * (Q.card:ℝ)^2 * decay k := by
  have hm : ((mids X J).card:ℝ) ≤ 4*X := by
    exact_mod_cast (card_le_card (filter_subset _ (Ioc 0 (4*X)))).trans
      (by simp : (Ioc 0 (4*X)).card ≤ 4*X)
  have hd := den_pos k
  unfold term
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (window_bound hh hu k).2 2)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (poly_norm χ Q (v-spacing*k)) 2)
      (pow_le_pow_left₀ (by positivity) ((poly_norm χ _ (v-spacing*k)).trans hm) 2)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans
  unfold decay
  exact le_of_eq (by ring)

end
end Liouville.Mellin
