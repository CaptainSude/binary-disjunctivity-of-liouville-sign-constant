import Liouville.MellinOverlap
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

open scoped Classical
variable {J : ℕ}

theorem count (hx : 0 < X) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 < J) (hhj : J ≤ H) (s : Torus) :
    ((sampled X H J u s 1).card:ℝ) ≤ 5*(H:ℝ)/J := by
  let S := sampled X H J u s 1
  suffices h : S.card * J ≤ 5*H by
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  by_cases hs : S.Nonempty
  · let n := S.min' hs
    let m := S.max' hs
    have hmn : n ≤ m := min'_le S m (max'_mem S hs)
    have hc : S.card ≤ m+1-n := by
      have ht : S ⊆ Icc n m := fun t h => mem_Icc.mpr ⟨min'_le S t h,le_max' S t h⟩
      simpa using card_le_card ht
    have ha (t) (h : t ∈ S) : t ∈ mids X J ∧ sensed X H u s t := by
      simpa [S,sampled] using h
    obtain ⟨hma,hmb⟩ := ha m (max'_mem S hs)
    obtain ⟨hna,hnb⟩ := ha n (min'_mem S hs)
    have he := overlap hx hh hu hma hna hmb hnb
    nlinarith [Nat.mul_le_mul_right J (show S.card + n ≤ m+1 by omega)]
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp

theorem singleton_bound (χ : DirichletCharacter ℂ q) (v : ℝ)
    (hx : 0 < X) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 < J) (hhj : J ≤ H) :
    spectral χ v {1} X H J u ≤ (5*(H:ℝ)/J)^2 := by
  rw [← spectral_eq χ v hx (by simp)]
  have he : MemLp (signal χ v {1} X H J u) (↑(2:ℕ)) haarAddCircle := by
    simpa using signal_lp χ v {1} X H J u
  have hi := he.integrable_norm_pow (by decide)
  have hb (s : Torus) : ‖signal χ v {1} X H J u s‖^2 ≤ (5*(H:ℝ)/J)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [signal,sum_singleton,norm_mul,← sum_filter]
    apply (mul_le_of_le_one_left (norm_nonneg _) (mode_norm χ v 1)).trans
    exact (poly_norm χ _ v).trans (count hx hh hu hj hhj s)
  simpa using integral_mono hi (integrable_const ((5*(H:ℝ)/J)^2))
    (show (fun s => ‖signal χ v {1} X H J u s‖^2) ≤ fun _ => (5*(H:ℝ)/J)^2 from hb)

theorem single_poly (χ : DirichletCharacter ℂ q) (v : ℝ) : poly χ {1} v = 1 := by
  simp [poly,mode,wave,twist,Liouville.sign,Liouville.omega]

end
end Liouville.Mellin
