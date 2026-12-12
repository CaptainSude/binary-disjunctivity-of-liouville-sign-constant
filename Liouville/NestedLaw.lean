import Liouville.WidthRoom
import Liouville.SlidingLaw
namespace Liouville.Fit
open Filter Residues Sliding Interval
noncomputable section
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ → Set Row} {m : ℕ}

structure NestedLaw (S : ∀ a, Scheme X (T a) m) : Prop where
  inverse : ∀ ζ : ℝ, 0 < ζ → ∃ c ρ, 0 < ρ ∧
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, ((S a).tiles n).Inverse c 1 ζ ρ
  patch : ∀ c e, 0 < e → ∃ d,
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, ((S a).tiles n).Patch c (X n) (T a d n) 1 e
  grows : Tendsto X atTop atTop
  intervals : ∀ d, ∃ (O : OrbitClass) (a b : ℝ) (i : ℕ → ℕ),
    ShortIntervals O ∧ 0 < a ∧ 0 < b ∧ Tendsto i atTop atTop ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ g ∈ T j d n, O.onTiles (width a b (i j+1) (X n)) g

theorem NestedLaw.sliding {S : ∀ a, Scheme X (T a) m}
    (h : NestedLaw S) : SlidingLaw S := by
  refine ⟨h.inverse,h.patch,?_⟩
  intro d
  obtain ⟨O,a,b,i,ho,ha,hb,hi,hg⟩ := h.intervals d
  refine ⟨O,ho,?_⟩
  intro e he k
  filter_upwards [hi.eventually (width_room ha hb k),hg] with j hj hj'
  have hl : Tendsto (positiveLen (2*a)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _)
      (tendsto_nat_floor_atTop.comp (radius_grows (by positivity : 0 < 2*a)))
  filter_upwards [hj',h.grows.eventually hj,h.grows.eventually
    (width_narrow ha hb (i j+1) zero_lt_one (half_pos he)),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hl.comp h.grows)).eventually
      (eventually_ge_atTop (1/e))] with n hn hr hs hl'
  refine ⟨_,_,width_pos a b (i j+1) (X n),width_pos a b (i j) (X n),
    Nat.le_of_dvd (width_pos _ _ _ _) (nested _ _ (Nat.le_succ _) _),?_,?_,hr,hn⟩
  · have hh := (div_le_iff₀ he).mp hl'
    change 1 ≤ (positiveLen (2*a) (X n):ℝ)*e at hh
    rw [width,width,pow_succ,← Nat.mul_assoc,Nat.cast_mul _ (positiveLen (2*a) (X n)), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hh
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_right (harm_lower ((S j).large n)) he.le
  linarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (X n:ℝ)+1)]

end
end Liouville.Fit
