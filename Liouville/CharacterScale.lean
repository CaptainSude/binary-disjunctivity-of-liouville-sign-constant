import Liouville.CharacterCount
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}

theorem div_large {X : ℕ → ℕ} (h : Tendsto X atTop atTop) (hd : 0 < d) :
    Tendsto (fun n => X n/d) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (h.eventually (eventually_ge_atTop (b*d))).mono fun _ h' =>
    (Nat.le_div_iff_mul_le hd).mpr h'

def shrink (A : Scales) (hd : 0 < d) : Scales := by
  have hx := div_large A.large hd
  have hh := div_large A.long hd
  apply A.transfer _ _ hx hh
  filter_upwards [hx.eventually (eventually_ge_atTop (2*d)),
    hh.eventually (eventually_ge_atTop (2*d))] with n h₁ h₂
  exact ⟨divide_scale hd h₁,(Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) _),
    divide_scale hd h₂,(Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) _)⟩

def Mean (f : ℝ → ℕ → ℂ) :=
  ∀ (A : Scales) (D : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∀ v : ℝ, |v| ≤ (A.X n:ℝ)^D → total (f v) (A.X n) (A.H n) ≤ ε*A.X n*A.H n

theorem Mean.double {f : ℝ → ℕ → ℂ} (h : Mean f) (A : Scales) (D : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : ℝ, |v| ≤ (A.X n:ℝ)^D →
      total (f v) (A.X n) (A.H n) + total (f v) (2*A.X n) (A.H n) ≤ ε*A.X n*A.H n := by
  filter_upwards [h A D (ε/3) (by positivity),
    h (A.dyad (k := 1) (r := 2) one_pos (by decide)) D (ε/3) (by positivity)] with n h₁ h₂
  intro v hv
  have hh : |v| ≤ ((2*A.X n:ℕ):ℝ)^D := hv.trans (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (show A.X n ≤ 2*A.X n by omega)) _)
  simp only [Scales.dyad,Scales.transfer,Nat.div_one] at h₂
  apply (add_le_add (h₁ v hv) (h₂ v hh)).trans
  push_cast
  exact le_of_eq (by ring)

theorem Mean.inflate (h : Mean (select q r)) (hd : 0 < d) : Mean (select (d*q) (d*r)) := by
  intro A D ε he
  have hx := div_large A.large hd
  filter_upwards [h.double (shrink A hd) (2*D) (half_pos he),
    hx.eventually (eventually_ge_atTop (2*d)),
    (tendsto_natCast_atTop_atTop.comp A.long).eventually (eventually_ge_atTop (2/ε))]
    with n hh hu hl
  intro v hv
  have hm : |v| ≤ ((A.X n/d:ℕ):ℝ)^(2*D) := by
    rw [pow_mul]
    exact hv.trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast divide_scale hd hu) _)
  have hy : 2 ≤ A.X n/d := le_trans (by omega : 2 ≤ 2*d) hu
  apply (total_div hd hy q r _ v).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (hh v hm) (Nat.cast_nonneg d)) le_rfl).trans
  change 2/ε ≤ (A.H n:ℝ) at hl
  rw [div_le_iff₀ he] at hl
  have he' : (d:ℝ)*(ε/2*((A.X n/d:ℕ):ℝ)*((A.H n/d:ℕ):ℝ)) ≤ ε/2*A.X n*A.H n := by
    rw [show (d:ℝ)*(ε/2*((A.X n/d:ℕ):ℝ)*((A.H n/d:ℕ):ℝ)) =
      ε/2*((A.X n/d:ℕ):ℝ)*(((A.H n/d:ℕ):ℝ)*d) by ring]
    gcongr
    · exact Nat.div_le_self _ _
    · exact_mod_cast Nat.div_mul_le_self _ _
  change (d:ℝ)*(ε/2*((A.X n/d:ℕ):ℝ)*((A.H n/d:ℕ):ℝ)) + A.X n ≤ _
  linarith only [he',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (A.X n))]

end
end Liouville.Characters
