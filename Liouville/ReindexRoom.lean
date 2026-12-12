import Liouville.RawBridge
namespace Liouville.Interval
open Filter Residues
noncomputable section
variable {d x : ℕ} {a b : ℝ}

def ReindexRoom (a b : ℝ) (d : ℕ) := Room a (b - 8*a) d

theorem reindex_choice (d : ℕ) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ 8*a < 1 ∧ 9*a ≤ b ∧ ReindexRoom a b d := by
  let c : ℝ := (((2:ℕ)^d + 1 : ℕ):ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  let a := min (1/16) (b/(8*c+9))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have h : a*(8*c+9) ≤ b := (le_div_iff₀ (by positivity : 0 < 8*c+9)).mp (min_le_right _ _)
  have hu : a ≤ 1/16 := min_le_left _ _
  refine ⟨a,ha,by linarith,by nlinarith,?_⟩
  change a*8*c ≤ b-8*a
  linarith

theorem ReindexRoom.room (h : ReindexRoom a b d) (ha : 0 < a) : Room a b d :=
  le_trans h (by linarith : b-8*a ≤ b)

theorem modulus_square (ha : 0 < a) (hx : 1 ≤ Real.log x) (hr : ReindexRoom a b d)
    (s : Finset (Band a x)) (f : Assignment s d) :
    modulus s f * strideCap a x ^ 2 ≤ blockLen b x := by
  have h1 : 1 ≤ radius a x := Real.one_le_rpow hx ha.le
  have hcap : (strideCap a x:ℝ) ≤ radius a x ^ 8 := by
    rw [strideCap,Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ h1) (Nat.floor_le (by positivity))
  have hn : 0 < Real.log x := by linarith
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcap 2)
    (Nat.cast_nonneg (modulus s f))).trans
  rw [sq,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (modulus_room s f ha hx hr) (by positivity :
    0 ≤ radius a x ^ 8)).trans_eq
  unfold radius
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
  norm_num
  ring_nf

theorem reindexed_growth (ha : 0 < a) (hr : ReindexRoom a b d) (i K R : ℕ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ∀ s : Finset (Band a x), ∀ f : Assignment s d,
      R * strideCap a x ^ 2 ≤ width a b (i+1) x / modulus s f / K := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1),
    (tendsto_nat_floor_atTop.comp (radius_grows (by positivity : 0 < 2*a))).eventually
      (eventually_ge_atTop (R*K))] with x hx h
  intro s f
  rw [Nat.le_div_iff_mul_le hk,Nat.le_div_iff_mul_le (modulus_pos s f)]
  have hh : R*K ≤ positiveLen (2*a) x := le_trans h (le_max_right _ _)
  calc
    _ = modulus s f * strideCap a x ^ 2 * (R*K) := by ring
    _ ≤ width a b i x * positiveLen (2*a) x :=
      Nat.mul_le_mul ((modulus_square ha hx hr s f).trans (width_base _ _ _ _)) hh
    _ = _ := by rw [width,width,pow_succ,mul_assoc]

end
end Liouville.Interval
