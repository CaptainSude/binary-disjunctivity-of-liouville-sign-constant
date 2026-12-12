import Liouville.SmoothBridge
namespace Liouville.Interval
open Filter Topology Residues
noncomputable section

def positiveLen (b : ℝ) (x : ℕ) := max 1 (blockLen b x)
def width (a b : ℝ) (i x : ℕ) := positiveLen b x * positiveLen (2*a) x ^ i

variable {a b : ℝ} {i j x : ℕ}

theorem len_pos (b : ℝ) (x : ℕ) : 0 < positiveLen b x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem width_pos (a b : ℝ) (i x : ℕ) : 0 < width a b i x :=
  Nat.mul_pos (len_pos _ _) (pow_pos (len_pos _ _) _)

theorem nested (a b : ℝ) (h : i ≤ j) (x : ℕ) : width a b i x ∣ width a b j x :=
  Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h)

theorem width_base (a b : ℝ) (i x : ℕ) : blockLen b x ≤ width a b i x :=
  (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (len_pos (2*a) x) i))

theorem len_le (hb : 0 < b) (hx : 1 ≤ Real.log x) : (positiveLen b x:ℝ) ≤ radius b x := by
  have h : 1 ≤ radius b x := Real.one_le_rpow hx hb.le
  rw [positiveLen,Nat.cast_max,Nat.cast_one]
  exact max_le h (Nat.floor_le (by linarith : 0 ≤ radius b x))

theorem fits_prime (ha : 0 < a) (hx : 1 ≤ Real.log x) (b : ℝ) (i : ℕ) (p : Band a x) :
    width a b (i+1) x ≤ p.val * width a b i x := by
  have he : radius (2*a) x = radius a x ^ 2 := by
    unfold radius
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log x)]
    norm_num [mul_comm]
  have h : positiveLen (2*a) x ≤ p.val := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (len_le (by positivity : 0 < 2*a) hx).trans
    rw [he]
    exact (pow_le_pow_right₀ (Real.one_le_rpow hx ha.le) (by decide : 2 ≤ 4)).trans
      (by change radius a x ^ 4 ≤ (p.val:ℝ); linarith [(logBand_mem.mp p.property).2.1])
  rw [width,pow_succ,← mul_assoc,mul_comm _ (positiveLen (2*a) x)]
  exact Nat.mul_le_mul_right _ h

theorem width_narrow (ha : 0 < a) (hb : 0 < b) (i : ℕ) {R e : ℝ} (hr : 0 < R) (he : 0 < e) :
    ∀ᶠ x : ℕ in atTop, (width a b i x:ℝ)*R ≤ ((x:ℝ)+1)*e := by
  have h := (isLittleO_log_rpow_rpow_atTop (b+2*a*i) (by norm_num : (0:ℝ)<1)).def (div_pos he hr)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually h,(Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop 1)] with x hh hx
  change 1 ≤ Real.log x at hx
  have hp : 0 < Real.log x := by linarith
  simp only [Real.norm_eq_abs,Real.rpow_one,Nat.abs_cast] at hh
  have hw : (width a b i x:ℝ) ≤ (Real.log x)^(b+2*a*i) := by
    rw [width,Nat.cast_mul,Nat.cast_pow,Real.rpow_add hp,Real.rpow_mul_natCast hp.le]
    exact mul_le_mul (len_le hb hx) (pow_le_pow_left₀ (by positivity)
      (len_le (by positivity : 0 < 2*a) hx) _) (by positivity) (Real.rpow_nonneg hp.le _)
  apply (mul_le_mul_of_nonneg_right (hw.trans ((le_abs_self _).trans hh)) hr.le).trans
  rw [mul_right_comm,div_mul_cancel₀ _ hr.ne']
  nlinarith

variable {Y : ℕ → ℕ}

def catalogSchedule (D : Catalog) (hy : Tendsto Y atTop atTop)
    (ha : 0 < a) (hb : 9*a ≤ b) : Schedule a Y where
  D := D
  length i n := width a b i (Y n)
  pos i n := width_pos _ _ _ _
  grows i := tendsto_atTop_mono (fun n => width_base a b i (Y n))
    (tendsto_nat_floor_atTop.comp ((radius_grows (by linarith : 0 < b)).comp hy))
  long i := (hy.eventually (stride_room ha hb)).mono fun n hn => hn.trans (width_base _ _ _ _)
  narrow i _ _ hr he := hy.eventually (width_narrow ha (by linarith : 0 < b) i hr he)

end
end Liouville.Interval
