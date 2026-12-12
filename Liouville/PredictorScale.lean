import Liouville.Realign
namespace Liouville
open Filter Topology Residues
noncomputable section

theorem stride_room {a b : ℝ} (ha : 0 < a) (hab : 9*a ≤ b) :
    ∀ᶠ x : ℕ in atTop, strideCap a x * blockLen a x ≤ blockLen b x := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with x hx
  have hr : 1 ≤ radius a x := Real.one_le_rpow hx ha.le
  have hp : 0 ≤ radius a x := by linarith
  apply Nat.le_floor
  rw [Nat.cast_mul,strideCap,Nat.cast_max,Nat.cast_one]
  have hu : max (1:ℝ) (⌊radius a x ^ 8⌋₊:ℝ) ≤ radius a x ^ 8 :=
    max_le (one_le_pow₀ hr) (Nat.floor_le (by positivity))
  apply (mul_le_mul hu (Nat.floor_le hp) (by positivity) (by positivity)).trans
  rw [← pow_succ,radius,← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log x)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)

theorem log_path_bound {D R M x : ℕ} (hd : 0 < D) (hr : 0 < R) (hx : 0 < x)
    (h : x < 2^(D*(2*M)^R)) : Real.log x ≤ ((D:ℝ)*(2*M))^R := by
  have hh := Real.log_lt_log (show 0 < (x:ℝ) by positivity)
    (show (x:ℝ) < ((2:ℝ)^(D*(2*M)^R)) by exact_mod_cast h)
  rw [Real.log_pow] at hh
  push_cast at hh
  apply hh.le.trans
  rw [mul_pow (D:ℝ)]
  have he : (D:ℝ) ≤ (D:ℝ)^R := by
    simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ D by exact_mod_cast hd) (show 1 ≤ R from hr))
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right (by positivity) hl).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

theorem Residues.GoodPath.shorter {k : ℕ} {w : Fin k → Bit} {ε : ℝ} {P : ℕ → ℕ}
    (h : GoodPath w ε P) :
    ∃ b : ℝ, 0 < b ∧ ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      0 < blockLen b x ∧ (blockLen b x:ℝ) ≤ (P x:ℝ)*η := by
  obtain ⟨D,R,hd,hr,hp⟩ := h
  let b := 1/(2*(R:ℝ))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,fun η he => ?_⟩
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun x => blockLen b x) atTop atTop :=
    tendsto_nat_floor_atTop.comp (radius_grows hb)
  have hv := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  filter_upwards [hp,hl.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
    hu.eventually (eventually_gt_atTop 0),hv.eventually (eventually_ge_atTop (2*D/η))]
      with x hx hlog h0 h1 h2
  refine ⟨h1,?_⟩
  have hpos : 0 < (blockLen b x:ℝ) := by exact_mod_cast h1
  have hh : (blockLen b x:ℝ)^2 ≤ D*(2*(P x:ℝ)) := by
    apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
    apply le_trans _ (log_path_bound hd hr h0 hx.2.1)
    rw [← pow_mul]
    have hl' : 0 ≤ Real.log x := by linarith
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (show 0 ≤ radius b x from Real.rpow_nonneg hl' _)) _).trans
    rw [radius,← Real.rpow_mul_natCast hl',show b*((2*R:ℕ):ℝ) = 1 by
      unfold b; push_cast; field_simp,Real.rpow_one]
  change 2*(D:ℝ)/η ≤ (blockLen b x:ℝ) at h2
  rw [div_le_iff₀ he] at h2
  apply le_of_mul_le_mul_left _ hpos
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (P x))]

end
end Liouville
