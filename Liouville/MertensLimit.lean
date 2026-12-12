import Liouville.MertensStep
namespace Liouville.Mertens
open Finset Residues Filter Topology
noncomputable section

theorem converges : ∃ c : ℝ, Tendsto B atTop (𝓝 c) := by
  have hm : Monotone (fun n : ℕ => B (n+2)) :=
    monotone_nat_of_le_succ fun n => (step (show 2 ≤ n+2 by omega)).1
  have ha : Antitone (fun n : ℕ => B (n+2) + 7/L (n+2)) := by
    apply antitone_nat_of_succ_le
    intro n
    change B (n+2+1) + 7/L (n+2+1) ≤ _
    simp only [div_eq_mul_inv]
    have hh := (step (show 2 ≤ n+2 by omega)).2
    simp only [div_eq_mul_inv] at hh
    linarith
  have hb : BddAbove (Set.range (fun n : ℕ => B (n+2))) := by
    refine ⟨B (0+2) + 7/L (0+2),?_⟩
    rintro _ ⟨n,rfl⟩
    have hp := log_pos (show 2 ≤ n+2 by omega)
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 7/L (n+2))).trans (ha (Nat.zero_le n))
  exact ⟨_,(tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciSup hm hb)⟩

theorem large : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem correction :
    Tendsto (fun n => (W n - L n + 4)/L n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (7:ℝ))).div_atTop large)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (by linarith [lower (show 1 ≤ n by omega)]) (log_pos hn).le
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply div_le_div_of_nonneg_right _ (log_pos hn).le
  linarith [upper (show 1 ≤ n by omega),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem nat_limit : ∃ c : ℝ, Tendsto (fun n => R n - Real.log (L n)) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := converges
  exact ⟨c,by simpa only [B,sub_add_cancel,add_zero] using hc.add correction⟩

theorem floor_change :
    Tendsto (fun x : ℝ => Real.log (Real.log x) - Real.log (L ⌊x⌋₊)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (large.comp ht))
  · filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 0] with x hn hx
    have hp := log_pos hn
    have hl : L ⌊x⌋₊ ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hx)
    exact sub_nonneg.mpr (Real.log_le_log hp hl)
  filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 0] with x hn hx
  have hp := log_pos hn
  have hl : L ⌊x⌋₊ ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hx)
  have hu : Real.log x ≤ L (⌊x⌋₊+1) := by
    have hx' := (show 0 < (⌊x⌋₊:ℝ) by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)).trans_le
      (Nat.floor_le hx)
    apply Real.log_le_log hx'
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one x).le
  apply (le_div_iff₀ hp).mpr
  linarith [log_ratio hp (hp.trans_le hl),(log_step hn).2]

theorem mertens : MertensInput := by
  obtain ⟨c,hc⟩ := nat_limit
  have ht := (hc.comp (tendsto_nat_floor_atTop (α := ℝ))).sub floor_change
  rw [sub_zero] at ht
  refine ⟨c,ht.congr (fun x => ?_)⟩
  change R ⌊x⌋₊ - Real.log (L ⌊x⌋₊) - _ = R ⌊x⌋₊ - _
  ring

end
end Liouville.Mertens
