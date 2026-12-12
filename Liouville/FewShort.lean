import Liouville.FewCover
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

theorem peak_le {O : OrbitClass} {H x : ℕ} {t : ℝ} (hh : 0 < H) (ht : 0 ≤ t)
    (h : ∀ f ∈ O.family, |localSum H x f| ≤ t*H) : peak O H (x+1) ≤ t := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · exact ht
  dsimp only
  rw [abs_div,abs_of_pos (by positivity : 0 < (H:ℝ)),div_le_iff₀ (by positivity)]
  simpa only [localSum,← Fin.sum_univ_eq_sum_range] using h f hf

theorem peak_unit (O : OrbitClass) {H : ℕ} (hh : 0 < H) (x : ℕ) :
    peak O H (x+1) ≤ 1 := by
  apply peak_le hh zero_le_one
  intro f hf
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [abs_mul,Residues.sign_abs] using sum_le_sum (s := range H) fun i _ => O.bounded _ hf i

theorem Few.short {O : OrbitClass} (h : Few O.family) : ShortIntervals O := by
  classical
  intro X H hx hh hs hl
  let A : Scales := ⟨X,H,hx,hh,hs,hl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le
      (div_nonneg (sum_nonneg fun _ _ => (peak_spec O _).1 _) (by positivity))
  intro ε he
  have hp : 0 < ε/3 := by positivity
  filter_upwards [h.count A hp hp,hx.eventually (eventually_gt_atTop 0),
    hh.eventually (eventually_gt_atTop 0)] with n hn hx' hh'
  let S := (Ico (X n) (X n+X n)).filter (Hit O.family (H n) (ε/3))
  have hc : (S.card:ℝ) ≤ ε/3*X n := hn S (filter_subset _ _) fun _ hy => (mem_filter.mp hy).2
  have ht (x : ℕ) (hmem : x ∈ Ico (X n) (X n+X n)) :
      peak O (H n) (x+1) ≤ ε/3 + (if x ∈ S then 1 else 0) := by
    split
    · exact (peak_unit O hh' x).trans (le_add_of_nonneg_left hp.le)
    next hno =>
      rw [add_zero]
      exact peak_le hh' hp.le fun f hf => le_of_not_gt fun hgt =>
        hno (mem_filter.mpr ⟨hmem,f,hf,hgt⟩)
  rw [ordinary,div_lt_iff₀ (by positivity : 0 < (X n:ℝ))]
  apply (sum_le_sum ht).trans_lt
  rw [sum_add_distrib,← sum_filter,show (Ico (X n) (X n+X n)).filter (· ∈ S) = S by
    ext x; simp [S],sum_const,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,
    nsmul_eq_mul,mul_one]
  nlinarith [show 0 < (X n:ℝ) by positivity]

end
end Liouville.Sliding
