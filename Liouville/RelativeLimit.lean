import Liouville.RelativeMean
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

theorem room_divisor (A : Scales) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, (A.H n:ℝ)^((1:ℝ)/4) ≤ A.H n / (k:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
    (tendsto_natCast_atTop_atTop.comp A.long)
  filter_upwards [ht.eventually (eventually_ge_atTop (k:ℝ)),
    A.long.eventually (eventually_gt_atTop 0)] with n hh hn
  have hp : 0 < (A.H n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (A.H n:ℝ)^((1:ℝ)/4))).trans
  simp only [Function.comp_apply,← Real.rpow_add hp]
  norm_num

theorem RelativeMean.bands (h : RelativeMean) : BandMean := by
  classical
  intro A m D hm χ a ε ha hl he
  obtain ⟨k,hk⟩ := exists_nat_gt (8/ε)
  have hd : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hk)
  have hu : ∀ᶠ i in atTop, ∀ j : Fin (k+1), ∀ Q ∈ menu (whole (A.H i) a (1/4)),
      ∀ v : ℝ, |v| ≤ (A.X i:ℝ)^D →
        ∑ x ∈ Ico (A.X i) (2*A.X i), rel χ v Q (A.X i) (A.H i) (j.val/(k:ℝ)) x ≤
          ε/2/((k:ℝ)+1)*A.X i*A.H i*mass Q := by
    apply eventually_all.mpr
    intro j
    apply h A m D hm χ a _ _ ha hl (by positivity)
    exact ⟨by positivity,(div_le_one (by positivity : 0 < (k:ℝ))).mpr
      (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
  filter_upwards [hu,room_divisor A hd,A.long.eventually (eventually_ge_atTop k)] with i hi hr hh
  intro Q hQ v hv
  apply integrate_grid χ v he hd hk.le hh
  · intro p hp
    have hw : p ∈ (menu (whole (A.H i) a (1/4))).biUnion id := mem_biUnion.mpr ⟨Q,hQ,hp⟩
    rw [menu_union] at hw
    obtain ⟨h₁,_,h₂⟩ := pool_mem.mp (mem_filter.mp hw).1
    exact ⟨h₁,h₂.trans hr⟩
  exact fun j hj => hi ⟨j,mem_range.mp hj⟩ Q hQ v hv

end
end Liouville.Characters
