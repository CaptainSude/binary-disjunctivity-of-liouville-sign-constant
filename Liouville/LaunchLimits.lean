import Liouville.LaunchStage
import Liouville.LaunchGrowth
import Liouville.LaunchRare
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit NilCatalog Residues.Cyclic
noncomputable section
variable {U : Scales} {φ : ℕ → ℕ} {F : Set Row} {d q : ℕ} {η δ : ℝ}

theorem limits {S Q : ℕ → Finset ℕ} {p : ℕ → ℝ} {a : ℝ}
    (pnt : PrimeAsymptotics) (ht : Tendsto φ atTop atTop) (hl : Lower d)
    (hs : ∀ᶠ i in atTop, Spectrum.Selected F (S i) η (U.X (φ i)) (U.H (φ i)) a (1/10) (p i) (Q i))
    (hb : Spectrum.Bands (fun i => (height (U.X (φ i)) (U.H (φ i)):ℝ)) p Q)
    (he : 0 < η) (hd : 0 < δ) (hq : 0 < q) (k N : ℕ) (L : Finset (Test d)) :
    ∀ᶠ i in atTop, let X := U.X (φ i); let H := U.H (φ i)
      (p i)^3 ≤ height X H ∧ (p i)^10 ≤ length H ∧ (height X H:ℝ)*H ≤ X ∧
      (X:ℝ) ≤ 100*height X H*H ∧ 1 ≤ η*δ*size X H ∧ band (p i) (Q i) ∧
      10 ≤ (H:ℝ)/p i ∧ 10 ≤ size X H ∧ N ≤ span H (p i) ∧
      2*(k:ℝ) ≤ (η*δ/q)/1000*(Q i).card ∧ Outside L X H (p i) (η*δ/q) := by
  have hc : Tendsto (fun i => ((Q i).card:ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (Tower.band_card pnt hb)
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hb.1)
  have hh : Tendsto (fun i => U.H (φ i)) atTop atTop := U.long.comp ht
  have hp : ∀ᶠ i in atTop, (1 ≤ p i ∧ (p i)^10 ≤ U.H (φ i)) ∧ band (p i) (Q i) := by
    filter_upwards [hs,hb.1.eventually (eventually_ge_atTop 1),
      hc.eventually (eventually_gt_atTop 0),hh.eventually (eventually_gt_atTop 0)]
      with i hi hp hQ hH
    have hn : (Q i).Nonempty := card_pos.mp (Nat.cast_pos.mp hQ)
    obtain ⟨r,hr⟩ := hn
    have hr' := ((hi.2.1 r).mp hr).2.1.trans (hi.2.2.1 r hr).2
    exact ⟨⟨hp,prime_power hH hp hr'⟩,zero_lt_one.trans_le hp,⟨r,hr⟩,hi.2.1⟩
  have hr := rare ht (hp.mono (fun _ hi => hi.1)) hl L (by positivity : 0 < η*δ/q/4)
  obtain ⟨hg,_,hg'⟩ := sizes (U:=U) ht
  have hx := hg.const_mul_atTop (mul_pos he hd)
  have hk := hc.const_mul_atTop (by positivity : 0 < η*δ/q/1000)
  filter_upwards [hp,hr,hg',hh.eventually (eventually_ge_atTop 100),
    hh.eventually (eventually_ge_atTop (N^2)),hx.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop 10),hk.eventually (eventually_ge_atTop (2*(k:ℝ)))]
    with i hi hr hg hH hn hx ht hk
  obtain ⟨⟨h₁,h₂⟩,hb⟩ := hi
  obtain ⟨_,h₃,h₄,_,_,h₅⟩ := hg
  obtain ⟨h₆,h₇,h₈⟩ := prime_limits hH h₁ h₂
  have hspan := (span_square (show 5 ≤ U.H (φ i) by omega) h₁ h₂).1
  exact ⟨h₇.trans h₅,h₈,h₃,h₄,hx,hb,h₆,ht,
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hn.trans hspan),hk,hr⟩
end
end Liouville.Launch
