import Liouville.CharacterSplit
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

theorem room (A : Scales) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < 1/4 ∧ ∀ᶠ i in atTop,
      60/ε^2 < mass (whole (A.H i) a (1/4)) := by
  let B := 60/ε^2+1
  have hp : 0 < B := by unfold B; positivity
  let a := (1/8)*Real.exp (-B)
  have ha : 0 < a := by unfold a; positivity
  have hl : a < 1/8 := mul_lt_of_lt_one_right (by norm_num)
    (Real.exp_lt_one_iff.mpr (by linarith))
  have ht : 60/ε^2 < Real.log (1/8)-Real.log a := by
    unfold a
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    unfold B
    linarith
  refine ⟨a/2,by positivity,by linarith,?_⟩
  filter_upwards [((pool_mass ha hl Mertens.mertens).comp A.long).eventually (lt_mem_nhds ht),
    A.long.eventually (whole_mass (half_pos ha) (by norm_num : (0:ℝ) < 1/8))] with i hu hw
  rw [add_halves,show (1:ℝ)/8+1/8 = 1/4 by norm_num] at hw
  exact lt_of_lt_of_le hu hw

def BandMean :=
  ∀ (A : Scales) (q D : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (a ε : ℝ),
    0 < a → a < 1/4 → 0 < ε → ∀ᶠ i in atTop, ∀ Q ∈ menu (whole (A.H i) a (1/4)),
      ∀ v : ℝ, |v| ≤ (A.X i:ℝ)^D →
      ∑ x ∈ Ico (A.X i) (2*A.X i), ‖bilinear χ v Q (A.H i) x‖ ≤ ε*A.X i*A.H i*mass Q

theorem BandMean.characters (h : BandMean) : CharacterMean := by
  classical
  intro m hm χ A D ε he
  obtain ⟨a,ha,hl,hu⟩ := room A he
  filter_upwards [hu,h A m D hm χ a (ε/2) ha hl (half_pos he),
    A.eventually_le,A.long.eventually (eventually_gt_atTop 0)] with i hi hb hh hn
  intro v hv
  let P := whole (A.H i) a (1/4)
  have hp (p) (h : p ∈ P) := pool_mem.mp (mem_filter.mp h).1
  have hs : P ⊆ Ioc 0 (A.H i) := by
    intro p h
    have ht := (hp p h).2.2.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : 1 ≤ (A.H i:ℝ)) (by norm_num : (1:ℝ)/4 ≤ 1))
    rw [Real.rpow_one] at ht
    exact mem_Ioc.mpr ⟨(hp p h).1.pos,by exact_mod_cast ht⟩
  have hc : P.card ≤ A.X i := (card_le_card hs).trans (by simpa using hh)
  apply from_bands (mode_norm χ v) hh he (P := P) (fun p h => (hp p h).1) hc hi
  intro Q hQ
  have hq (p) (h : p ∈ Q) : Nat.Prime p := by
    have hw : p ∈ (menu P).biUnion id := mem_biUnion.mpr ⟨Q,hQ,h⟩
    rw [menu_union] at hw
    exact (hp p hw).1
  unfold total
  simp_rw [factor χ v hq]
  exact hb Q hQ v hv

end
end Liouville.Characters
