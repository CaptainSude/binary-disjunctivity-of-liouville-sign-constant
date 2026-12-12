import Liouville.SpectrumBands
namespace Liouville.Sieve
open Finset Filter Topology Residues Fit Sliding
noncomputable section

def WholeSeed (F : Set Row) (S : Finset ℕ) (η : ℝ) (X H : ℕ) (a b : ℝ) :=
  ∃ D : Packet S η, D.X = X ∧ D.H = H ∧ D.menu = menu (whole H a b) ∧
    (∃ j, ∀ p : ℕ, p ∈ D.chosen ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1)) ∧
    (∀ x ∈ S, D.row x ∈ F) ∧
    (∀ p ∈ D.chosen, (H:ℝ)^a < p ∧ (p:ℝ) ≤ (H:ℝ)^b) ∧
    η/16*S.card*D.chosen.card < (D.selected.card:ℝ) ∧
    ∀ e ∈ D.selected, η/4*H*(1/(e.2:ℝ)) < |D.down e.1 e.2|

theorem whole_seed {F : Set Row} (hf : ∀ f ∈ F, ∀ i, |f i| ≤ 1) {S : Finset ℕ}
    {A : Scales} {i : ℕ} {η δ a b : ℝ} (he : 0 < η) (hd : 0 < δ)
    (hm : Many A F η δ i S) (hh : 0 < A.H i) (hx : A.H i ≤ A.X i) (hb : b ≤ 1)
    (ht : 60/(η*δ)^2 < mass (whole (A.H i) a b)) : WholeSeed F S η (A.X i) (A.H i) a b := by
  classical
  let P := whole (A.H i) a b
  have hp (p) (h : p ∈ P) : 0 < p ∧ p ≤ A.H i := by
    obtain ⟨hu,_,hl⟩ := pool_mem.mp (mem_filter.mp h).1
    have h₁ : (1:ℝ) ≤ A.H i := by exact_mod_cast hh
    have h₂ := hl.trans (Real.rpow_le_rpow_of_exponent_le h₁ hb)
    rw [Real.rpow_one] at h₂
    exact ⟨hu.pos,by exact_mod_cast h₂⟩
  have hc : P.card ≤ A.X i := by
    have hs : P ⊆ Ioc 0 (A.H i) := fun p h => mem_Ioc.mpr (hp p h)
    simpa using (card_le_card hs).trans (show (Ioc 0 (A.H i)).card ≤ A.X i by simpa)
  choose! f hu hg using hm.2.2
  let D : Packet S η := ⟨A.X i,A.H i,hh,hx,hm.1,f,fun x h => hf _ (hu x h),
    he,fun x h => (hg x h).le,menu P,menu_separate P,
    by rw [menu_union]; exact fun _ h => (pool_mem.mp (mem_filter.mp h).1).1,
    menu_dyadic hp,by rw [menu_union]; exact enough (hh.trans_le hx) he hd hm.2.1.le hc ht⟩
  refine ⟨D,rfl,rfl,rfl,closed_band D.chosen_mem,hu,?_,D.selected_size,fun _ h => D.selected_corr h⟩
  intro p h
  have hh' : p ∈ (menu P).biUnion id := mem_biUnion.mpr ⟨_,D.chosen_mem,h⟩
  rw [menu_union] at hh'
  exact (pool_mem.mp (mem_filter.mp hh').1).2

def WholeSeeded (F : Set Row) (A : Scales) (φ : ℕ → ℕ) (S : ℕ → Finset ℕ) (η : ℝ) :=
  ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ a : ℝ, 0 < a ∧ a < b ∧
    ∀ᶠ i in atTop, WholeSeed F (S i) η (A.X (φ i)) (A.H (φ i)) a b

theorem make_whole_seeds (hm : MertensInput) {F : Set Row} (hf : ∀ f ∈ F, ∀ i, |f i| ≤ 1)
    {A : Scales} {η δ : ℝ} {φ : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (he : 0 < η) (hd : 0 < δ) (hφ : Tendsto φ atTop atTop)
    (hs : ∀ n, Many A F η δ (φ n) (S n)) : WholeSeeded F A φ S η := by
  intro b hb hb'
  let B := 60/(η*δ)^2+1
  have hp : 0 < B := by unfold B; positivity
  let a := (b/2)*Real.exp (-B)
  have ha : 0 < a := by unfold a; positivity
  have hb2 : 0 < b/2 := by positivity
  have hl : a < b/2 := mul_lt_of_lt_one_right hb2 (Real.exp_lt_one_iff.mpr (by linarith))
  have ht : 60/(η*δ)^2 < Real.log (b/2)-Real.log a := by
    unfold a
    rw [Real.log_mul hb2.ne' (Real.exp_pos _).ne',Real.log_exp]
    unfold B
    linarith
  refine ⟨a/2,by positivity,by linarith,?_⟩
  have hH := A.long.comp hφ
  filter_upwards [hH.eventually (eventually_gt_atTop 0),hφ.eventually A.eventually_le,
    ((pool_mass ha hl hm).comp hH).eventually (lt_mem_nhds ht),hH.eventually (whole_mass (show 0 < a/2 by positivity) hb2)] with i hi hx hu hw
  rw [add_halves,add_halves] at hw
  exact whole_seed hf he hd (hs i) hi hx hb' (lt_of_lt_of_le hu hw)

end
end Liouville.Sieve
