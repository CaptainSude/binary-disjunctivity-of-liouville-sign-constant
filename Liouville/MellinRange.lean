import Liouville.MellinSandwich
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

def mids (X J : ℕ) := (Ioc 0 (4*X)).filter fun n => X ≤ 2*J*n ∧ J*n ≤ 4*X
def window (X H x : ℕ) (u : ℝ) (p : ℕ) := Ioc (x/p) ((x+width X H x u)/p)
open scoped Classical
def sampled (X H J : ℕ) (u : ℝ) (s : Torus) (p : ℕ) :=
  (mids X J).filter fun m => sensed X H u s (p*m)

variable {J : ℕ} {s : ℝ}

theorem prod_range (hp : J ≤ p ∧ p ≤ 2*J) (hm : m ∈ mids X J) :
    X ≤ 2*(p*m) ∧ p*m ≤ 8*X := by
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hm
  have hh := Nat.mul_le_mul_right m hp.1
  have hu := Nat.mul_le_mul_right m hp.2
  rw [Nat.mul_assoc] at hl hu
  omega

theorem squeeze (hx : x ∈ Ico X (2*X)) (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ cell X x) (hp : J ≤ p ∧ p ≤ 2*J) (hp' : 0 < p) :
    window X H x u p ⊆ sampled X H J u ↑s p ∧
    sampled X H J u ↑s p ⊆ insert ((x+width X H x u+1)/p) (window X H x u p) := by
  constructor
  · intro m hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
    rw [Nat.div_lt_iff_lt_mul hp',mul_comm] at hl
    rw [Nat.le_div_iff_mul_le hp',mul_comm] at hr
    have h₁ : x+width X H x u ≤ 4*X := by
      have ht := (round_bounds (x := x) (X := X) (H := H) hu).1
      have hw := mul_le_mul_of_nonneg_left (ratio_bounds hh hu).2 (Nat.cast_nonneg (α := ℝ) x)
      exact_mod_cast (show (x:ℝ)+width X H x u ≤ 4*X by linarith [(facts hx).2.2])
    have h₂ := (mem_Ico.mp hx).1.trans_lt hl
    have ha : p*m ≤ 2*J*m := Nat.mul_le_mul_right m hp.2
    have hb : J*m ≤ p*m := Nat.mul_le_mul_right m hp.1
    have hc : m ≤ p*m := Nat.le_mul_of_pos_left m hp'
    have hd : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hl)
    have he : m ∈ mids X J := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,by omega⟩,by omega,by omega⟩
    have hv := prod_range hp he
    exact mem_filter.mpr ⟨he,(sandwich hx hh hu hs hv.1 hv.2).1 (mem_Ioc.mpr ⟨hl,hr⟩)⟩
  intro m hm
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  have hv := prod_range hp ha
  obtain ⟨hl,hr⟩ := mem_Ioc.mp ((sandwich hx hh hu hs hv.1 hv.2).2 hb)
  rw [mem_insert,window,mem_Ioc,Nat.div_lt_iff_lt_mul hp',Nat.le_div_iff_mul_le hp',
    mul_comm m p]
  by_cases h : p*m ≤ x+width X H x u
  · exact Or.inr ⟨hl,h⟩
  left
  rw [show x+width X H x u+1 = p*m by omega,Nat.mul_div_cancel_left m hp']

end
end Liouville.Mellin
