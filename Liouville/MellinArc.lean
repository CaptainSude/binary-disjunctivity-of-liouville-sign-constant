import Liouville.MellinCells
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

theorem boxes (X : ℕ) : (↑(Ico X (2*X)) : Set ℕ).PairwiseDisjoint (box X) := by
  have h {x y : ℕ} (hx : x ∈ Ico X (2*X)) (hy : y ∈ Ico X (2*X)) (hl : x < y) :
      Disjoint (box X x) (box X y) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    have hm : s ∈ cell X y := by
      rw [← restrict_project (inside hy)]
      exact ⟨inside hx hs,t,ht,eq⟩
    have he := (pos_le (facts hx).1 (by positivity : 0 < (y:ℝ)+1/4)
      (by positivity : 0 < (x:ℝ)+1/2)).mp (hm.1.trans hs.2)
    linarith [show (x:ℝ)+1 ≤ y by exact_mod_cast hl]
  intro x hx y hy hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact h hx hy hl
  exact (h hy hx hl).symm

theorem in_kernel {s z c : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (-1:ℝ) 7) (hc : c ∈ Set.Icc (1:ℝ) 2) :
    (↑s - ↑z : Torus) ∈ Spectrum.project 32 (Set.Icc (-Real.log c) 0) ↔
      z ≤ s + Real.log c ∧ s ≤ z := by
  have ht : Set.Icc (-Real.log c) 0 ⊆ Set.Ioc (-16:ℝ) (-16+32) := by
    intro a h
    have he := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hc.1)
    constructor <;> linarith [hc.2,h.1,h.2]
  have hu : s-z ∈ Set.Ioc (-16:ℝ) (-16+32) := by
    constructor <;> linarith [hs.1,hs.2,hz.1,hz.2]
  rw [← AddCircle.coe_sub]
  change s-z ∈ ((↑) : ℝ → Torus) ⁻¹' Spectrum.project 32 _ ↔ _
  have hh := restrict_project ht
  have eq := Set.ext_iff.mp hh (s-z)
  rw [Set.mem_inter_iff,and_iff_right hu,Set.mem_Icc] at eq
  rw [eq]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem position_bound {t : ℝ} (hp : 0 < (X:ℝ)) (hl : (X:ℝ) ≤ 2*t) (hr : t ≤ 8*X) :
    pos X t ∈ Set.Icc (-1:ℝ) 7 := by
  have ht : 0 < t := by linarith
  unfold pos
  constructor
  · have he := Real.log_le_sub_one_of_pos (div_pos hp ht)
    rw [Real.log_div hp.ne' ht.ne'] at he
    rw [Real.log_div ht.ne' hp.ne']
    linarith [(div_le_iff₀ ht).mpr hl]
  apply (Real.log_le_sub_one_of_pos (div_pos ht hp)).trans
  linarith [(div_le_iff₀ hp).mpr hr]

end
end Liouville.Mellin
