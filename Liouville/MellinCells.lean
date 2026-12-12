import Liouville.RelativeEnergy
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
local instance period32 : Fact (0 < (32:ℝ)) := ⟨by norm_num⟩
abbrev Torus := AddCircle (32:ℝ)
variable {X H x p m q : ℕ} {u P : ℝ}

def pos (X : ℕ) (t : ℝ) := Real.log (t/X)
def cell (X x : ℕ) := Set.Icc (pos X (x+1/4)) (pos X (x+1/2))
def ratio (X H : ℕ) (u : ℝ) := 1 + u*(H/X:ℝ)
def kernel (X H : ℕ) (u : ℝ) :=
  Spectrum.project 32 (Set.Icc (-Real.log (ratio X H u)) 0)
def box (X x : ℕ) := Spectrum.project 32 (cell X x)

theorem ratio_bounds (hh : H ≤ X) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ratio X H u ∈ Set.Icc (1:ℝ) 2 := by
  have ht : (H:ℝ)/X ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hh) (by positivity)
  have hl := mul_nonneg hu.1 (show 0 ≤ (H:ℝ)/X by positivity)
  have hr := mul_le_one₀ hu.2 (by positivity) ht
  unfold ratio
  constructor <;> linarith

theorem facts (hx : x ∈ Ico X (2*X)) :
    0 < (X:ℝ) ∧ (X:ℝ) ≤ x ∧ (x:ℝ)+1 ≤ 2*X := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  exact ⟨by exact_mod_cast (show 0 < X by omega),by exact_mod_cast hl,
    by exact_mod_cast (show x+1 ≤ 2*X by omega)⟩

theorem pos_le (hp : 0 < (X:ℝ)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pos X a ≤ pos X b ↔ a ≤ b := by
  rw [pos,pos,Real.log_le_log_iff (by positivity) (by positivity),div_le_div_iff_of_pos_right hp]

theorem cell_inside (hx : x ∈ Ico X (2*X)) :
    cell X x ⊆ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hp,hl,hr⟩ := facts hx
  intro t ht
  refine ⟨le_trans (Real.log_nonneg ((one_le_div hp).mpr (by linarith : (X:ℝ) ≤ x+1/4))) ht.1,
    ht.2.trans ?_⟩
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith

theorem inside (hx : x ∈ Ico X (2*X)) : cell X x ⊆ Set.Ioc (-16:ℝ) (-16+32) := by
  intro t ht
  obtain ⟨hl,hu⟩ := cell_inside hx ht
  constructor <;> linarith

theorem box_size (hx : x ∈ Ico X (2*X)) :
    1/(256*X:ℝ) ≤ haarAddCircle.real (box X x) := by
  obtain ⟨hp,hl,hr⟩ := facts hx
  have he := (pos_le (X := X) hp (a := x+1/4) (b := x+1/2) (by positivity) (by positivity)).mpr
    (by linarith)
  rw [box,project_mass (show IsCompact (cell X x) from isCompact_Icc) (inside hx),cell,
    Real.volume_real_Icc_of_le he]
  have hg := Mertens.log_ratio (by positivity : 0 < (x:ℝ)+1/2) (by positivity : 0 < (x:ℝ)+1/4)
  unfold pos at *
  rw [Real.log_div (by positivity) hp.ne',Real.log_div (by positivity) hp.ne'] at he ⊢
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*(X:ℝ)-(x+1/2) by linarith)]

end
end Liouville.Mellin
