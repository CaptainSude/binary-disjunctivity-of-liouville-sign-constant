import Liouville.OrbitBridge
namespace Liouville.Residues.Cyclic
open Finset Generated
noncomputable section
variable {d : ℕ}
abbrev Table (d : ℕ) := (Fin d → Bool) → Label

def gap (x y : Fin d → ℝ) := ∑ i, |x i-y i|

theorem gap_triangle (x y z : Fin d → ℝ) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le _ _ _

theorem mark_bound (a : Label) : |readMark a| ≤ 1 := by
  rw [read_abs]
  unfold markedSite
  split <;> norm_num

def corner (b : Fin d → Bool) := fun i => bitReal (b i)

def envelope (p : Table d) (x : Fin d → ℝ) :=
  univ.sup' univ_nonempty fun b => readMark (p b) - 2*gap x (corner b)

def realTable (p : Table d) (x : Fin d → ℝ) := unitClip (envelope p x)

theorem envelope_corner (p : Table d) (b : Fin d → Bool) :
    envelope p (corner b) = readMark (p b) := by
  apply le_antisymm
  · apply sup'_le
    intro c _
    by_cases h : b = c
    · simp [h,gap]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have he : |corner b i-corner c i| = 1 := by
      unfold corner
      cases hb : b i <;> cases hc : c i <;> simp_all [bitReal]
    have hg : 1 ≤ gap (corner b) (corner c) :=
      he.symm.le.trans (single_le_sum (f := fun j => |corner b j-corner c j|)
        (fun _ _ => abs_nonneg _) (mem_univ i))
    linarith [(abs_le.mp (mark_bound (p b))).1,(abs_le.mp (mark_bound (p c))).2]
  · have h := le_sup' (fun c => readMark (p c)-2*gap (corner b) (corner c)) (mem_univ b)
    change _ ≤ envelope p (corner b) at h
    simpa only [gap,sub_self,abs_zero,sum_const_zero,mul_zero,sub_zero] using h

theorem envelope_diff (p : Table d) (x y : Fin d → ℝ) :
    envelope p x - envelope p y ≤ 2*gap x y := by
  rw [sub_le_iff_le_add]
  apply sup'_le
  intro b _
  have h : readMark (p b)-2*gap y (corner b) ≤ envelope p y :=
    le_sup' (fun c => readMark (p c)-2*gap y (corner c)) (mem_univ b)
  linarith [gap_triangle y x (corner b),show gap y x = gap x y by
    unfold gap; exact sum_congr rfl fun _ _ => abs_sub_comm _ _]

theorem table_lip (p : Table d) (x y : Fin d → ℝ) :
    |realTable p x-realTable p y| ≤ 2*gap x y := by
  apply (clip_lip _ _).trans
  have h := envelope_diff p y x
  rw [show gap y x = gap x y by unfold gap; exact sum_congr rfl fun _ _ => abs_sub_comm _ _] at h
  exact abs_le.mpr ⟨by linarith,envelope_diff p x y⟩

theorem table_error (p : Table d) (b : Fin d → Bool) (x : Fin d → ℝ) :
    |readMark (p b)-realTable p x| ≤ 2*gap (corner b) x := by
  have h := table_lip p (corner b) x
  rw [realTable,envelope_corner,clip_fixed (mark_bound _)] at h
  exact h

end
end Liouville.Residues.Cyclic
