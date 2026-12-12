import Liouville.AbelWindow
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

structure Tone (q : ℕ) where
  residue : Fin q
  freq : ℝ
  phase : ℝ

variable {q L H M x : ℕ} {η C : ℝ}

def Tone.value (p : Tone q) (t : ℕ) : ℝ :=
  if t%q = p.residue.val then Real.cos (p.freq * Real.log t + p.phase) else 0

def Tone.twisted (p : Tone q) : Row := fun t => sign t * p.value t

theorem Tone.unit (p : Tone q) (t : ℕ) : |p.twisted t| ≤ 1 := by
  rw [twisted,abs_mul,Residues.sign_abs,one_mul,value]
  split
  · exact Real.abs_cos_le_one _
  simp

def Tone.allowed (p : Tone q) (X D : ℕ) := |p.freq| ≤ (X:ℝ)^D

def Resonance (P : Fin L → Tone q) (H x : ℕ) (C η : ℝ) :=
  ∃ (f : Row) (w : Fin L → Row), η*H < |localSum H x f| ∧
    (∀ j, variationCost (w j) H ≤ C) ∧
    ∀ i < H, |f i - ∑ j, w j i * (P j).value (x+1+i)| ≤ η/2

theorem Resonance.bound {P : Fin L → Tone q} (h : Resonance P H x C η) (hm : 0 < M) :
    η/2*H*M ≤ C*((∑ j, volume (P j).twisted M H x) + L*(M*(2*(M:ℝ)))) := by
  obtain ⟨f,w,hf,hw,ha⟩ := h
  let g : Row := fun i => ∑ j, w j i * (P j).value (x+1+i)
  have hd := local_change (x := x) (f := f) (g := g) ha
  have hg : η/2*H ≤ |localSum H x g| := by
    linarith [abs_sub_abs_le_abs_sub (localSum H x f) (localSum H x g)]
  have eq : localSum H x g = ∑ j, ∑ i ∈ range H, w j i * (P j).twisted (x+1+i) := by
    simp only [localSum,g,mul_sum,Tone.twisted]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq] at hg
  rw [mul_comm _ (M:ℝ)]
  apply (mul_le_mul_of_nonneg_left (hg.trans (abs_sum_le_sum_abs _ _)) (by positivity : 0 ≤ (M:ℝ))).trans
  rw [mul_sum]
  apply (sum_le_sum (s := univ) fun j _ => abel_volume (P j).unit (hw j) hm x).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end Liouville.Sliding
