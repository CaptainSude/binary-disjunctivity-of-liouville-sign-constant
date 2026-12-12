import Liouville.ReturnEnd
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r : ℕ} {a ε : ℝ}

def tileCorr (hx : 2 ≤ x) (W r : ℕ) (f g : Row) :=
  ∑ j : Index x W, (layout hx W).μ j * sliceCorr j r f g

def lineDiff (hx : 2 ≤ x) (W r : ℕ) (f g : Row) (p : ℕ) :=
  tileCorr hx W (r*p) f (dilate p g) - tileCorr hx W r f g

def cubeDiff (hx : 2 ≤ x) (W d r : ℕ) (f : Row) (p : ℕ) :=
  powerAt hx W d (r*p) f - powerAt hx W d r f

theorem line_gap (hx : 2 ≤ x) (hr : 0 < r) (he : 0 < ε)
    (hsize : 10*(W:ℝ)^2 ≤ (x+1:ℝ)*ε) (hlog : 8*Real.log W ≤ mass x (x^2)*ε)
    (f g : Row) (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1)
    {p : ℕ} (hp : 0 < p) (hw : r*p ≤ W) :
    |(pair x (x^2) (dilate p g) (dilate (r*p) f) - pair x (x^2) g (dilate r f)) -
      lineDiff hx W r f g p| ≤ 2*ε := by
  have h₁ := trace_gap hx (Nat.mul_pos hr hp) hw he hsize hlog f (dilate p g) hf (fun t => hg _)
  have h₂ := trace_gap hx hr ((Nat.le_mul_of_pos_right r hp).trans hw) he hsize hlog f g hf hg
  unfold lineDiff tileCorr
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2])

def ReturnPieces.adjust {D : Catalog} {d c e J : ℕ} {L τ : ℝ}
    {I : Type} {p : I → ℕ} {E F : I → ℝ}
    (A : ReturnPieces D d c e L (τ/2) W r J p E)
    (h : ∀ l, |F l-E l| ≤ 2*(τ/16)) :
    ReturnPieces D d c e L τ W r J p F := by
  refine ⟨A.count,A.size,A.cover,A.rows,A.segment,A.weight,A.total,A.residue,?_⟩
  intro l
  apply (abs_sub_le _ (E l) _).trans
  exact (add_le_add (h l) (A.remainder l)).trans (by linarith)

end
end Liouville.Interval
