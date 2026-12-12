import Liouville.ReturnNorm
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W d r : ℕ} {ε C : ℝ} {O : OrbitClass}

theorem smooth_slice (h : SmoothClass d O) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x W r H : ℕ, 0 < r → r ≤ W → 0 < H → W ≤ r*H →
      ∀ f g : Row, (∀ t, |f t| ≤ 1) → O.onTiles H g → ∀ j : Index x W,
      |sliceCorr j r f g| ≤ ε/2 + C*gridNorm d j r f := by
  have ht : 0 < ε/8 := by positivity
  obtain ⟨C,hc,hD⟩ := h _ ht
  refine ⟨2*C,by positivity,?_⟩
  intro x W r H hr hw hp hh f g hf hg j
  have hl := size_le j hr hh
  obtain ⟨c,v,hv,w,hw',heq⟩ := one_cut hg hp hl (offset j r+1)
  have eq : ∀ t < size j r, shiftRow j r g t = if t < c then v t else w (t-c) := by
    intro t h'
    rw [← heq t h',shiftRow,Nat.add_right_comm]
  have hdir := smooth_to_direct ht (soft_mean ht c (O.bounded v hv) (O.bounded w hw') eq)
    (hD _ _ v hv w hw')
  have hen : (∑ i, subrow j r f i ^ 2) / (size j r:ℝ) ≤ 1 := by
    by_cases h0 : size j r = 0
    · simp [h0]
    rw [div_le_iff₀ (by positivity : 0 < (size j r:ℝ)),one_mul]
    have h1 (i : Fin (size j r)) : subrow j r f i ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hf _)
    simpa using sum_le_sum (s := univ) (fun i _ => h1 i)
  have hpos : 0 ≤ ratio j r := by unfold ratio; positivity
  rw [sliceCorr,abs_mul,abs_of_nonneg hpos]
  apply (mul_le_mul_of_nonneg_left (hdir _) hpos).trans
  apply (mul_le_mul_of_nonneg_right (ratio_le hr hw j)
    (le_trans (abs_nonneg _) (hdir _))).trans
  unfold gridNorm
  nlinarith

theorem terminal_tiles (hx : 2 ≤ x) (hd : 0 < d) (W r : ℕ) (f g z : Row)
    (hdir : ∀ j : Index x W, |sliceCorr j r f g| ≤ ε/2 + C*gridNorm d j r f)
    (hedge : |pair x (x^2) z (dilate r f) -
      ∑ j : Index x W, (layout hx W).μ j * sliceCorr j r f g| ≤ ε/2) :
    Nonempty (Terminal (2^d-1) (pair x (x^2) z (dilate r f)) ε C (normAt hx W d r f)) := by
  let e := (Fintype.equivFin (Index x W)).symm
  refine ⟨⟨_,fun j => (layout hx W).μ (e j),fun j => (layout hx W).pos _,?_,
    fun j => gridNorm d (e j) r f,fun _ => gauge_pos hd _,?_,
    fun j => sliceCorr (e j) r f g,fun j => hdir _,?_⟩⟩
  · rw [Equiv.sum_comp e (layout hx W).μ]
    exact (layout hx W).total
  · rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^d),normAt_power _ _ hd,powerAt]
    exact le_of_eq (Fintype.sum_equiv e _ _ fun _ => rfl)
  have heq := Fintype.sum_equiv e
    (fun j => (layout hx W).μ (e j) * sliceCorr (e j) r f g)
    (fun j => (layout hx W).μ j * sliceCorr j r f g) (fun _ => rfl)
  rw [heq]
  exact hedge

end
end Liouville.Interval
