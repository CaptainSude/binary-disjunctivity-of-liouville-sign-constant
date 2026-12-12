import Liouville.CollisionInterpolation
namespace Liouville.Collision
open Finset Polynomial
noncomputable section

def coord (Y t : ℝ) := Y*(Real.exp (t/Y)-1)

theorem exp_step {Y : ℝ} (hy : 0 < Y) (s t : ℝ) :
    Real.exp (s/Y)*(t-s) ≤ coord Y t - coord Y s := by
  have h := Real.add_one_le_exp (t/Y-s/Y)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  field_simp at h
  unfold coord
  linarith

theorem exp_box {Y R s : ℝ} (hy : 0 < Y) (hR : 2*R ≤ Y) (hs : |s| ≤ R) :
    1/2 ≤ Real.exp (s/Y) ∧ Real.exp (s/Y) ≤ 2 := by
  have hl : -1/2 ≤ s/Y := (le_div_iff₀ hy).mpr (by linarith [(abs_le.mp hs).1])
  have hu : s/Y ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith [(abs_le.mp hs).2])
  constructor
  · linarith [Real.add_one_le_exp (s/Y)]
  have h := Real.add_one_le_exp (-(s/Y))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
  nlinarith [Real.exp_pos (s/Y)]

theorem coord_bounds {Y R s t : ℝ} (hy : 0 < Y) (hR : 2*R ≤ Y)
    (hs : |s| ≤ R) (ht : |t| ≤ R) :
    |t-s|/2 ≤ |coord Y t - coord Y s| ∧ |coord Y t - coord Y s| ≤ 2*|t-s| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm,abs_sub_comm (coord Y t)]
    exact this ht hs (le_of_not_ge h)
  have h₁ := exp_step hy s t
  have h₂ := exp_step hy t s
  have hl := mul_le_mul_of_nonneg_right (exp_box hy hR hs).1 (sub_nonneg.mpr h)
  have hu := mul_le_mul_of_nonneg_right (exp_box hy hR ht).2 (sub_nonneg.mpr h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (show 0 ≤ coord Y t-coord Y s by linarith)]
  constructor <;> linarith

def uniformCost (r R K : ℝ) (n : ℕ) := cost (r/2) (4*R) n K

theorem extend {Y R r K : ℝ} {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hy : 0 < Y) (hR : 2*R ≤ Y) (hR' : 0 ≤ R) (hr : 0 < r) (hk : 0 ≤ K)
    (hs : Cells.Samples (fun t => |t| ≤ R ∧ |p.eval (coord Y t)| ≤ K) r (n+1))
    {x y : ℝ} (hx : |x| ≤ R) (hy' : |y| ≤ R) :
    |p.eval (coord Y x)| ≤ uniformCost r R K n ∧
    |p.eval (coord Y x)-p.eval (coord Y y)| ≤ 2*uniformCost r R K n * |x-y| := by
  obtain ⟨S,hc,hf,hd⟩ := hs
  have hb (z : ℝ) (hz : |z| ≤ R) (t : ℝ) (ht : t ∈ S) :
      |coord Y z - coord Y t| ≤ 4*R := by
    apply (coord_bounds hy hR (hf t ht).1 hz).2.trans
    linarith [abs_sub z t,(hf t ht).1]
  have he : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → r/2 ≤ |coord Y t - coord Y s| := by
    intro t ht s hst hne
    apply le_trans _ (coord_bounds hy hR (hf s hst).1 (hf t ht).1).1
    exact div_le_div_of_nonneg_right (hd t ht s hst hne) (by norm_num)
  obtain ⟨ha,hu⟩ := interpolate (half_pos hr) (by positivity : 0 ≤ 4*R) (coord Y)
    (coord Y x) (coord Y y) n hp hc he (hb _ hx) (hb _ hy') hk (fun t ht => (hf t ht).2)
  refine ⟨ha,hu.trans ?_⟩
  unfold uniformCost
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (coord_bounds hy hR hy' hx).2
    (cost_nonneg (half_pos hr) (by positivity) hk n)

end
end Liouville.Collision
