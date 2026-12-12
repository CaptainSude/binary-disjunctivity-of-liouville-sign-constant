import Liouville.UltraArrays
import Liouville.LimitSlices
import Liouville.OrdinaryLift
namespace Liouville.Windows
open Filter Topology Residues Finset
open scoped RealInnerProductSpace
noncomputable section
variable (W : Windows) (a : ℝ) (j : ℕ)

def mask : Rows →ₗ[ℝ] Rows where
  toFun f n t := f n t * indicator (bandPrimes (radius a (W.X n))) j t /
    Real.sqrt (fraction a j (W.X n))
  map_add' f g := by ext; simp [add_mul,add_div]
  map_smul' c f := by ext; simp [mul_assoc,mul_div_assoc]

theorem mask_product (f g : Rows) (n : ℕ) :
    meanOn (W.X n) (fun t => W.mask a j f n t * W.mask a j g n t) =
      conditional a j (W.X n) (fun t => f n t*g n t) := by
  have hp : 0 ≤ fraction a j (W.X n) :=
    (abs_nonneg _).trans (moment_bound (a := a) (j := j) (W.large n)
      (f := fun _ => 0) (by simp))
  unfold conditional countMoment
  rw [div_eq_inv_mul,← mean_mul]
  congr 1
  funext t
  simp only [mask,LinearMap.coe_mk,AddHom.coe_mk,div_mul_div_comm,← sq,Real.sq_sqrt hp,
    indicator_eq]
  split <;> simp
  ring

theorem mask_energy (f : Rows) (n : ℕ) :
    W.energy (W.mask a j f) n =
      conditional a j (W.X n) (fun t => f n t ^ 2) := by
  simpa only [energy,sq] using W.mask_product a j f f n

theorem mask_mem (f : Rows) {c : ℝ} (h : Tendsto (fun n => conditional a j (W.X n)
    (fun t => f n t ^ 2)) atTop (𝓝 c)) : W.mask a j f ∈ W.rows := by
  apply W.mem_of_limit (c := c)
  exact h.congr fun n => (W.mask_energy a j f n).symm

theorem mask_read (f g : Rows) (hf : W.mask a j f ∈ W.rows) (hg : W.mask a j g ∈ W.rows)
    {c : ℝ} (h : Tendsto (fun n => conditional a j (W.X n)
      (fun t => f n t * g n t)) atTop (𝓝 c)) :
    ⟪W.space.inc ⟨_,hf⟩,W.space.inc ⟨_,hg⟩⟫ = c :=
  W.inner_limit _ _ (h.congr fun n => (W.mask_product a j f g n).symm)

def sums : Rows →ₗ[ℝ] Rows where
  toFun f n := downSum (bandPrimes (radius a (W.X n))) (f n)
  map_add' f g := by
    funext n t
    simp only [Pi.add_apply,downSum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold liftDiv
    split <;> simp
  map_smul' c f := by
    funext n t
    simp only [Pi.smul_apply,smul_eq_mul,downSum,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold liftDiv
    split <;> simp

def divided : Rows →ₗ[ℝ] Rows where
  toFun f n t := -(W.sums a f n t / ((j:ℝ)+1))
  map_add' f g := by ext; simp [add_div,add_comm]
  map_smul' c f := by ext; simp [mul_div_assoc]

def raw : Rows →ₗ[ℝ] Rows where
  toFun f n t := -(bandMass a (W.X n))⁻¹ * W.sums a f n t
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

theorem sign_square (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto W.X atTop atTop) :
    Tendsto (fun n => conditional a j (W.X n) (fun t => sign t ^ 2)) atTop (𝓝 1) := by
  have ht := (fraction_limit hm ha hu j).comp hx
  have he (t : ℕ) : sign t ^ 2 = 1 := by rw [← sq_abs]; simp [sign,abs_pow]
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_order.mp ht).1 0 (poisson_pos j)] with n hn
  simp only [conditional,countMoment,he,one_mul]
  exact (div_self (show fraction a j (W.X n) ≠ 0 from hn.ne')).symm

end
end Liouville.Windows
