import Liouville.Fixed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A direct finite information estimate for Section 2. The random code may
depend on every count. Only the centered count variables must be independent. -/
namespace Liouville
open Finset
noncomputable section

theorem log_factor {t z : ℝ} (ht : |t| ≤ 1/2) (hz : |z| ≤ 1) :
    0 < 1+t*z ∧ t*z - 2*t^2 ≤ Real.log (1+t*z) := by
  have he : |t*z| ≤ |t| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hz (abs_nonneg t)
  have hp : 1/2 ≤ 1+t*z := by linarith [(abs_le.mp (he.trans ht)).1]
  have h : 0 < 1+t*z := by linarith
  refine ⟨h,?_⟩
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hl
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at hs
  have hi := inv_mul_cancel₀ h.ne'
  apply le_of_mul_le_mul_right _ h
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg t),
    mul_le_mul_of_nonneg_right hl h.le]

/-- A finite coupling of a code with B centered count indicators. The prior
can be the law of the code, giving Shannon entropy, or any positive prior. -/
structure Block (Ω C : Type) [Fintype Ω] [Fintype C] (B : ℕ) where
  μ : Ω → ℝ
  nonneg : ∀ w, 0 ≤ μ w
  total : ∑ w, μ w = 1
  prior : C → ℝ
  pos : ∀ c, 0 < prior c
  norm : ∑ c, prior c = 1
  code : Ω → C
  label : C → Fin B → ℝ
  bound : ∀ c i, |label c i| ≤ 1
  Z : Ω → Fin B → ℝ
  centeredBound : ∀ w i, |Z w i| ≤ 1
  independent : ∀ (i : Fin B) (s : Finset (Fin B)), i ∉ s → ∀ a : Fin B → ℝ,
    ∑ w, μ w * Z w i * ∏ r ∈ s, (1 + a r * Z w r) = 0

namespace Block
variable {Ω C : Type} [Fintype Ω] [Fintype C] {B : ℕ} (A : Block Ω C B)

def cost := ∑ w, A.μ w * (-Real.log (A.prior (A.code w)))
def score := ∑ w, A.μ w * ∑ i, A.label (A.code w) i * A.Z w i
def wealth (t : ℝ) (c : C) (w : Ω) :=
  ∏ i, (1 + t * (A.label c i * A.Z w i))

theorem fair (t : ℝ) (c : C) : ∑ w, A.μ w * A.wealth t c w = 1 := by
  unfold wealth
  generalize (univ : Finset (Fin B)) = s
  induction s using Finset.induction_on with
  | empty => simpa using A.total
  | @insert i s hi ih =>
    have h := A.independent i s hi (fun r => t * A.label c r)
    simp only [mul_assoc t] at h
    conv_rhs => rw [← ih]
    conv_rhs => rw [← add_zero (∑ w, _), ← mul_zero (t*A.label c i), ← h,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.prod_insert hi]
    ring

theorem bound_product (w : Ω) (c : C) (i : Fin B) :
    |A.label c i * A.Z w i| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (A.bound c i) (A.centeredBound w i) (abs_nonneg _) zero_le_one).trans
    (by norm_num)

def mix (t : ℝ) (w : Ω) := ∑ c, A.prior c * A.wealth t c w

theorem mix_mean (t : ℝ) : ∑ w, A.μ w * A.mix t w = 1 := by
  simp only [mix, Finset.mul_sum]
  rw [Finset.sum_comm, ← A.norm]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [mul_left_comm (A.μ _) (A.prior c), ← Finset.mul_sum, A.fair, mul_one]

theorem pointwise {t : ℝ} (ht : |t| ≤ 1/2) (w : Ω) :
    t * (∑ i, A.label (A.code w) i * A.Z w i) - B * (2*t^2) ≤
    -Real.log (A.prior (A.code w)) + (A.mix t w - 1) := by
  have hp (c : C) : 0 < A.wealth t c w :=
    Finset.prod_pos fun i _ => (log_factor ht (A.bound_product w c i)).1
  let c := A.code w
  have hm : A.prior c * A.wealth t c w ≤ A.mix t w :=
    Finset.single_le_sum (f := fun d => A.prior d * A.wealth t d w)
      (fun d _ => (mul_pos (A.pos d) (hp d)).le) (Finset.mem_univ c)
  have h := Real.log_le_sub_one_of_pos (mul_pos (A.pos c) (hp c))
  rw [Real.log_mul (A.pos c).ne' (hp c).ne'] at h
  have hl : t * (∑ i, A.label c i * A.Z w i) - B * (2*t^2) ≤
      Real.log (A.wealth t c w) := by
    unfold wealth
    rw [Real.log_prod _ _ (fun i _ => (log_factor ht (A.bound_product w c i)).1.ne')]
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (log_factor ht (A.bound_product w c i)).2)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  unfold c at *
  linarith

theorem information {t : ℝ} (ht : |t| ≤ 1/2) :
    t * A.score ≤ A.cost + B * (2*t^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (A.pointwise ht w) (A.nonneg w))
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_one, A.mix_mean, A.total] at h
  rw [← Finset.sum_mul, A.total] at h
  unfold score cost
  simp_rw [mul_left_comm (A.μ _) t, ← Finset.mul_sum] at h
  linarith

theorem absolute {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t * |A.score| ≤ A.cost + B * (2*t^2) := by
  have h := A.information (t := t) (by rwa [abs_of_nonneg ht])
  have hn := A.information (t := -t) (by rwa [abs_neg, abs_of_nonneg ht])
  rcases le_total 0 A.score with hp|hp
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp]
    linarith
end Block
end
end Liouville

namespace Liouville
noncomputable section

/-- At any accuracy, a coupled finite block captures the specified covariance
up to translation, coupling and label rounding errors. -/
def Encoded (cov : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Ω C : Type) (_ : Fintype Ω) (_ : Fintype C)
    (B : ℕ) (A : Block Ω C B), 0 < B ∧ A.cost ≤ ε * B ∧
    |cov - A.score / B| ≤ ε

theorem Encoded.zero {cov : ℝ} (h : Encoded cov) : cov = 0 := by
  by_contra hn
  let t := min (|cov|/5) (1/2)
  have hp : 0 < t := lt_min (by positivity) (by norm_num)
  have hu : t ≤ 1/2 := min_le_right _ _
  have hl : t ≤ |cov|/5 := min_le_left _ _
  obtain ⟨Ω,C,iΩ,iC,B,A,hB,hcost,herr⟩ := h (t^2) (by positivity)
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hs := A.absolute hp.le hu
  have hq : |A.score / B| ≤ 3*t := by
    rw [abs_div, abs_of_pos hb]
    apply (div_le_iff₀ hb).mpr
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hd := abs_sub_abs_le_abs_sub cov (A.score / B)
  nlinarith

/-- Test the bounded array |D|-|D-g|, where D is either zero or the actual
sign. Its average on a slice is a lower bound for sign correlation. -/
theorem partial_sign {s d g : ℝ} (hs : |s| = 1) (hd : d = 0 ∨ d = s) :
    |d| - |d-g| ≤ s*g := by
  have h : s*(d-g) ≤ |d-g| := by
    simpa [abs_mul,hs] using le_abs_self (s*(d-g))
  have he : s*d = |d| := by
    rcases hd with rfl|hds
    · simp
    · rw [hds,hs]
      nlinarith [sq_abs s]
  linarith

end
end Liouville
