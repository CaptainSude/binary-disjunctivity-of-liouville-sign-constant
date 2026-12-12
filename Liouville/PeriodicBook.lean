import Liouville.Lags
namespace Liouville.Residues
open Finset
noncomputable section

def signBlock (B n : ℕ) : Signs B := fun i => bit (n+i.val-1)

/-- A probability distribution on a sign block depending only on the
origin modulo the product M of the previously used moduli. -/
structure PeriodicBook (M B : ℕ) where
  prob : ℕ → Signs B → ℝ
  pos : ∀ n w, 0 < prob n w
  total : ∀ n, ∑ w, prob n w = 1
  periodic : ∀ n, prob (n+M) = prob n

namespace PeriodicBook
variable {M B : ℕ} (A : PeriodicBook M B)

def price (n : ℕ) := -Real.log (A.prob n (signBlock B n))
def cost (x : ℕ) := meanOn x A.price

theorem price_nn (n : ℕ) : 0 ≤ A.price n := by
  exact neg_nonneg.mpr (Real.log_nonpos (A.pos _ _).le
    ((single_le_sum (f := A.prob n) (fun i _ => (A.pos n i).le)
      (mem_univ _)).trans_eq (A.total n)))

theorem cost_nn {x : ℕ} (h : 0 < mass x (x^2)) : 0 ≤ A.cost x := by
  exact (mean_const h 0).symm.le.trans (mean_mono h (fun j _ => A.price_nn j))

def uniform (M B : ℕ) : PeriodicBook M B where
  prob _ _ := ((2:ℝ)^B)⁻¹
  pos _ _ := by positivity
  total _ := by simp [Signs,Bit]
  periodic _ := rfl

theorem log_two : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem uniform_bound (M B : ℕ) {x : ℕ} (h : 0 < mass x (x^2)) :
    (uniform M B).cost x ≤ B := by
  unfold cost price
  simp only [uniform,Real.log_inv,Real.log_pow,neg_neg,mean_const h]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) log_two

def blend : PeriodicBook M B where
  prob n w := (A.prob n w + (uniform M B).prob n w)/2
  pos n w := div_pos (add_pos (A.pos _ _) ((uniform M B).pos _ _)) (by norm_num)
  total n := by rw [← sum_div,sum_add_distrib,A.total,(uniform M B).total]; norm_num
  periodic n := by rw [A.periodic,(uniform M B).periodic]

theorem blend_bound (n : ℕ) : |A.blend.price n| ≤ (B:ℝ)+1 := by
  rw [abs_of_nonneg (A.blend.price_nn _)]
  have h : ((2:ℝ)^B)⁻¹/2 ≤ A.blend.prob n (signBlock B n) := by
    dsimp only [blend,uniform]
    linarith [A.pos n (signBlock B n)]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) (by norm_num),Real.log_inv,Real.log_pow] at hl
  unfold price
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) B) log_two,log_two]

theorem blend_extra (n : ℕ) : A.blend.price n ≤ A.price n + 1 := by
  have h : A.prob n (signBlock B n)/2 ≤ A.blend.prob n (signBlock B n) := by
    dsimp only [blend]
    linarith [(uniform M B).pos n (signBlock B n)]
  have hl := Real.log_le_log (div_pos (A.pos _ _) (by norm_num)) h
  rw [Real.log_div (A.pos _ _).ne' (by norm_num)] at hl
  unfold price
  linarith [log_two]

def double : PeriodicBook M (B+B) where
  prob n w := A.prob n (cut B B w).1 * A.prob (n+B) (cut B B w).2
  pos _ _ := mul_pos (A.pos _ _) (A.pos _ _)
  total n := by
    rw [(cut B B).sum_comp (fun z => A.prob n z.1 * A.prob (n+B) z.2),
      Fintype.sum_prod_type]
    simp only [← mul_sum,A.total,mul_one]
  periodic n := by rw [A.periodic,Nat.add_right_comm n M B,A.periodic]

theorem double_price (n : ℕ) : A.double.price n = A.price n + A.price (n+B) := by
  have he : cut B B (signBlock (B+B) n) = (signBlock B n,signBlock B (n+B)) := by
    apply Prod.ext
    · rfl
    · funext i
      change bit (n+(B+i.val)-1) = bit (n+B+i.val-1)
      rw [Nat.add_assoc]
  simp only [price,double,he,Real.log_mul (A.pos _ _).ne' (A.pos _ _).ne',neg_add]

theorem double_bound {x : ℕ} (h : 0 < mass x (x^2))
    (shift : 1/((x:ℝ)+1)*((2*B:ℕ):ℝ)*((B:ℝ)+1) ≤ mass x (x^2)) :
    A.blend.double.cost x ≤ 2*A.cost x + 3 := by
  have hs := (shifted_cost (by positivity) A.blend_bound x (x^2) B B le_rfl).trans
    (add_le_add_left shift _)
  have ht : meanOn x (fun n => A.blend.price (n+B)) ≤ A.blend.cost x + 1 := by
    unfold cost meanOn
    rw [div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne',one_mul]
    exact hs
  have hu := mean_mono h (fun n _ => A.blend_extra n)
  rw [mean_add,mean_const h] at hu
  unfold cost at *
  have eq : A.blend.double.price = fun n => A.blend.price n + A.blend.price (n+B) := funext A.blend.double_price
  rw [eq,mean_add]
  linarith

end PeriodicBook
end
end Liouville.Residues
