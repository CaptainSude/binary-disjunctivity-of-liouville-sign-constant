import Liouville.Translation
namespace Liouville.Subgrid
open Finset
noncomputable section

/-- Signed Stirling numbers of the first kind in the falling factorial. -/
def stirling : ℕ → ℕ → ℤ
  | 0, a => if a = 0 then 1 else 0
  | n+1, 0 => -(n:ℤ)*stirling n 0
  | n+1, a+1 => stirling n a - n*stirling n (a+1)

theorem stirling_zero (m a : ℕ) (h : m < a) : stirling m a = 0 := by
  induction m generalizing a with
  | zero => simp [stirling,show a ≠ 0 by omega]
  | succ m ih =>
    cases a with
    | zero => omega
    | succ a => rw [stirling,ih a (by omega),ih (a+1) (by omega)]; ring

theorem falling_expansion (z : ℝ) (m : ℕ) :
    ∏ j ∈ range m, (z-j) = ∑ i ∈ range (m+1), (stirling m i:ℝ)*z^i := by
  induction m with
  | zero => simp [stirling]
  | succ m ih =>
    rw [prod_range_succ,ih,mul_sub,sum_mul,sum_mul]
    have hs : (∑ i ∈ range (m+1), (stirling m i:ℝ)*z^i*m) =
        ∑ i ∈ range (m+2), (stirling m i:ℝ)*z^i*m := by
      rw [sum_range_succ _ (m+1),stirling_zero m (m+1) (by omega)]
      simp
    rw [hs,sum_range_succ' _ (m+1),sum_range_succ' (fun i => (stirling (m+1) i:ℝ)*z^i) (m+1)]
    rw [← sub_sub,← sum_sub_distrib]
    have he (i : ℕ) : (stirling m i:ℝ)*z^i*z - stirling m (i+1)*z^(i+1)*m =
        stirling (m+1) (i+1)*z^(i+1) := by
      rw [stirling,pow_succ]
      push_cast
      ring
    simp_rw [he]
    simp only [stirling]
    push_cast
    ring

theorem falling_nat (z m : ℕ) :
    (∏ j ∈ range m, ((z:ℝ)-j)) = z.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,ih,Nat.descFactorial_succ]
    by_cases h : m ≤ z
    · rw [Nat.cast_mul,Nat.cast_sub h,mul_comm]
    · have he : z.descFactorial m = 0 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_eq_zero_of_lt (by omega),mul_zero]
      simp [he]

def matrixEntry (d m a : ℕ) : ℤ := (d.factorial / m.factorial : ℕ) * stirling m a

theorem choose_expansion {d : ℕ} (m : Fin (d+1)) (z : ℕ) :
    (d.factorial:ℝ) * z.choose m.val =
    ∑ i : Fin (d+1), (matrixEntry d m.val i.val:ℝ)*(z:ℝ)^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (matrixEntry d m.val i:ℝ)*(z:ℝ)^i)]
  refine Eq.trans ?_ (sum_subset (s₁ := range (m.val+1)) (range_mono (by omega)) ?_)
  · unfold matrixEntry
    simp only [Int.cast_mul,Int.cast_natCast,mul_assoc,← mul_sum]
    rw [← falling_expansion, falling_nat,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul,← mul_assoc,← Nat.cast_mul (d.factorial / m.val.factorial),Nat.div_mul_cancel
        (Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp m.isLt))]
  · intro i _ hi
    simp only [mem_range] at hi
    simp [matrixEntry,stirling_zero m.val i (by omega)]

variable {k d : ℕ}

def changeEntry (m a : Multi k d) : ℤ :=
  ∏ j, matrixEntry d (m j).val (a j).val

def clearing (k d : ℕ) : ℝ := (d.factorial:ℝ)^k

def chooseMonomial (m : Multi k d) (z : Fin k → ℕ) : ℝ :=
  ∏ j, ((z j).choose (m j).val:ℝ)

theorem choose_multi (m : Multi k d) (z : Fin k → ℕ) :
    clearing k d * chooseMonomial m z =
      ∑ a : Multi k d, (changeEntry m a:ℝ)*monomial a (fun i => z i) := by
  have h := Fintype.prod_sum (fun (j : Fin k) (i : Fin (d+1)) =>
    (matrixEntry d (m j).val i.val:ℝ) * (z j:ℝ)^i.val)
  simp_rw [← choose_expansion,prod_mul_distrib] at h
  simpa only [clearing,chooseMonomial,monomial,changeEntry,Int.cast_prod,
    prod_const,card_univ,Fintype.card_fin] using h

theorem change_degree {m a : Multi k d} (h : changeEntry m a ≠ 0) :
    deg a ≤ deg m := by
  unfold deg
  apply sum_le_sum
  intro j _
  by_contra! hj
  exact h (prod_eq_zero (mem_univ j) (by simp [matrixEntry,stirling_zero _ _ hj]))

def choosePoly (y : Multi k d → ℝ) (z : Fin k → ℕ) :=
  ∑ m, y m * chooseMonomial m z

def convertBasis (y : Multi k d → ℝ) (a : Multi k d) :=
  ∑ m, (changeEntry m a:ℝ)*y m

theorem choose_poly (y : Multi k d → ℝ) (z : Fin k → ℕ) :
    clearing k d * choosePoly y z =
      ∑ a, convertBasis y a * monomial a (fun i => z i) := by
  unfold choosePoly convertBasis
  rw [mul_sum]
  simp_rw [mul_left_comm (clearing k d) (y _),choose_multi,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro m _
  ring
end
end Liouville.Subgrid
