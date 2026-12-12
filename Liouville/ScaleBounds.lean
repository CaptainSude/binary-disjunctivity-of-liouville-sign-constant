import Liouville.FullBand
namespace Liouville.Residues
open Finset
noncomputable section

theorem harm_double {X : ℕ} (hx : 0 < X) : 1/2 ≤ mass X (X+X) := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  calc
    (1:ℝ)/2 = ∑ _ ∈ Ico X (X+X), 1/((X:ℝ)+X) := by
      rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,← mul_div_assoc]
      apply (eq_div_iff (by positivity)).mpr
      ring
    _ ≤ ∑ i ∈ Ico X (X+X), 1/((i:ℝ)+1) := by
      apply sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (mem_Ico.mp hi).2

theorem harm_power {x : ℕ} (hx : 0 < x) (n : ℕ) : (n:ℝ)/2 ≤ mass x (x*2^n) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h : x ≤ x*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_two,Nat.cast_succ]
    unfold mass
    rw [← sum_Ico_consecutive _ h (Nat.le_add_right _ _)]
    unfold mass at ih
    have hh := harm_double (show 0 < x*2^n by positivity)
    unfold mass at hh
    linarith

theorem harm_log {x n : ℕ} (hx : 2^n ≤ x) : (n:ℝ)/2 ≤ mass x (x^2) := by
  apply (harm_power (lt_of_lt_of_le (by positivity) hx) n).trans
  rw [sq]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact fun _ hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
    (mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_left _ hx)⟩

theorem small_product {x a b : ℕ} {r : ℝ} (hab : a*b ≤ x) (hr : 1 ≤ r) :
    1/((x:ℝ)+1)*a*b ≤ r := by
  rw [← mul_div_right_comm,← mul_div_right_comm,div_le_iff₀ (by positivity)]
  have hh : (a:ℝ)*b ≤ x := by exact_mod_cast hab
  linarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (x:ℝ))]

theorem product_pow {a b n : ℕ} (h : a+b ≤ n) : a*b ≤ 2^n :=
  (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h)

structure ScaleLimit (x k P : ℕ) (ε : ℝ) : Prop where
  size : 1/((x:ℝ)+1)*primorial (P*2)*primorial (P*2) ≤ mass x (x^2)
  code_shift : let B := 4*k*P
               1/((x:ℝ)+1)*((2*B:ℕ):ℝ)*((B:ℝ)+1) ≤ mass x (x^2)
  edge : 2*(P:ℝ) / mass x (x^2) ≤ ε/4
  shift : 1/((x:ℝ)+1)*((2*P:ℕ):ℝ)*(2*(P:ℝ)) ≤ mass x (x^2)*(ε/4)

theorem scale_limit {x k P D : ℕ} {ε : ℝ} (hp : 0 < P) (hd : 12*k+8 ≤ D)
    (he : 16 ≤ D*ε) (he' : 0 < ε) (hx : 2^(D*P) ≤ x) : ScaleLimit x k P ε := by
  have hd' := Nat.mul_le_mul_right P hd
  rw [Nat.add_mul,Nat.mul_assoc 12 k] at hd'
  have hm := harm_log hx
  have hm1 : 1 ≤ mass x (x^2) := by
    have hh : (2:ℝ) ≤ ((D*P:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ D*P)
    linarith
  have hε : 2*(P:ℝ) ≤ mass x (x^2)*(ε/4) := by
    have h := mul_le_mul_of_nonneg_right hm he'.le
    rw [Nat.cast_mul] at h
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) P)]
  constructor
  · apply small_product _ hm1
    apply le_trans (Nat.mul_le_mul (primorial_le_4_pow _) (primorial_le_4_pow _))
    rw [← pow_add, show 4 = (2:ℕ)^2 from rfl,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*(P*2+P*2) ≤ D*P)).trans hx
  · dsimp only
    rw [← Nat.cast_succ (4*k*P)]
    apply small_product _ hm1
    apply le_trans _ hx
    apply product_pow
    rw [Nat.mul_assoc 4 k]
    omega
  · rw [div_le_iff₀ (by linarith : 0 < mass x (x^2)),mul_comm (ε/4)]
    exact hε
  · have hpp : (1:ℝ) ≤ P := by exact_mod_cast hp
    rw [show 2*(P:ℝ) = ((2*P:ℕ):ℝ) by simp]
    exact small_product ((product_pow (by omega)).trans hx) (by linarith)

end
end Liouville.Residues
