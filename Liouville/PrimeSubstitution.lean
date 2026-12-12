import Liouville.ResidueTest
import Liouville.Moments
namespace Liouville.Residues
open Finset Classical
noncomputable section
variable {k : ℕ}

theorem plus_mul {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    plus (p*n) = 1 - plus n := by
  unfold plus
  rw [sign_prime_mul hp hn.ne']
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (sign_abs n) with h|h <;> norm_num [h]

theorem signTest_mul {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (w : Fin k → Bit) :
    signTest w p (p*n) = signTest w 1 n := by
  let f := fun i : Fin k => matchProb (w i) (plus (n+i.val))
  have he (i : Fin k) : matchProb (w i) (plus (p*n+i.val*p)) = 1-f i := by
    rw [Nat.mul_comm i.val,← Nat.mul_add,plus_mul hp (by omega)]
    unfold f matchProb
    split <;> ring
  simp only [signTest,pairTest,he,Nat.mul_one,sub_sub_cancel]
  exact add_comm _ _

theorem signTest_base (x : ℕ) (w : Fin k → Bit) :
    meanOn x (signTest w 1) = frequency w x + frequency (opposite w) x := by
  have eq (i : ℕ) : signTest w 1 (i+1) =
      (if occurs w i then (1:ℝ) else 0) + (if occurs (opposite w) i then (1:ℝ) else 0) := by
    have h (a : Fin k → Bit) :
        (∏ j, matchProb (a j) (plus (i+1+j.val*1))) = if occurs a i then (1:ℝ) else 0 := by
      have he (j : Fin k) : matchProb (a j) (plus (i+1+j.val*1)) =
          if bit (i+j.val) = a j then (1:ℝ) else 0 := by
        rw [match_actual _ (by omega), show i+1+j.val*1-1 = i+j.val by omega]
      simp_rw [he]
      split
      · rename_i ha
        exact prod_eq_one fun j _ => if_pos (ha j)
      · rename_i ha
        unfold occurs at ha
        push_neg at ha
        obtain ⟨j,hj⟩ := ha
        exact prod_eq_zero (mem_univ j) (if_neg hj)
    have flip (a : Bit) (z : ℝ) : 1 - matchProb a z = matchProb (1-a) z := by
      fin_cases a <;> norm_num [matchProb]
    unfold signTest pairTest
    simp_rw [flip]
    exact congrArg₂ (· + ·) (h w) (h (opposite w))
  unfold meanOn weightedSum frequency mass
  simp_rw [eq,mul_add,mul_ite,mul_one,mul_zero]
  rw [sum_add_distrib,add_div]

theorem multiple_sum (x p : ℕ) (hp : p.Prime) (w : Fin k → Bit) :
    weightedSum x (x^2) (fun n => multiple p n * signTest w p n) =
      ∑ m ∈ range (x^2) with x < p*(m+1) ∧ p*(m+1) ≤ x^2,
        1/((m:ℝ)+1)*signTest w 1 (m+1) := by
  unfold weightedSum
  simp only [multiple,ite_mul,zero_mul,mul_ite,mul_zero,← sum_filter]
  symm
  apply sum_bij (fun m _ => p*(m+1)-1)
  · intro m hm
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hm
    rw [mem_filter,mem_Ico,Nat.sub_add_cancel (by omega)]
    exact ⟨⟨by omega,by omega⟩,dvd_mul_right _ _⟩
  · intro m hm n hn eq
    have h1 := (mem_filter.mp hm).2.1
    have h2 := (mem_filter.mp hn).2.1
    have e : p*(m+1) = p*(n+1) := by omega
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp.pos e)
  · intro i hi
    obtain ⟨hi,⟨m,hm⟩⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have h0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < p*m by omega)
    have h3 := Nat.le_mul_of_pos_left m hp.pos
    refine ⟨m-1,?_,by rw [Nat.sub_add_cancel h0]; omega⟩
    rw [mem_filter,mem_range,Nat.sub_add_cancel h0]
    omega
  · intro m hm
    have ht := (mem_filter.mp hm).2.1
    have h1 : ((p*(m+1)-1:ℕ):ℝ)+1 = (p:ℝ)*(m+1) := by
      exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ p*(m+1) by omega))
    rw [h1,Nat.sub_add_cancel (by omega),signTest_mul hp (by omega)]
    have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    field_simp

theorem multiple_upper {x p : ℕ} (hx : 1 ≤ x) (hp : p.Prime)
    (hk : 0 < k) (w : Fin k → Bit) :
    weightedSum x (x^2) (fun n => multiple p n * signTest w p n) ≤
      weightedSum x (x^2) (signTest w 1) + p := by
  let f := fun m : ℕ => 1/((m:ℝ)+1)*signTest w 1 (m+1)
  let g := fun m : ℕ => if x < p*(m+1) ∧ p*(m+1) ≤ x^2 then f m else 0
  have h1 (i : ℕ) : g i ≤ f i := by
    unfold g
    split
    · exact le_rfl
    exact mul_nonneg (by positivity) (signTest_unit hk w _ _).1
  have h2 (i : ℕ) : g i ≤ (p:ℝ)/(x+1) := by
    unfold g f
    split
    · rename_i h
      refine (mul_le_of_le_one_right (by positivity) (signTest_unit hk w _ _).2).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast h.1
    · positivity
  rw [multiple_sum x p hp w,sum_filter]
  change ∑ m ∈ range (x^2), g m ≤ ∑ m ∈ Ico x (x^2), f m + (p:ℝ)
  rw [← sum_range_add_sum_Ico g (by nlinarith : x ≤ x^2),add_comm]
  apply add_le_add (sum_le_sum fun i _ => h1 i)
  have h := sum_le_sum (s := range x) (fun i _ => h2 i)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc] at h
  exact h.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) p]))

theorem multiple_mean {x p : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (hk : 0 < k) (w : Fin k → Bit) :
    meanOn x (fun n => multiple p n * signTest w p n) ≤
      frequency w x + frequency (opposite w) x + p / mass x (x^2) := by
  rw [← signTest_base]
  unfold meanOn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (multiple_upper (by omega) hp hk w)
    (by linarith [harm_lower hx])

end
end Liouville.Residues
