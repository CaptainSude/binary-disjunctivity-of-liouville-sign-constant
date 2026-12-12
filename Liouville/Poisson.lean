import Liouville.BandSize
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℕ}

theorem empty_product (hp : ∀ i, 0 < p i) :
    rowMean p 0 0 = ∏ i, (1 - 1/(p i:ℝ)) := by
  let f (i : I) (a : Fin (p i)) : ℝ := if a.val ≠ 0 then 1 else 0
  have h (x : Rows p) : level x 0 = ∏ i, f i (x i) := by
    unfold level zeros f
    rw [Fintype.prod_ite_zero]
    simp [card_eq_zero,filter_eq_empty_iff]
  have he (i : I) : ∑ a, f i a = (p i:ℝ)-1 := by
    let z : Fin (p i) := ⟨0,hp i⟩
    have eq (a : Fin (p i)) : f i a = 1 - (if a = z then 1 else 0) := by
      have hh : a.val = 0 ↔ a = z := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
      simp only [f,ne_eq,hh]
      split_ifs <;> norm_num
    simp_rw [eq]
    simp [sum_sub_distrib]
  rw [rowMean_formula]
  simp_rw [h]
  rw [← Fintype.prod_sum f]
  unfold Rows
  rw [Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  have hi : 0 < (p i:ℝ) := by exact_mod_cast hp i
  rw [he,Fintype.card_fin,sub_div,div_self hi.ne']

theorem empty_interval (hp : ∀ i, 0 < p i) {δ : ℝ} (hd : δ ≤ 1/2)
    (small : ∀ i, 1/(p i:ℝ) ≤ δ) :
    Real.exp (-reciprocal p - 2*δ*reciprocal p) ≤ rowMean p 0 0 ∧
    rowMean p 0 0 ≤ Real.exp (-reciprocal p) := by
  have h (i : I) : 0 < 1-1/(p i:ℝ) ∧
      - (1/(p i:ℝ)) - 2*δ*(1/(p i:ℝ)) ≤ Real.log (1-1/(p i:ℝ)) ∧
      Real.log (1-1/(p i:ℝ)) ≤ -(1/(p i:ℝ)) := by
    let t := 1/(p i:ℝ)
    have hn : 0 ≤ t := by unfold t; positivity
    have ht : t ≤ 1/2 := (small i).trans hd
    have he := log_factor (t := -t) (z := 1) (by rwa [abs_neg,abs_of_nonneg hn]) (by norm_num)
    change 0 < 1-t ∧ -t - 2*δ*t ≤ Real.log (1-t) ∧ Real.log (1-t) ≤ -t
    rw [mul_one,← sub_eq_add_neg] at he
    exact ⟨he.1,by nlinarith [he.2,mul_le_mul_of_nonneg_right (show t ≤ δ from small i) hn],
      by linarith [Real.log_le_sub_one_of_pos he.1]⟩
  have hlo := sum_le_sum (s := univ) (fun i _ => (h i).2.1)
  have hhi := sum_le_sum (s := univ) (fun i _ => (h i).2.2)
  simp only [sum_sub_distrib,sum_neg_distrib,← mul_sum] at hlo hhi
  rw [empty_product hp]
  have e := Real.log_prod univ (fun i => 1-1/(p i:ℝ)) (fun i _ => (h i).1.ne')
  rw [← e] at hlo hhi
  have hp' := Real.exp_log (prod_pos (s := univ) (fun i _ => (h i).1))
  exact ⟨(Real.exp_le_exp.mpr hlo).trans hp'.le,hp'.ge.trans (Real.exp_le_exp.mpr hhi)⟩

def poisson (z : ℝ) (j : ℕ) : ℝ := Real.exp (-z) * z^j / j.factorial

theorem poisson_step (z : ℝ) (j : ℕ) :
    poisson z (j+1) = z * poisson z j / ((j:ℝ)+1) := by
  unfold poisson
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  field_simp

structure Family (z : ℝ) where
  index : ℕ → Type
  [fi : ∀ n, Fintype (index n)]
  [di : ∀ n, DecidableEq (index n)]
  moduli : ∀ n, index n → ℕ
  pos : ∀ n i, 0 < moduli n i
  δ : ℕ → ℝ
  small : ∀ n i, 1/(moduli n i:ℝ) ≤ δ n
  vanishes : Tendsto δ atTop (𝓝 0)
  total : Tendsto (fun n => reciprocal (moduli n)) atTop (𝓝 z)

namespace Family
attribute [local instance] fi di
variable {z : ℝ} (A : Family z)

theorem limit (j : ℕ) :
    Tendsto (fun n => rowMean (A.moduli n) j 0) atTop (𝓝 (poisson z j)) := by
  induction j with
  | zero =>
    have hl := (A.total.neg.sub ((A.vanishes.const_mul 2).mul A.total)).rexp
    simp only [mul_zero,zero_mul,sub_zero] at hl
    simp only [poisson,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    have hs := A.vanishes.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl A.total.neg.rexp
      (hs.mono fun n hn => (empty_interval (A.pos n) hn.le (A.small n)).1)
      (hs.mono fun n hn => (empty_interval (A.pos n) hn.le (A.small n)).2)
  | succ j ih =>
    have hj : 0 < (j:ℝ)+1 := by positivity
    have hl := ((A.total.sub (A.vanishes.mul_const (j:ℝ))).mul ih).div_const ((j:ℝ)+1)
    have hd := (tendsto_const_nhds (x := (1:ℝ))).sub A.vanishes
    have hu := ((A.total.mul ih).div hd (by norm_num)).div_const ((j:ℝ)+1)
    simp only [zero_mul,sub_zero,div_one,Pi.div_apply] at hl hu
    rw [poisson_step]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · exact Eventually.of_forall (fun n => (div_le_iff₀ hj).mpr
        (by rw [mul_comm (rowMean _ _ _)]; exact (recurrence (A.pos n) j (A.small n)).1))
    · filter_upwards [A.vanishes.eventually (gt_mem_nhds zero_lt_one)] with n hn
      have hδ : 0 < 1-A.δ n := sub_pos.mpr hn
      apply (le_div_iff₀ hj).mpr
      apply (le_div_iff₀ hδ).mpr
      rw [mul_comm _ (1-A.δ n),mul_comm _ ((j:ℝ)+1)]
      exact (recurrence (A.pos n) j (A.small n)).2
end Family
end
end Liouville.Residues
