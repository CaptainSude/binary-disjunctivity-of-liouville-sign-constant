import Liouville.DivisorMean
namespace Liouville.Residues
open Finset
noncomputable section
variable {a : ℝ} {x : ℕ}

theorem divisors_product (s : Finset (Band a x)) (n : ℕ) :
    (∏ i ∈ s, liftDiv i.val (fun _ => 1) n) =
      liftDiv (∏ i ∈ s, i.val) (fun _ => 1) n := by
  by_cases h : ∀ i ∈ s, i.val ∣ n
  · have he : (∏ i ∈ s, i.val) ∣ n := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · exact cop_prod _ _ (fun j hj => band_coprime _ i j (by rintro rfl; contradiction))
        · exact h i (mem_insert_self _ _)
        · exact ih fun j hj => h j (mem_insert_of_mem hj)
    rw [show liftDiv (∏ i ∈ s, i.val) (fun _ => 1) n = 1 from if_pos he]
    exact prod_eq_one fun i hi => if_pos (h i hi)
  push_neg at h
  obtain ⟨i,hi,hn⟩ := h
  have he : ¬ (∏ j ∈ s, j.val) ∣ n := fun hd =>
    hn (dvd_trans (dvd_prod_of_mem _ hi) hd)
  rw [prod_eq_zero hi (show liftDiv i.val (fun _ => 1) n = 0 from if_neg hn)]
  exact (if_neg he).symm

theorem exponential_group (hx : 2 ≤ x) (s : Finset (Band a x))
    {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1) :
    meanOn x (fun t => Real.exp |groupSum s g t|) ≤
      5*Real.exp ((Real.exp 1-1)*groupMass s) := by
  let c := Real.exp 1-1
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)
  let F (r : Finset (Band a x)) (t : ℕ) :=
    c^r.card * liftDiv (∏ i ∈ r, i.val) (fun _ => 1) t
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  calc
    _ ≤ meanOn x (fun t => ∑ r ∈ s.powerset, F r t) := by
      apply mean_mono hm
      intro t _
      apply (Real.exp_le_exp.mpr (abs_sum_le_sum_abs (fun i : Band a x => liftDiv i.val g t) s)).trans
      rw [Real.exp_sum]
      let f := fun i : Band a x => c * liftDiv i.val (fun _ => 1) t
      apply le_trans (b := ∏ i ∈ s, (1+f i))
      · apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
        intro i _
        simp only [f,liftDiv]
        split
        · simpa [c] using Real.exp_le_exp.mpr (hg (t/i.val))
        · simp
      rw [prod_one_add]
      apply le_of_eq
      apply sum_congr rfl
      intro r _
      simp only [f,F,prod_mul_distrib,prod_const,divisors_product]
    _ ≤ 5 * ∏ i ∈ s, (1+c*(1/(i.val:ℝ))) := by
      rw [mean_finset,prod_one_add,mul_sum]
      apply sum_le_sum
      intro r _
      have hp : 0 < ∏ i ∈ r, i.val := prod_pos fun i _ => (logBand_mem.mp i.property).1.pos
      simp only [F,mean_mul,prod_mul_distrib,prod_const,prod_div_distrib,one_pow,← Nat.cast_prod]
      rw [mul_left_comm 5]
      exact mul_le_mul_of_nonneg_left (divisor_mean hx hp) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [groupMass,mul_sum,Real.exp_sum]
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      rw [add_comm]
      exact Real.add_one_le_exp _

end
end Liouville.Residues
