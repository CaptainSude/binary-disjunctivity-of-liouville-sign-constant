import Liouville.CoeffDegree

namespace Liouville.Coeff
open Finset Filter Polynomial
noncomputable section

/-- An integer multiple of the binomial polynomial. -/
def binomialTerm (n : ℕ) (z : ℤ) : ℝ[X] :=
  C ((z:ℝ)/n.factorial) * descPochhammer ℝ n

theorem binomialTerm_eval (n : ℕ) (z : ℤ) (m : ℕ) :
    (binomialTerm n z).eval (m:ℝ) = z * (m.choose n:ℝ) := by
  have h : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [binomialTerm,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ h]

theorem binomialTerm_coeff (n : ℕ) (z : ℤ) (j : ℕ) :
    Near n.factorial 0 ((binomialTerm n z).coeff j) := by
  have h : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  apply near_zero_iff.mpr
  refine ⟨z*(descPochhammer ℤ n).coeff j,?_⟩
  rw [binomialTerm,coeff_C_mul,← mul_assoc,mul_div_cancel₀ _ h,
    ← descPochhammer_map (Int.castRingHom ℝ),coeff_map,Int.cast_mul]
  rfl

/-- Interpolate the first m samples while keeping all natural samples integral. -/
theorem integer_interpolant (N : ℕ) (v : ℕ → ℤ) (m : ℕ) (hm : m ≤ N+1) :
    ∃ q : ℝ[X], q.natDegree ≤ N ∧ (∀ j, Near N.factorial 0 (q.coeff j)) ∧
      (∀ i : ℕ, ∃ w : ℤ, q.eval (i:ℝ) = w) ∧ ∀ i : ℕ, i < m → q.eval (i:ℝ) = v i := by
  induction m with
  | zero =>
    refine ⟨0,by simp,fun j => near_zero_iff.mpr ⟨0,by simp⟩,?_,?_⟩
    · exact fun i => ⟨0,by simp⟩
    intro i hi
    omega
  | succ m ih =>
    have hl : m ≤ N := by omega
    obtain ⟨q,hq,hc,hz,he⟩ := ih (by omega)
    obtain ⟨w,hw⟩ := hz m
    let z := v m-w
    refine ⟨q+binomialTerm m z,?_,?_,?_,?_⟩
    · apply (natDegree_add_le _ _).trans (max_le hq _)
      exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℝ m).le.trans hl)
    · intro j
      rw [coeff_add]
      exact (hc j).exact_add ((binomialTerm_coeff m z j).multiple (Nat.factorial_dvd_factorial hl))
    · intro i
      obtain ⟨u,hu⟩ := hz i
      exact ⟨u+z*i.choose m,by
        rw [eval_add,hu,binomialTerm_eval]
        push_cast
        rfl⟩
    intro i hi
    rw [eval_add,binomialTerm_eval]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
    · simp [Nat.choose_eq_zero_of_lt hh,he i hh]
    simp [hw,z]

theorem integral_coeff_factorial {N : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ N)
    (hi : ∀ z : ℤ, ∃ w : ℤ, p.eval (z:ℝ) = w) :
    ∀ j, Near N.factorial 0 (p.coeff j) := by
  choose v hv using fun i : ℕ => hi i
  obtain ⟨q,hq,hc,_,he⟩ := integer_interpolant N v (N+1) le_rfl
  have hz : p-q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (ι:=Fin (N+1))
      (Nat.cast_injective.comp Fin.val_injective)
    · intro i
      simp only [Function.comp_apply,eval_sub,he _ i.isLt,sub_eq_zero]
      simpa using hv i.val
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le hd hq))
  rwa [sub_eq_zero.mp hz]

theorem integral_coeff (N : ℕ) : ∃ b : ℕ, 0 < b ∧ ∀ p : ℝ[X], p.natDegree ≤ N →
    (∀ z : ℤ, ∃ w : ℤ, p.eval (z:ℝ) = w) → ∀ j, Near b 0 (p.coeff j) :=
  ⟨N.factorial,Nat.factorial_pos N,fun _ hd hi => integral_coeff_factorial hd hi⟩

end
end Liouville.Coeff
