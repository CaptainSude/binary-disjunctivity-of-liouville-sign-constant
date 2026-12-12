import Liouville.LocalTower

namespace Liouville.Coeff
noncomputable section

/-- The coefficient congruence along an edge, allowing an absolute error. -/
def Step (j : ℕ) (ε : ℝ) (x y : ℝ) (p q : ℕ) : Prop :=
  ∃ n : ℤ, |(q:ℝ)^j*x-(p:ℝ)^j*y-n| ≤ ε

namespace Step
variable {P k j U V U' V' p q : ℕ} {x y z ε ε' : ℝ}

theorem start (j : ℕ) (x : ℝ) : Step j 0 x x 1 1 :=
  ⟨0, by simp⟩

/-- Multiply the first congruence by q^j and the second by U^j,
so that the intermediate coefficient cancels. -/
theorem compose (h : Step j ε x y U V) (s : Step j ε' y z p q) :
    Step j ((q:ℝ)^j*ε+(U:ℝ)^j*ε') x z (U*p) (V*q) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := s
  refine ⟨(q:ℤ)^j*a+(U:ℤ)^j*b,?_⟩
  push_cast
  rw [show ((V:ℝ)*q)^j*x-((U:ℝ)*p)^j*z-((q:ℝ)^j*a+(U:ℝ)^j*b) =
    (q:ℝ)^j*((V:ℝ)^j*x-(U:ℝ)^j*y-a)+(U:ℝ)^j*((q:ℝ)^j*y-(p:ℝ)^j*z-b) by
      rw [mul_pow,mul_pow]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (q:ℝ)^j by positivity),
    abs_of_nonneg (show 0 ≤ (U:ℝ)^j by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))

/-- The inductive error estimate for extending a walk by one edge. -/
theorem extend (h : Step j (k*(P:ℝ)^(k*j)*ε) x y U V) (s : Step j ε y z p q)
    (hU : U ≤ P^k) (hq : q ≤ P) (hP : 1 ≤ P) (he : 0 ≤ ε) :
    Step j (((k+1:ℕ):ℝ)*(P:ℝ)^((k+1)*j)*ε) x z (U*p) (V*q) := by
  obtain ⟨a,ha⟩ := h.compose s
  refine ⟨a,ha.trans ?_⟩
  have h₁ : (q:ℝ)^j ≤ (P:ℝ)^j := by exact_mod_cast Nat.pow_le_pow_left hq j
  have h₂ : (U:ℝ)^j ≤ (P:ℝ)^(k*j) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hU j
  have h₃ : 1 ≤ (P:ℝ)^j := one_le_pow₀ (by exact_mod_cast hP)
  calc
    _ ≤ (P:ℝ)^j*(k*(P:ℝ)^(k*j)*ε)+(P:ℝ)^(k*j)*ε :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ he)
    _ ≤ (P:ℝ)^j*(k*(P:ℝ)^(k*j)*ε)+(P:ℝ)^j*((P:ℝ)^(k*j)*ε) :=
      add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h₃)
    _ = _ := by rw [Nat.cast_add,Nat.cast_one,Nat.add_mul,Nat.one_mul,pow_add]; ring

/-- An approximate integral relation with a nonzero integer coefficient
gives a rational approximation. Reducing the fraction only lowers its denominator. -/
theorem near_of_mul {d n : ℤ} (hd : d ≠ 0) (h : |(d:ℝ)*x-n| ≤ ε) :
    ∃ r : ℚ, r.den ≤ d.natAbs ∧ |x-r| ≤ ε := by
  refine ⟨Rat.divInt n d,?_,?_⟩
  · rw [Rat.den_divInt,if_neg hd]
    exact Nat.div_le_self _ _
  have hp : 1 ≤ |(d:ℝ)| := by
    rw [← Int.cast_abs,← Int.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr hd
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Rat.divInt_eq_div]
  push_cast
  rw [show x-(n:ℝ)/d = ((d:ℝ)*x-n)/d by field_simp,abs_div]
  exact (div_le_self (abs_nonneg _) hp).trans h

/-- Eliminate the final coefficient between two walks of length k.
The different product ratios ensure the resulting integer is nonzero. -/
theorem approx (h : Step j (k*(P:ℝ)^(k*j)*ε) x y U V)
    (h' : Step j (k*(P:ℝ)^(k*j)*ε) x y U' V')
    (hj : 1 ≤ j) (hne : U*V' ≠ V*U')
    (hu : U ≤ P^k) (hv : V ≤ P^k) (hu' : U' ≤ P^k) (hv' : V' ≤ P^k) :
    ∃ r : ℚ, r.den ≤ (P^k)^(2*j)*2 ∧ |x-r| ≤ 2*((P:ℝ)^k)^j*(k*(P:ℝ)^(k*j)*ε) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  let d : ℤ := ((V*U')^j:ℕ) - ((U*V')^j:ℕ)
  let n : ℤ := (U':ℤ)^j*a - (U:ℤ)^j*b
  have hd : d ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Nat.pow_left_injective (show j ≠ 0 by omega)).ne hne.symm
  have hsize : d.natAbs ≤ (P^k)^(2*j)*2 := by
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_two,pow_mul,sq]
    exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.mul_le_mul hv hu') j)
      (Nat.pow_le_pow_left (Nat.mul_le_mul hu hv') j)
  have hc : |(d:ℝ)*x-n| ≤ 2*((P:ℝ)^k)^j*(k*(P:ℝ)^(k*j)*ε) := by
    have hid : (d:ℝ)*x-n =
        (U':ℝ)^j*((V:ℝ)^j*x-(U:ℝ)^j*y-a)-(U:ℝ)^j*((V':ℝ)^j*x-(U':ℝ)^j*y-b) := by
      unfold d n
      push_cast
      rw [mul_pow,mul_pow]
      ring
    rw [hid]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (U':ℝ)^j by positivity),
      abs_of_nonneg (show 0 ≤ (U:ℝ)^j by positivity),two_mul,add_mul]
    have hl : (U':ℝ)^j ≤ ((P:ℝ)^k)^j := by exact_mod_cast Nat.pow_le_pow_left hu' j
    have hr : (U:ℝ)^j ≤ ((P:ℝ)^k)^j := by exact_mod_cast Nat.pow_le_pow_left hu j
    exact add_le_add (mul_le_mul hl ha (abs_nonneg _) (by positivity))
      (mul_le_mul hr hb (abs_nonneg _) (by positivity))
  obtain ⟨r,hr,hs⟩ := near_of_mul hd hc
  exact ⟨r,hr.trans hsize,hs⟩

end Step
end
end Liouville.Coeff
