import Liouville.Uniqueness

namespace Liouville.Subgrid
open Finset
noncomputable section
variable {k d : ℕ}

/-- A fixed upper bound on all column sums of the integer basis matrix. -/
def basisCost (k d : ℕ) : ℝ :=
  1 + ∑ a : Multi k d, ∑ m : Multi k d, |(changeEntry m a:ℝ)|

theorem basisCost_ge (k d : ℕ) : 1 ≤ basisCost k d :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem convert_near {H A : ℝ} (hh : 1 ≤ H) (ha : 0 ≤ A)
    (y : Multi k d → ℝ) (hy : ∀ m, 1 ≤ deg m → Near (y m) (A/H^deg m))
    (a : Index k d) :
    Near (convertBasis y a.val) (basisCost k d * (A/H^order a)) := by
  have hp : 0 < H := by linarith
  have h (m : Multi k d) : Near ((changeEntry m a.val:ℝ)*y m)
      (|(changeEntry m a.val:ℝ)| * (A/H^order a)) := by
    by_cases hz : changeEntry m a.val = 0
    · exact ⟨0,by simp [hz]⟩
    have hd := change_degree hz
    exact ((hy m (a.property.trans hd)).scale _).mono
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha (by positivity)
        (pow_le_pow_right₀ hh hd)) (abs_nonneg _))
  apply (near_sum univ _ _ (fun m _ => h m)).mono
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (single_le_sum (f := fun b : Multi k d =>
    ∑ m : Multi k d, |(changeEntry m b:ℝ)|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a.val)).trans
      (le_add_of_nonneg_left zero_le_one)

def allowance (k d : ℕ) (A : ℝ) := basisCost k d * A * 2^(k*d)

/-- The coordinates x belong to the character multiplied by the fixed
denominator clearing factor. The free constant term is absorbed in y. -/
def BinomialInput (x : Index k d → ℝ) (q : ℕ) (b : Fin k → ℤ) (N A : ℝ) :=
  ∃ H : ℕ, 1 ≤ H ∧ N ≤ 2*(q:ℝ)*H ∧ ∃ y : Multi k d → ℝ,
    (∀ z : Fin k → ℕ, poly x (fun i => (q:ℝ)*z i + b i) =
      clearing k d * choosePoly y z) ∧
    ∀ m, 1 ≤ deg m → Near (y m) (A/(H:ℝ)^deg m)

theorem BinomialInput.control {x : Index k d → ℝ} {q : ℕ} {b : Fin k → ℤ} {N A : ℝ}
    (h : BinomialInput x q b N A) (hn : 0 < N) (ha : 0 ≤ A) (a : Index k d) :
    Near (coefficient x q b a.val) ((q:ℝ)^order a * (allowance k d A/N^order a)) := by
  obtain ⟨H,hH,hs,y,he,hy⟩ := h
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp : 0 < (H:ℝ) := by linarith
  have eq : coefficient x q b = convertBasis y := by
    apply unique_coefficients
    intro z
    rw [← expansion,← choose_poly]
    exact he z
  rw [eq]
  apply (convert_near h₁ ha y hy a).mono
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hcost : 0 ≤ basisCost k d := zero_le_one.trans (basisCost_ge k d)
  have ht := pow_le_pow_left₀ hn.le hs (order a)
  rw [mul_pow,mul_pow] at ht
  have hd : (2:ℝ)^order a ≤ 2^(k*d) :=
    pow_le_pow_right₀ (by norm_num) (degree_le _)
  have hbound := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity))
  exact (mul_le_mul_of_nonneg_left hbound (mul_nonneg hcost ha)).trans
    (by unfold allowance; apply le_of_eq; ring)

theorem identity_coefficient (x : Index k d → ℝ) (a : Index k d) :
    coefficient x 1 (fun _ => 0) a.val = x a := by
  unfold coefficient
  rw [sum_eq_single a,diagonal]
  · simp
  · intro m _ hm
    have h : entry (fun _ => 0) a.val m.val = 0 := by
      by_contra he
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Subtype.ext hm : m.val ≠ a.val)
      have hlt : (a.val i).val < (m.val i).val :=
        lt_of_le_of_ne (below he i) (fun ht => hi (Fin.ext ht.symm))
      exact he (prod_eq_zero (mem_univ i) (by simp [factor,zero_pow (Nat.sub_pos_of_lt hlt).ne']))
    simp [h]
  · simp

theorem BinomialInput.full {x : Index k d → ℝ} {N A : ℝ}
    (h : BinomialInput x 1 (fun _ => 0) N A) (hn : 0 < N) (ha : 0 ≤ A)
    (a : Index k d) : Near (x a) (radius (k*d) N (allowance k d A) (scale k d) order a) := by
  have he := h.control hn ha a
  rw [identity_coefficient,Nat.cast_one,one_pow,one_mul] at he
  apply he.mono
  unfold radius
  have hc : 0 ≤ basisCost k d := zero_le_one.trans (basisCost_ge k d)
  have hr : 1 ≤ scale k d := le_add_of_nonneg_right (by positivity)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right
    (by unfold allowance; positivity) (one_le_pow₀ hr)) (by positivity)

theorem allowance_pos {A : ℝ} (ha : 1 ≤ A) (k d : ℕ) : 1 ≤ allowance k d A :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (basisCost_ge k d) ha)
    (one_le_pow₀ (by norm_num))

theorem floor_grid {N q : ℕ} (hq : 0 < q) (h : q ≤ N) :
    1 ≤ N/q ∧ (N:ℝ) ≤ 2*(q:ℝ)*((N/q:ℕ):ℝ) := by
  have h₁ : 1 ≤ N/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using h)
  have h₂ : N%q < q := Nat.mod_lt _ hq
  have h₃ : q ≤ q*(N/q) := Nat.le_mul_of_pos_right q h₁
  exact ⟨h₁,by exact_mod_cast (show N ≤ 2*q*(N/q) by
    rw [mul_assoc]; have := Nat.mod_add_div N q; omega)⟩
end
end Liouville.Subgrid
