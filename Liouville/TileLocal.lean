import Liouville.CoeffWindow

namespace Liouville.Tile
open Finset Polynomial
noncomputable section

/-- Interpolation on the unit interval bounds each coefficient. In the
derivative there are at most N+1 terms and the factors t^i have norm at
most one. -/
theorem local_derivative (N : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ N →
      (∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ K) →
      ∀ t : ℝ, |t| ≤ 1 → |p.derivative.eval t| ≤ L := by
  obtain ⟨B,hB,h⟩ := Coeff.interval_coeff N hk
  refine ⟨((N+1:ℕ):ℝ)*(B*((N:ℝ)+1)),by positivity,?_⟩
  intro p hp hb t ht
  have hc : ∀ j, |p.coeff j| ≤ B := by
    have he : ∀ x : ℝ, |x-0| ≤ 1 → |p.eval x| ≤ K := by simpa only [sub_zero] using hb
    simpa only [one_pow,mul_one] using h 1 le_rfl 0 (by norm_num) p hp he
  have hd : p.derivative.natDegree < N+1 :=
    Nat.lt_succ_of_le ((natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hp))
  have hbnd (i : ℕ) (hi : i ∈ range (N+1)) :
      |p.derivative.coeff i * t^i| ≤ B*((N:ℝ)+1) := by
    have hi' : (i:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    rw [coeff_derivative,abs_mul,abs_mul,abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1)]
    have h₁ : |p.coeff (i+1)| * ((i:ℝ)+1) ≤ B*((N:ℝ)+1) :=
      mul_le_mul (hc _) (by linarith only [hi']) (by positivity) hB
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ |p.coeff (i+1)| * ((i:ℝ)+1))
      (pow_le_one₀ (n:=i) (abs_nonneg _) ht)).trans h₁
  have hs := sum_le_card_nsmul (range (N+1))
    (fun i => |p.derivative.coeff i*t^i|) (B*((N:ℝ)+1)) hbnd
  rw [card_range,nsmul_eq_mul] at hs
  rw [eval_eq_sum_range' hd]
  exact (abs_sum_le_sum_abs _ _).trans hs

/-- Pull the left error back along u ↦ (W/q)(u+x). The chain-rule
factor cancels against t, leaving the normalized coordinate qt/(WY),
which is at most three throughout the nonnegative part of the window. -/
theorem left_derivative (N : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (p : Polynomial ℝ) (q W x Y : ℝ), 0 < q → 0 < W →
      1 ≤ Y → x ≤ 2*Y → p.natDegree ≤ N →
      (∀ t : ℝ, |q*t/W-x| ≤ 1 → |p.eval t| ≤ K) →
      ∀ t : ℝ, |q*t/W-x| ≤ 1 → 0 ≤ t → |p.derivative.eval t*(t/Y)| ≤ L := by
  obtain ⟨L,hL,h⟩ := local_derivative N hk
  refine ⟨L*3,by positivity,?_⟩
  intro p q W x Y hq hW hY hx hp hb t ht ht'
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  let g := C (W/q) * (X + C x)
  have hd : (p.comp g).natDegree ≤ N := by
    have hg : g.natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans_eq (natDegree_X_add_C _)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hp hg).trans_eq (Nat.mul_one _))
  have hg (u : ℝ) : g.eval u = W/q*(u+x) := by
    unfold g
    rw [eval_mul,eval_C,eval_add,eval_X,eval_C]
  have hval (u : ℝ) (hu : |u| ≤ 1) : |(p.comp g).eval u| ≤ K := by
    rw [eval_comp,hg]
    apply hb
    rw [← mul_assoc,mul_div_cancel₀ _ hq.ne',mul_div_cancel_left₀ _ hW.ne',
      add_sub_cancel_right]
    exact hu
  have hu := h _ hd hval _ ht
  have hg' : g.derivative = C (W/q) := by
    unfold g
    rw [derivative_C_mul,map_add,derivative_X,derivative_C,add_zero,mul_one]
  have hid : W/q*(q*t/W-x+x) = t := by rw [sub_add_cancel]; field_simp
  rw [derivative_comp,hg',eval_mul,eval_C,eval_comp,hg,hid] at hu
  have hnorm : |q*t/W/Y| ≤ 3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ q*t/W/Y),div_le_iff₀ hY']
    linarith only [(abs_le.mp ht).2,hY,hx]
  rw [show p.derivative.eval t*(t/Y) =
      (W/q*p.derivative.eval t)*(q*t/W/Y) by field_simp,abs_mul]
  exact mul_le_mul hu hnorm (abs_nonneg _) hL

end
end Liouville.Tile
