import Liouville.CoeffExact
import Liouville.CoeffWalk

namespace Liouville.Coeff
noncomputable section
variable {D p q j : ℕ} {a b P Z E ε : ℝ} {r s : ℚ} {n : ℤ}
variable {N m : ℕ}


theorem Near.neg (h : Near D ε a) : Near D ε (-a) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨-n,?_⟩
  rw [Int.cast_neg,show (D:ℝ)*(-a)-(-n) = -(D*a-n) by ring,abs_neg]
  exact hn

theorem Near.scale_edge (h : Near D ε ((q:ℝ)^j*a-(p:ℝ)^j*b)) :
    Near 1 (D*ε) ((q:ℝ)^j*(D*a)-(p:ℝ)^j*(D*b)) := by
  convert h.scale using 1
  ring

theorem Near.step (h : Near D ε ((q:ℝ)^j*a-(p:ℝ)^j*b)) :
    Step j (D*ε) (D*a) (D*b) p q :=
  near_one.mp h.scale_edge

theorem Near.reverse (h : Near D ε ((q:ℝ)^j*a-(p:ℝ)^j*b)) :
    Step j (D*ε) (D*b) (D*a) q p := by
  have hr := h.neg
  rw [neg_sub] at hr
  exact hr.step

theorem Near.multiple (h : Near D ε a) (hm : D ∣ m) : Near m ε a := by
  obtain ⟨w,rfl⟩ := hm
  obtain ⟨n,hn⟩ := h
  refine ⟨(w:ℤ)*n,?_⟩
  push_cast
  rw [show (D:ℝ)*w*a-w*n = w*((D:ℝ)*a-n) by ring,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans_eq (by ring)

theorem near_rat (hr : r.den ∣ D) (h : |a-(r:ℝ)| ≤ ε) : Near D ε a := by
  apply Near.multiple _ hr
  have ht := congrArg (fun x : ℚ => (x:ℝ)) r.den_mul_eq_num
  dsimp only at ht
  push_cast at ht
  refine ⟨r.num,?_⟩
  rw [← ht,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- Dividing back by D can increase the reduced denominator by at most D.
The divisibility version keeps a common denominator for all vertices. -/
theorem den_div_nat (r : ℚ) (D : ℕ) : (r / D).den ∣ D*r.den := by
  have he : Rat.divInt r.num ((D*r.den:ℕ):ℤ) = r / D := by
    rw [Rat.divInt_eq_div, Int.cast_natCast,Nat.cast_mul,mul_comm (D:ℚ),
      ← div_div,r.num_div_den]
  rw [← he,← Int.natCast_dvd_natCast]
  exact Rat.den_dvd _ _

theorem div_approx (hd : 0 < D) (ha : |(D:ℝ)*a-r| ≤ ε) :
    |a-((r/D:ℚ):ℝ)| ≤ ε/D := by
  have hp : 0 < (D:ℝ) := by positivity
  rw [Rat.cast_div,Rat.cast_natCast,show a - (r:ℝ)/D = ((D:ℝ)*a-r)/D by field_simp,
    abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right ha hp.le

theorem back_division (hd : 0 < D) (hr : r.den ≤ N) (ha : |(D:ℝ)*a-r| ≤ ε) :
    (r / D).den ≤ D*N ∧ |a-((r/D:ℚ):ℝ)| ≤ ε := by
  have hp : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hs : 0 ≤ ε := (abs_nonneg _).trans ha
  have hm : 0 < D*r.den := Nat.mul_pos hd r.den_pos
  exact ⟨(Nat.le_of_dvd hm (den_div_nat _ _)).trans (Nat.mul_le_mul_left D hr),
    (div_approx hd ha).trans (div_le_self hs hp)⟩

theorem near_factorial_sharp (hd : 0 < D) (hr : r.den ≤ N) (ha : |(D:ℝ)*a-r| ≤ ε) :
    Near (D*N.factorial) (ε/D) a :=
  near_rat ((den_div_nat _ _).trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial r.den_pos hr)))
    (div_approx hd ha)

/-- A fixed denominator suffices after restoring the original scale. -/
theorem near_factorial (hd : 0 < D) (hr : r.den ≤ N) (ha : |(D:ℝ)*a-r| ≤ ε) :
    Near (D*N.factorial) ε a :=
  (near_factorial_sharp hd hr ha).mono
    (div_le_self ((abs_nonneg _).trans ha) (by exact_mod_cast hd))

end
end Liouville.Coeff
