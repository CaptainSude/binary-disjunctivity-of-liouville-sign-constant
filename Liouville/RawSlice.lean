import Liouville.CubeRatio
namespace Liouville.Interval
open Fit Finset Residues Subgrid
noncomputable section
variable {x d T : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

def rawSum (g w : Row) (z : ℚ) (L r start : ℕ) (u : Directions s f) :=
  ∑ b : Box d L with residueDir s f r b = u, values s f g w z r start b

def rawError (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) (u : Directions s f) :=
  (p:ℝ)^(d+1) * rawSum s f g w z (size j p) p (offset j p) u -
    rawSum s f g w z T 1 (j.val*T-1) u

theorem raw_eq (g w : Row) (z : ℚ) (L r start : ℕ) (u : Directions s f) (hl : 0 < L) :
    rawSum s f g w z L r start u =
      cubeCount d L * sliceMean s f g w z L r start u := by
  have hp := count_pos d hl
  unfold cubeCount sliceMean rawSum
  rw [mul_div_cancel₀ _ (by positivity)]

def volumeCost (d : ℕ) : ℝ := ((d:ℝ)+1)^(d+1)

theorem volume_bound (d T : ℕ) (ht : 0 < T) :
    (T:ℝ)^(d+1) ≤ volumeCost d * cubeCount d T := by
  unfold volumeCost cubeCount
  have h := Nat.pow_le_pow_left (side_scale d T) (d+1)
  rw [mul_pow] at h
  exact_mod_cast h.trans (Nat.mul_le_mul_left _ (count_lower d ht))

theorem raw_to_mean (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) (u : Directions s f)
    {δ ε K : ℝ} (he : 0 ≤ ε) (ht : 0 < T) (hl : 0 < size j p)
    (hb : |sliceMean s f g w z (size j p) p (offset j p) u| ≤ sliceWeight s f * K)
    (hr : |cubeCount d (size j p)*(p:ℝ)^(d+1)-cubeCount d T| ≤ 2*δ*cubeCount d T)
    (ha : |rawError s f g w z j p u| ≤ sliceWeight s f * ε * (T:ℝ)^(d+1)) :
    |sliceDiff s f g w z j p u| ≤ sliceWeight s f * (ε * volumeCost d + 2*δ*K) := by
  let m := sliceMean s f g w z (size j p) p (offset j p) u
  have hc : 0 < cubeCount d T := by unfold cubeCount; exact_mod_cast count_pos d ht
  have hw := sliceWeight_pos s f
  have h : cubeCount d T * sliceDiff s f g w z j p u =
      rawError s f g w z j p u -
      (cubeCount d (size j p)*(p:ℝ)^(d+1)-cubeCount d T)*m := by
    rw [rawError,raw_eq _ _ _ _ _ _ _ _ _ hl,raw_eq _ _ _ _ _ _ _ _ _ ht]
    unfold sliceDiff m
    ring
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc,← abs_mul,h,abs_of_pos hc]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add (ha.trans (mul_le_mul_of_nonneg_left (volume_bound _ _ ht)
    (mul_nonneg hw he))) (mul_le_mul hr hb (abs_nonneg _) ((abs_nonneg _).trans hr))).trans_eq
  ring

def RawSlices (s v : Finset (Band a x)) (g w : Row) (z : ℚ) (d T B n : ℕ) (ε : ℝ) :=
  ∀ j : Index x T, ∀ f : SliceIndex s d, ∃ bad : Finset ℕ, Reduction B n bad ∧
    ∀ i : v, prime v i ∉ bad → |rawError s f.1 g w z j (prime v i) f.2| ≤
      sliceWeight s f.1 * ε * (T:ℝ)^(d+1)

end
end Liouville.Interval
