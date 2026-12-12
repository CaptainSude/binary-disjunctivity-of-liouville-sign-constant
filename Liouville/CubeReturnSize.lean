import Liouville.CubeReturnBox
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r p N : ℕ} (j : Index x W)

theorem size_comp :
    size j (r*p) = (offset j r + size j r)/p - offset j r/p := by
  have h := Nat.div_le_div_right (c := r) (Nat.le_add_right (j.val*W-1) W)
  simp only [size,offset,Nat.add_sub_of_le h,Nat.div_div_eq_div_mul]

theorem size_again (hp : 0 < p) :
    size j r ≤ p * size j (r*p) + p ∧ p * size j (r*p) ≤ size j r + p := by
  rw [size_comp]
  let a := offset j r
  let T := size j r
  have ht := Nat.mul_div_le (a+T) p
  have hu := Nat.lt_mul_div_succ (a+T) hp
  have hv := Nat.mul_div_le a p
  have hw := Nat.lt_mul_div_succ a hp
  have hm := Nat.div_le_div_right (c := p) (Nat.le_add_right a T)
  have hn := Nat.mul_le_mul_left p hm
  rw [Nat.mul_succ] at hu hw
  change T ≤ p*((a+T)/p-a/p)+p ∧ p*((a+T)/p-a/p) ≤ T+p
  rw [Nat.mul_sub]
  omega

theorem size_floor (hr : 0 < r) (hw : r*N ≤ W) : N ≤ size j r := by
  have h := Nat.div_le_div_right (c := r) (Nat.add_le_add_left hw (j.val*W-1))
  rw [Nat.add_mul_div_left _ _ hr] at h
  unfold size offset
  omega

theorem return_sizes (hr : 0 < r) (hp : 0 < p) (hw : r*(p*N) ≤ W) :
    p*N ≤ size j r ∧ N ≤ size j (r*p) :=
  ⟨size_floor j hr hw,size_floor j (Nat.mul_pos hr hp) (by rwa [mul_assoc])⟩

theorem side_bound (hr : 0 < r) (hw : r ≤ W) :
    cellSide W r ≤ 6 * size j r := by
  have h := (size_round j hr).1
  have hs := size_floor (N := 1) j hr (by simpa)
  have hl : 2*W/r ≤ 2*(size j r+1) := by
    apply Nat.le_of_mul_le_mul_left _ hr
    apply (Nat.mul_div_le _ _).trans
    linarith
  unfold cellSide
  omega

theorem side_cover (hr : 0 < r) (W : ℕ) : W ≤ cellSide W r * r * 1 := by
  rw [cellSide,mul_one,mul_comm]
  have h := Nat.lt_mul_div_succ (2*W) hr
  exact (show W ≤ r*(2*W/r+1) by omega).trans (Nat.mul_le_mul_left _ (by omega))

theorem cost_count (hr : 0 < r) (hw : r ≤ W) (d : ℕ) :
    (cellSide W r:ℝ)^(d+1) ≤ ((6:ℝ)*(d+1))^(d+1)*cubeCount d (size j r) := by
  have hs := size_floor (N := 1) j hr (by simpa)
  have h := (side_bound j hr hw).trans (Nat.mul_le_mul_left _ (side_scale d (size j r)))
  rw [← mul_assoc] at h
  have hh := Nat.pow_le_pow_left h (d+1)
  rw [mul_pow] at hh
  unfold cubeCount
  exact_mod_cast hh.trans (Nat.mul_le_mul_left _ (count_lower d hs))

end
end Liouville.Interval
