import Liouville.ShiftGeometry
namespace Liouville.Collision
open Finset
noncomputable section

def bucket (P x : ℝ) (q : ℕ) := ⌊100*P*x/q⌋₊

variable {P x y Y : ℝ} {p q : ℕ}

theorem bucket_bound (hp : 0 < P) (hq : P ≤ q) (hx : 0 ≤ x) (hy : x ≤ 2*Y) :
    (bucket P x q:ℝ) ≤ 200*Y := by
  have ht := hp.trans_le hq
  apply (Nat.floor_le (by positivity : 0 ≤ 100*P*x/q)).trans
  rw [div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_right hq hx,mul_le_mul_of_nonneg_right hy ht.le]

theorem bucket_cross (hp : 0 < P) (hq : P ≤ q ∧ (q:ℝ) ≤ 2*P)
    (hr : P ≤ p ∧ (p:ℝ) ≤ 2*P) (hy : 0 ≤ y)
    (h : bucket P x q = bucket P y p) : p*x-q*y ≤ P/25 := by
  have ht := hp.trans_le hq.1
  have hu := hp.trans_le hr.1
  have ha : 100*P*x/q < 100*P*y/p + 1 := by
    have hl := Nat.lt_floor_add_one (100*P*x/q)
    rw [← bucket,h,bucket] at hl
    exact hl.trans_le (add_le_add (Nat.floor_le (by positivity)) le_rfl)
  field_simp at ha
  have hb := mul_le_mul hq.2 hr.2 hu.le (by positivity)
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,hb]

theorem bucket_near (hp : 0 < P) (hq : P ≤ q ∧ (q:ℝ) ≤ 2*P)
    (hr : P ≤ p ∧ (p:ℝ) ≤ 2*P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : bucket P x q = bucket P y p) : |p*x-q*y| ≤ P/10 := by
  have ha := bucket_cross hp hq hr hy h
  have hb := bucket_cross hp hr hq hx h.symm
  rw [abs_le]
  constructor <;> linarith

theorem bucket_distinct (hp : 0 < P) (hq : P ≤ q ∧ (q:ℝ) ≤ 2*P)
    (hx : 0 ≤ x) (hxy : x+1 ≤ y) : bucket P x q ≠ bucket P y q := by
  intro h
  have hu := bucket_cross hp hq hq hx h.symm
  linarith only [hp,hq.1,hu,mul_le_mul_of_nonneg_left hxy (hp.trans_le hq.1).le]

end
end Liouville.Collision
