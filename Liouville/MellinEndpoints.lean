import Liouville.MellinInputs
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

variable {J : ℕ}

theorem mid_eq (hx : 0 < X) (hj : 0 < J) :
    mids X J = Ioc ((X-1)/(2*J)) (4*X/J) := by
  ext n
  simp only [mids,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*J),
    Nat.le_div_iff_mul_le hj,mul_comm n (2*J),mul_comm n J]
  constructor
  · rintro ⟨_,h₁,h₂⟩
    exact ⟨by omega,h₂⟩
  rintro ⟨h₁,h₂⟩
  have hp : 0 < n := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at h₁; simp at h₁
  exact ⟨⟨hp,(Nat.le_mul_of_pos_left n hj).trans h₂⟩,by omega,h₂⟩

theorem end_size (hx : 16 ≤ X) (hj : 0 < J) (hjx : J^4 ≤ X) :
    X ≤ ((X-1)/(2*J))^4 := by
  let M := (X-1)/(2*J)
  have he : 2*J*J < X := by
    by_cases h : J ≤ 2
    · nlinarith
    nlinarith [Nat.mul_le_mul_right (J^2) (show 2 ≤ J^2 by nlinarith)]
  have hm : J ≤ M := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm]
    omega
  have ht : 2 ≤ M := by
    by_contra! h
    have : J = 1 := by omega
    unfold M at h
    rw [this] at h
    omega
  have hs : X ≤ (M+1)*(2*J) := by
    have hl := Nat.lt_div_mul_add (a:=X-1) (by positivity : 0 < 2*J)
    change X-1 < M*(2*J)+2*J at hl
    rw [add_mul,one_mul]
    omega
  change X ≤ M^4
  apply hs.trans
  nlinarith [Nat.mul_le_mul_left (M+1) (Nat.mul_le_mul_left 2 hm),
    Nat.mul_le_mul_right (M^2) (show 4 ≤ M^2 by nlinarith)]

end
end Liouville.Mellin
