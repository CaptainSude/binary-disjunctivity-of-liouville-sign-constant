import Liouville.WaveModes
namespace Liouville.Abelian
open Finset Sliding Fit Collision
noncomputable section

variable {b q m x H X d n : ℕ} {Y U K L η E : ℝ}

theorem clock_box {c : ℝ} (hy : 0 ≤ Y) (hx : X ≤ x)
    (hh : Y*H ≤ X) (h0 : |clock Y c x 0| ≤ 1) (i : ℕ) (hi : i < H) :
    |clock Y c x i| ≤ 2 := by
  have hl := clock_mono hy c x (Nat.zero_le i)
  have hp : (0:ℝ) < (x+1:ℕ) := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < ((x+1+i:ℕ):ℝ)/((x+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at h
  have ht : Y*(((x+1+i:ℕ):ℝ)/((x+1:ℕ):ℝ)-1) ≤ 1 := by
    rw [mul_sub,← mul_div_assoc,mul_one,sub_le_iff_le_add,div_le_iff₀ hp]
    have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi.le) hy).trans hh
    push_cast at *
    linarith [show (X:ℝ) ≤ x by exact_mod_cast hx]
  have hd := (mul_le_mul_of_nonneg_left h hy).trans ht
  rw [abs_le] at h0 ⊢
  unfold clock at *
  simp only [Nat.add_zero] at *
  constructor <;> linarith

theorem tones_allowed {P : Fin m → Wave b} {w : Fin b → ℝ}
    (hp : Budget P U) (hY : 0 ≤ Y)
    (hw : ∀ j, Y*|w j| ≤ (X:ℝ)^d) (hu : b*U ≤ X) (i : Fin (Fintype.card (Index m q))) :
    (tones P q Y w i).allowed X (d+1) := by
  let W := P (enumModes m q i).1
  change |Y*(W.freq ⬝ᵥ w)| ≤ _
  have hb (j) : |(Y • w) j| ≤ (X:ℝ)^d := by
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hY]
    exact hw j
  have ht := pair_bound (u := W.freq) (hp _).2 hb
  rw [dotProduct_smul,smul_eq_mul,← mul_assoc] at ht
  rw [pow_succ,mul_comm ((X:ℝ)^d)]
  exact ht.trans (mul_le_mul_of_nonneg_right hu (by positivity))

def Corrected (a : ℝ → Fin b → ℝ) (f : Fin q → ℝ → Fin b → ℝ) (E : ℝ) :=
  ∀ r t u, |t| ≤ 2 → |u| ≤ 2 → ∀ j,
    |((f r t - a t) - (f r u - a u)) j| ≤ E*|t-u|

theorem Corrected.track {a : ℝ → Fin b → ℝ} {f : Fin q → ℝ → Fin b → ℝ}
    {w : Fin b → ℝ} (hc : Corrected a f E) (ha : TracksAt a w 2 L) (r : Fin q) :
    TracksAt (f r) w 2 (L+E) := by
  intro t u ht hu j
  rw [add_mul]
  apply le_trans _ (add_le_add (ha t u ht hu j) (hc r t u ht hu j))
  apply le_trans _ (abs_add_le _ _)
  simp only [Pi.sub_apply]
  exact le_of_eq (by congr 1; ring)

end
end Liouville.Abelian
