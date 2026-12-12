import Liouville.Chunks

/-! Two noisy predictions of the same ternary block. Use a prior for the
local signs to construct a marginal label prior and its reverse channel.
Composing this reverse channel with the past predictor gives a joint code
for the two sign windows. The marginal price cancels exactly. -/
namespace Liouville.Residues
open Finset
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {B X Y : ℕ}

/-- A normalized pair of finite priors. -/
structure Bridge (U V : Type) [Fintype U] [Fintype V] (B : ℕ) where
  past : U → ℝ
  near : V → ℝ
  past_pos : ∀ u, 0 < past u
  near_pos : ∀ v, 0 < near v
  past_sum : ∑ u, past u = 1
  near_sum : ∑ v, near v = 1
  f : U → Block B
  g : V → Block B
  t : ℝ
  ht : 0 < t

namespace Bridge
variable (C : Bridge U V B)

def marginal (d : Block B) := ∑ v, C.near v * channel C.t (C.g v) d

theorem marginal_pos [Nonempty V] (d : Block B) : 0 < C.marginal d :=
  sum_pos (fun v _ => mul_pos (C.near_pos v) (channel_pos C.ht _ _)) univ_nonempty

theorem marginal_total : ∑ d, C.marginal d = 1 := by
  unfold marginal
  rw [sum_comm]
  simp only [← mul_sum,channel_total C.ht,mul_one,C.near_sum]

def reverse (d : Block B) (v : V) :=
  C.near v * channel C.t (C.g v) d / C.marginal d

variable [Nonempty V]

theorem reverse_pos (d : Block B) (v : V) : 0 < C.reverse d v :=
  div_pos (mul_pos (C.near_pos v) (channel_pos C.ht _ _)) (C.marginal_pos d)

theorem reverse_total (d : Block B) : ∑ v, C.reverse d v = 1 := by
  unfold reverse
  rw [← sum_div]
  exact div_self (C.marginal_pos d).ne'

def joint (z : U × V) :=
  ∑ d, C.past z.1 * channel C.t (C.f z.1) d * C.reverse d z.2

theorem joint_pos (z : U × V) : 0 < C.joint z :=
  sum_pos (fun d _ => mul_pos (mul_pos (C.past_pos _) (channel_pos C.ht _ _))
    (C.reverse_pos d _)) univ_nonempty

theorem joint_total : ∑ z, C.joint z = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl ?_) C.past_sum
  intro u _
  unfold joint
  rw [sum_comm]
  simp only [← mul_sum,C.reverse_total,mul_one,channel_total C.ht]

theorem price (u : U) (v : V) (d : Block B) :
    -Real.log (C.marginal d) + -Real.log (C.joint (u,v)) ≤
      -Real.log (C.past u) + -Real.log (C.near v) +
      (B * (4*C.t) + (mistakes (C.f u) d + mistakes (C.g v) d) * (-Real.log C.t)) := by
  have hp := mul_pos (C.past_pos u) (channel_pos C.ht (C.f u) d)
  have h : C.past u * channel C.t (C.f u) d * C.reverse d v ≤ C.joint (u,v) :=
    single_le_sum (f := fun r => C.past u * channel C.t (C.f u) r * C.reverse r v)
      (fun r _ => (mul_pos (mul_pos (C.past_pos _) (channel_pos C.ht _ _))
        (C.reverse_pos r _)).le) (mem_univ d)
  have hl := Real.log_le_log (mul_pos hp (C.reverse_pos d v)) h
  rw [Real.log_mul hp.ne' (C.reverse_pos d v).ne',
    Real.log_mul (C.past_pos u).ne' (channel_pos C.ht _ _).ne',reverse,
    Real.log_div (mul_pos (C.near_pos v) (channel_pos C.ht _ _)).ne' (C.marginal_pos d).ne',
    Real.log_mul (C.near_pos v).ne' (channel_pos C.ht _ _).ne'] at hl
  linarith [channel_cost C.ht (C.f u) d, channel_cost C.ht (C.g v) d]

theorem cost (h : 0 < mass X Y) (u : ℕ → U) (v : ℕ → V) (d : ℕ → Block B) :
    mass X Y * entropy X Y d + mass X Y * entropy X Y (fun n => (u n,v n)) ≤
      weightedSum X Y (fun n => -Real.log (C.past (u n))) +
      weightedSum X Y (fun n => -Real.log (C.near (v n))) +
      (mass X Y * (B * (4*C.t)) +
        weightedSum X Y (fun n => mistakes (C.f (u n)) (d n) +
          mistakes (C.g (v n)) (d n)) * (-Real.log C.t)) := by
  refine (add_le_add (entropy_prior h d C.marginal C.marginal_pos C.marginal_total)
    (entropy_prior h (fun n => (u n,v n)) C.joint C.joint_pos C.joint_total)).trans ?_
  unfold weightedSum mass
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp only
  simp only [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (C.price _ _ _) (by positivity)

end Bridge

def sharedInfo (X Y : ℕ) (u : ℕ → U) (v : ℕ → V) :=
  entropy X Y u + entropy X Y v - entropy X Y (fun n => (u n,v n))

def pairErrors (X Y : ℕ) (d l r : ℕ → Block B) :=
  weightedSum X Y (fun n => mistakes (l n) (d n) + mistakes (r n) (d n)) / mass X Y

/-- No independence or stationarity hypothesis. The two windows may have
different alphabets. Errors are counted in symbols per block. -/
theorem remote_entropy (h : 0 < mass X Y) (u : ℕ → U) (v : ℕ → V)
    (d : ℕ → Block B) (f : U → Block B) (g : V → Block B) {t : ℝ} (ht : 0 < t) :
    entropy X Y d ≤ sharedInfo X Y u v + 2 * Real.log 2 + B * (4*t) +
      pairErrors X Y d (f ∘ u) (g ∘ v) * (-Real.log t) := by
  letI : Nonempty V := ⟨v 0⟩
  let C : Bridge U V B :=
    ⟨smooth X Y u,smooth X Y v,smooth_pos X Y u h,smooth_pos X Y v h,
      smooth_total X Y u h,smooth_total X Y v h,f,g,t,ht⟩
  have hc := C.cost h u v d
  dsimp only [C] at hc
  have hu := smooth_cost X Y u h 1
  have hv := smooth_cost X Y v h 1
  simp only [Nat.cast_one,div_one] at hu hv
  apply le_of_mul_le_mul_left _ h
  unfold sharedInfo pairErrors
  rw [mul_add,← mul_assoc (mass X Y),mul_div_cancel₀ _ h.ne']
  simp only [Function.comp_apply]
  linarith

end
end Liouville.Residues
