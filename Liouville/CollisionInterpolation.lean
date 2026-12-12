import Liouville.CollisionPacking
import Mathlib.Algebra.Polynomial.Div
namespace Liouville.Collision
open Finset Polynomial
noncomputable section

def cost (r R : ℝ) : ℕ → ℝ → ℝ
  | 0, K => K
  | n+1, K => K + (R+1)*cost r R n (2*K/r)

theorem cost_nonneg {r R K : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ cost r R n K := by
  induction n generalizing K with
  | zero => exact hK
  | succ n ih =>
    rw [cost]
    exact add_nonneg hK (mul_nonneg (by positivity) (ih (by positivity)))

theorem interpolate {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (u : ℝ → ℝ) (x y : ℝ)
    (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) {S : Finset ℝ} (hs : S.card = n+1)
    (sep : ∀ t ∈ S, ∀ s ∈ S, t ≠ s → r ≤ |u t-u s|)
    (hx : ∀ t ∈ S, |x-u t| ≤ R) (hy : ∀ t ∈ S, |y-u t| ≤ R)
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ t ∈ S, |p.eval (u t)| ≤ K) :
    |p.eval x| ≤ cost r R n K ∧
    |p.eval x - p.eval y| ≤ cost r R n K * |x-y| := by
  induction n generalizing S p K with
  | zero =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
    have h := hb a ha
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at h ⊢
    simp only [eval_C,cost,sub_self,abs_zero] at h ⊢
    exact ⟨h,by positivity⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := u a)
    have hd : q.natDegree ≤ n := by
      by_cases hz : q = 0
      · simp [hz]
      have hl := natDegree_sub_le p (C (p.eval (u a)))
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) hz,natDegree_X_sub_C,natDegree_C] at hl
      omega
    have he (z : ℝ) : p.eval z - p.eval (u a) = (z-u a)*q.eval z := by
      simpa using congrArg (eval z) hq
    have hq' : ∀ t ∈ S.erase a, |q.eval (u t)| ≤ 2*K/r := by
      intro t ht
      obtain ⟨hn,ht⟩ := mem_erase.mp ht
      rw [le_div_iff₀' hr]
      apply (mul_le_mul_of_nonneg_right (sep t ht a ha hn) (abs_nonneg _)).trans
      rw [← abs_mul,← he]
      linarith only [abs_sub (p.eval (u t)) (p.eval (u a)),hb t ht,hb a ha]
    have hm := erase_subset a S
    obtain ⟨h₁,h₂⟩ := ih hd (by rw [card_erase_of_mem ha,hs]; omega)
      (fun t ht s h => sep t (hm ht) s (hm h)) (fun t ht => hx t (hm ht))
      (fun t ht => hy t (hm ht)) (by positivity) hq'
    let B := cost r R n (2*K/r)
    have hB : 0 ≤ B := cost_nonneg hr hR (by positivity) n
    rw [cost]
    constructor
    · have hl : |x-u a| * |q.eval x| ≤ R*B :=
        mul_le_mul (hx a ha) h₁ (abs_nonneg _) hR
      rw [← abs_mul,← he] at hl
      change _ ≤ K+(R+1)*B
      linarith only [hl,hB,hb a ha,abs_sub_abs_le_abs_sub (p.eval x) (p.eval (u a))]
    have hi : p.eval x - p.eval y = (x-y)*q.eval x + (y-u a)*(q.eval x-q.eval y) := by
      linarith only [he x,he y]
    rw [hi]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hl := mul_le_mul (hy a ha) h₂ (abs_nonneg _) hR
    change _ ≤ (K+(R+1)*B)*|x-y|
    change _ ≤ B at h₁
    change _ ≤ R*(B*|x-y|) at hl
    linarith only [hl,mul_le_mul_of_nonneg_left h₁ (abs_nonneg (x-y)),
      mul_nonneg hk (abs_nonneg (x-y))]

end
end Liouville.Collision
