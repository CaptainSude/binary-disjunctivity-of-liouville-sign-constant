import Liouville.FreezeUniform
namespace Liouville.Subgrid
open Finset Interval
noncomputable section

def SplitAt {k d : ℕ} (N : ℕ) (L : ℝ) (c : Index k d → ℝ) :=
  ∃ (a : Index k d → ℤ) (v : Index k d → ℝ),
    (∀ i, |v i| ≤ allowance k d L*(scale k d)^(k*d)) ∧
    ∀ z : Fin k → ℤ, poly c (fun i => (z i:ℝ)) =
      (intPoly a z:ℝ) + poly v (fun i => (z i:ℝ)/N)

def CharacterInput {k d B : ℕ} (N : ℕ) (F : BoxTest k) (η L haar : ℝ)
    (coeff : Fin B → Index k d → ℝ) :=
  ∀ q : ℕ, 0 < q → q ≤ N → ∀ b : Fin k → ℕ, (∀ i, b i < q) →
    η/4 < |boxMean (N/q) (sample F q b) - haar| →
    ∃ h : Fin B, ∃ y : Multi k d → ℝ,
      (∀ z : Fin k → ℕ, poly (coeff h) (fun i => (q:ℝ)*z i + b i) =
        clearing k d * choosePoly y z) ∧
      ∀ m, 1 ≤ deg m → Near (y m) (L/((N/q:ℕ):ℝ)^deg m)

def enough (k d Y N : ℕ) (L η : ℝ) :=
  Y ≤ N ∧ 2*allowance k d L*(scale k d)^(k*d)*(Y:ℝ)^2 < N ∧
    16*(k:ℝ)*2^k*Y ≤ η*N

theorem threshold (k d : ℕ) (L : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ R : ℕ, ∀ Y N : ℕ, 2 ≤ Y → R*Y^2 ≤ N → enough k d Y N L η := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 (max (2*allowance k d L*(scale k d)^(k*d))
    (16*(k:ℝ)*2^k/η)))
  refine ⟨R,fun Y N hy hn => ?_⟩
  simp only [max_lt_iff] at hR
  have hp : 0 < Y := by omega
  have hr : 0 < R := by exact_mod_cast (by linarith [hR.1] : (0:ℝ) < R)
  have hsq : Y ≤ Y^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hp
  have ht : (R:ℝ)*Y^2 ≤ N := by exact_mod_cast hn
  refine ⟨hsq.trans ((Nat.le_mul_of_pos_left _ hr).trans hn),
    (mul_lt_mul_of_pos_right hR.2.1 (by positivity : 0 < (Y:ℝ)^2)).trans_le ht,?_⟩
  have h₁ := ((div_lt_iff₀ he).mp hR.2.2).le
  have h₂ : (R:ℝ)*Y ≤ N := by exact_mod_cast (Nat.mul_le_mul_left R hsq).trans hn
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) Y),
    mul_le_mul_of_nonneg_left h₂ he.le]

variable {k d B Y N : ℕ} {L η : ℝ} {F : BoxTest k}

theorem enough.raw (h : enough k d Y N L η) (he : 0 < η) (hf : ∀ n, |F n| ≤ 1)
    {p : ℕ} (hp : Nat.Prime p) (hy : p ≤ Y) (t : BlockPoint k p)
    (hg : |gridMean N p (digitRow t) F - boxMean N F| ≤ η) :
    |boxError t (onBox N F)| ≤ 2*η*(N:ℝ)^k := by
  have hn := hy.trans h.1
  apply normalized_grid t hp.pos hn he _ F hf hg
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hp.pos : 0 < (p:ℝ))
  have hl := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy)
    (show 0 ≤ 16*(k:ℝ)*2^k by positivity)
  linarith [h.2.2,mul_le_mul_of_nonneg_left (floor_grid hp.pos hn).2 he.le]

theorem alternatives (h : enough k d Y N L η) (hy : 2 ≤ Y) (he : 0 < η) (hl : 1 ≤ L)
    (hf : ∀ n, |F n| ≤ 1) {haar : ℝ} {coeff : Fin B → Index k d → ℝ}
    (hχ : CharacterInput N F η L haar coeff) :
    (∃ i, SplitAt N L (coeff i)) ∨
    ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint k p,
        |boxError t (onBox N F)| ≤ 2*η*(N:ℝ)^k := by
  classical
  let bad := (range (Y+1)).filter fun p => p.Prime ∧ ∃ t : BlockPoint k p,
    η < |gridMean N p (digitRow t) F - boxMean N F|
  by_cases hb : bad.card ≤ B
  · right
    refine ⟨bad,hb,fun p hp hpy hn t => h.raw he hf hp hpy t (le_of_not_gt fun hx =>
      hn (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,t,hx⟩))⟩
  left
  let W : Witnesses B bad := {
    k := k
    H := Fin B
    count := (Fintype.card_fin B).le
    d := d
    Y := Y
    N := N
    L := L
    coeff := coeff
    pos := lt_of_lt_of_le (by omega) h.1
    size := hl
    large := h.2.1
    prime := fun p hp => (mem_filter.mp hp).2.1
    limit := fun p hp => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    width := h.1
    F := F
    bounded := hf
    haar := haar
    δ := η
    tolerance := he
    discrepancy := fun p hp => by
      obtain ⟨t,ht⟩ := (mem_filter.mp hp).2.2
      exact ⟨digitRow t,fun i => (t i).isLt,ht⟩
    edge := h.2.2
    leibman := hχ }
  exact W.find (lt_of_not_ge hb)

end
end Liouville.Subgrid
