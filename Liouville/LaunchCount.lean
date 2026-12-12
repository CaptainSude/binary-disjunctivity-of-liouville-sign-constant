import Liouville.LaunchDense

namespace Liouville.Launch
open Finset Collision
noncomputable section
open scoped Classical
variable {E : Finset Pair} {A : Finset (Pair × Pair)} {B : Finset ℕ}
    {f : Pair → ℕ} {Y α : ℝ} {N k : ℕ}

/-- Count ordered edges across fibers. Charge each small fiber the
threshold squared, and each excluded fiber its full possible contribution. -/
theorem count (hy : 10 ≤ Y) (ha : 0 < α) (hk : 0 < k)
    (hn : 2*(k:ℝ) ≤ α/1000*N) (he : α*Y*N ≤ (E.card:ℝ))
    (hf : ∀ a ∈ E, (f a:ℝ) ≤ 200*Y)
    (hc : ∀ j, (E.filter fun a => f a = j).card ≤ N)
    (hb : (B.card:ℝ) ≤ α/4*Y)
    (hl : ∀ j, j ∉ B → ∀ t ⊆ E.filter (fun a => f a = j), t.card = k+1 →
      ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (a,b) ∈ A) :
    (α/1000)^2/(16*(k:ℝ))^2 * Y*(N:ℝ)^2 ≤ (A.card:ℝ) := by
  let m := α/1000*N
  let K := (16*(k:ℝ))^2
  let D := range (⌊200*Y⌋₊+1)
  let S (j : ℕ) := E.filter fun a => f a = j
  let T (j : ℕ) := A.filter fun e => f e.1 = j
  have hm : 0 ≤ m := by unfold m; positivity
  have hK : 0 < K := by unfold K; positivity
  have hd : (D.card:ℝ) ≤ 201*Y := by
    rw [show D.card = _ from card_range _,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 200*Y)]
  have hsum : ∑ j ∈ D, ((S j).card:ℝ) = E.card := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (s := E) (t := D) (f := f)
      (fun a h => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hf a h))))).symm
  have htotal : ∑ j ∈ D, ((T j).card:ℝ) ≤ A.card := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((sum_card_fiberwise_eq_card_filter A D
      (fun e => f e.1)).trans_le (card_filter_le _ _))
  have hcell (j : ℕ) :
      m*(S j).card ≤ m^2 + (if j ∈ B then m*N else 0) + K*(T j).card := by
    by_cases hj : j ∈ B
    · rw [if_pos hj]
      have ht : ((S j).card:ℝ) ≤ N := Nat.cast_le.mpr (hc j)
      exact (mul_le_mul_of_nonneg_left ht hm).trans
        ((le_add_of_nonneg_left (sq_nonneg m)).trans (le_add_of_nonneg_right (by positivity)))
    rw [if_neg hj,add_zero]
    by_cases h : m ≤ ((S j).card:ℝ)
    · have hs : 2*k ≤ (S j).card := by exact_mod_cast hn.trans h
      have hu := dense (R := fun x y => (x,y) ∈ A) hk hs (hl j hj)
      have ht : ((S j).card:ℝ)^2 ≤ K*(T j).card := by
        unfold K
        norm_cast
        apply hu.trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro e he'
        obtain ⟨h₁,h₂⟩ := (@mem_filter (Pair × Pair) (fun e => (e.1,e.2) ∈ A)
          (fun _ => Classical.propDecidable _) _ _).mp he'
        exact mem_filter.mpr ⟨h₂,(mem_filter.mp (mem_product.mp h₁).1).2⟩
      apply le_trans _ (ht.trans (le_add_of_nonneg_left (sq_nonneg m)))
      rw [sq]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge h) hm).trans
      (by rw [sq]; exact le_add_of_nonneg_right (by positivity))
  have hu := sum_le_sum (s := D) fun j _ => hcell j
  rw [← mul_sum,hsum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← sum_filter,sum_const,nsmul_eq_mul,← mul_sum] at hu
  have hb' : ((D.filter fun j => j ∈ B).card:ℝ) ≤ α/4*Y :=
    (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))).trans hb
  have hmain : m*(α*Y*N) ≤ 201*Y*m^2 + α/4*Y*(m*N) + K*A.card := by
    exact (mul_le_mul_of_nonneg_left he hm).trans (hu.trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hb' (by positivity))) (mul_le_mul_of_nonneg_left htotal hK.le)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm (A.card:ℝ)]
  have hY : 0 ≤ Y := by linarith
  unfold m at hmain
  linarith only [hmain,show 0 ≤ (α/1000)^2*Y*(N:ℝ)^2 by positivity]
end
end Liouville.Launch
