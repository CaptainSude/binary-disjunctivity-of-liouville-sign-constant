import Liouville.ClusterPackGreedy
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

def mass (P : Finset (Finset α)) := ∑ A ∈ P, A.card

theorem minor (hu : ∀ A ∈ P, u ≤ A.card) : u*P.card ≤ mass P := by
  apply le_trans _ (sum_le_sum hu)
  simp [mul_comm]

theorem moment (hv : ∀ A ∈ P, A ⊆ V) :
    mass P ^ 2 ≤ V.card * ∑ A ∈ P, ∑ B ∈ P, (A ∩ B).card := by
  let a (x : α) (A : Finset α) := if x ∈ A then (1:ℕ) else 0
  have h₁ : ∑ x ∈ V, ∑ A ∈ P, a x A = mass P := by
    rw [sum_comm,mass]
    apply sum_congr rfl
    intro A hA
    unfold a
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hv A hA hx)
  have h₂ : ∑ x ∈ V, (∑ A ∈ P, a x A)^2 = ∑ A ∈ P, ∑ B ∈ P, (A ∩ B).card := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro A hA
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    have he (x : α) : a x B * a x A = if x ∈ A ∩ B then 1 else 0 := by
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [a,ha,hb]
    simp only [he,sum_boole,Nat.cast_id]
    congr 1
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hv A hA (mem_inter.mp hx).1)
  have h := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) (fun x => ∑ A ∈ P, a x A)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h₁,h₂] using h

theorem weak_total (hs : Sparse k P) :
    ∑ A ∈ P, ∑ B ∈ P, (A ∩ B).card ≤ mass P + k*P.card^2 := by
  trans ∑ A ∈ P, (A.card + ∑ _B ∈ P, k)
  · apply sum_le_sum
    intro A hA
    trans ∑ B ∈ P, ((if A = B then A.card else 0) + k)
    · apply sum_le_sum
      intro B hB
      by_cases h : A = B
      · subst B; simp
      simp only [if_neg h,zero_add]
      exact (hs A hA B hB h).le
    simp [sum_add_distrib,hA]
  rw [sum_add_distrib,mass]
  simp [sq,mul_comm,mul_left_comm]

theorem local_mass (hv : ∀ A ∈ P, A ⊆ V) (hs : Sparse k P)
    (hu : ∀ A ∈ P, u ≤ A.card) (hl : 2*k*V.card ≤ u^2) :
    mass P ≤ 2*V.card := by
  have he := (moment hv).trans (Nat.mul_le_mul_left _ (weak_total hs))
  have hh : 2*k*V.card*P.card^2 ≤ mass P ^ 2 := (Nat.mul_le_mul_right (P.card^2) hl).trans (by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (minor hu) 2)
  nlinarith


end
end Liouville.ClusterPack
