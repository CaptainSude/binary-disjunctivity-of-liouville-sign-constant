import Liouville.ColorMass
namespace Liouville.Collision
open Finset
noncomputable section

theorem many_windows {S : Finset ℕ} {f : ℕ → ℝ} {τ Y : ℝ}
    (hp : 0 ≤ τ) (hs : (S.card:ℝ) ≤ Y) (hu : ∀ x ∈ S, f x ≤ 1)
    (ht : 2*τ*Y < ∑ x ∈ S, f x) :
    ∃ T ⊆ S, τ*Y < (T.card:ℝ) ∧ ∀ x ∈ T, τ < f x := by
  classical
  refine ⟨S.filter (fun x => τ < f x), filter_subset _ _, ?_,fun x hx => (mem_filter.mp hx).2⟩
  have ha : ∀ x ∈ S, f x ≤ τ + (if τ < f x then (1:ℝ) else 0) := by
    intro x hx
    split
    · linarith [hu x hx]
    linarith
  have hb := sum_le_sum ha
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at hb
  linarith only [ht,hb,mul_le_mul_of_nonneg_right hs hp]

structure Layout where
  V : ℕ
  S : Finset ℕ
  Y : ℝ
  positive : 0 < Y
  size : (S.card:ℝ) ≤ Y
  occupied : Fin V → ℕ → ℝ
  nonneg : ∀ v, ∀ x ∈ S, 0 ≤ occupied v x
  disjoint : ∀ x ∈ S, ∑ v, occupied v x ≤ 1
  pairs : Finset (Fin V × Fin V)
  symmetric : ∀ e ∈ pairs, e.swap ∈ pairs
  overlap : Fin V × Fin V → ℝ

namespace Layout
variable (A : Layout)

def mass (v : Fin A.V) := (∑ x ∈ A.S, A.occupied v x)/A.Y

theorem mass_nonneg (v : Fin A.V) : 0 ≤ A.mass v :=
  div_nonneg (sum_nonneg (A.nonneg v)) A.positive.le

theorem mass_total : ∑ v, A.mass v ≤ 1 := by
  unfold mass
  rw [← sum_div,sum_comm,div_le_iff₀ A.positive,one_mul]
  apply (sum_le_sum A.disjoint).trans
  simpa using A.size

def Shared (τ : ℝ) :=
  ∃ v, ∃ T ⊆ A.S, τ*A.Y < (T.card:ℝ) ∧ ∀ x ∈ T, τ < A.occupied v x

def Mixing (K D ε r : ℝ) :=
  (∀ v, ((A.pairs.filter fun e => e.1 = v).card : ℝ) ≤ D) ∧
  ∀ e ∈ A.pairs, A.overlap e ≤ K*(A.mass e.1*A.mass e.2) +
    ε*Real.sqrt (A.mass e.1*A.mass e.2) + r

theorem shared {K D ε r τ : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (hp : 0 ≤ τ) (hm : A.Mixing K D ε r)
    (ht : K*(D*(2*τ))+ε*D+A.pairs.card*r < ∑ e ∈ A.pairs, A.overlap e) :
    A.Shared τ := by
  obtain ⟨v,hv⟩ := large_color A.mass_nonneg A.mass_total hd hm.1 A.symmetric hk he
    (by positivity) hm.2 ht
  refine ⟨v,many_windows hp A.size (fun x hx => ?_) ((lt_div_iff₀ A.positive).mp hv)⟩
  exact (single_le_sum (fun w _ => A.nonneg w x hx) (mem_univ v)).trans (A.disjoint x hx)

end Layout
end
end Liouville.Collision
