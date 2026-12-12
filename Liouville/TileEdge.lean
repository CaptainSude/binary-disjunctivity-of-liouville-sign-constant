import Liouville.TilePair
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {k M W T x : ℕ} {A G : ℕ → ℝ}

def atOrigin (w : Fin k → Bit) (M W : ℕ) (A : ℕ → ℝ) (n : ℕ) :=
  (∑ r ∈ reduced M W, pairTest (fun i => orientSite w A i (n+i.val*(M+1+r)))) /
    (reduced M W).card

theorem origin_unit (hk : 0 < k) (w : Fin k → Bit) (M W n : ℕ)
    (ha : ∀ j, A j ∈ Set.Icc (0:ℝ) 1) : atOrigin w M W A n ∈ Set.Icc (0:ℝ) 1 := by
  have h (r : ℕ) := pair_unit hk (fun i : Fin k => match_unit (w i) (ha (n+i.val*(M+1+r))))
  unfold atOrigin orientSite
  refine ⟨div_nonneg (sum_nonneg fun r _ => (h r).1) (by positivity),?_⟩
  by_cases e : (reduced M W).card = 0
  · simp [e]
  apply (div_le_iff₀ (by positivity : 0 < ((reduced M W).card:ℝ))).mpr
  simpa using sum_le_sum (s := reduced M W) fun r _ => (h r).2

theorem origin_mean (w : Fin k → Bit) (x M W : ℕ) (A : ℕ → ℝ) :
    meanOn x (atOrigin w M W A) = roughScore w x M W A := by
  unfold roughScore roughWeight
  simp only [ite_mul,zero_mul,one_div,inv_mul_eq_div,← sum_filter]
  unfold meanOn weightedSum atOrigin orientSite
  simp only [mul_div_assoc',← sum_div,mul_sum]
  rw [sum_comm,div_right_comm]
  rfl

theorem edge (hk : 0 < k) (w : Fin k → Bit) (M W T : ℕ)
    (ha : ∀ j, A j ∈ Set.Icc (0:ℝ) 1) :
    let S := (∑ a ∈ range T, atOrigin w M W A a)*((reduced M W).card:ℝ)
    tilePair w T M W A ≤ S ∧ S ≤ tilePair w T M W A + (reduced M W).card*(k*(2*M):ℕ) := by
  let B := k*(2*M)
  let H := fun r a => pairTest (fun i => orientSite w A i (a+i.val*(M+1+r)))
  let R := fun r a => if inside k T a (M+1+r) then H r a else 0
  have eq : tilePair w T M W A = ∑ r ∈ reduced M W, ∑ a ∈ range T, R r a := by
    unfold tilePair tileSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    unfold piece R H pairTest
    split <;> simp
  have h (r : ℕ) (hr : r ∈ reduced M W) :
      ∑ a ∈ range T, (H r a - R r a) ∈ Set.Icc (0:ℝ) B := by
    have hu (a : ℕ) : H r a ∈ Set.Icc (0:ℝ) 1 :=
      pair_unit hk (fun i => match_unit (w i) (ha _))
    constructor
    · apply sum_nonneg
      intro a _
      unfold R
      split <;> simp [(hu a).1]
    rw [← sum_range_add_sum_Ico _ (Nat.sub_le T B)]
    have hz : ∑ a ∈ range (T-B), (H r a - R r a) = 0 := by
      apply sum_eq_zero
      intro a he
      have hi : inside k T a (M+1+r) := by
        intro i
        have hl := mem_range.mp (mem_filter.mp hr).1
        have hq : i.val*(M+1+r) ≤ B := Nat.mul_le_mul i.isLt.le (by omega)
        have := mem_range.mp he
        omega
      simp [R,hi]
    rw [hz,zero_add]
    have hh (a : ℕ) (_ : a ∈ Ico (T-B) T) : H r a - R r a ≤ 1 := by
      unfold R
      split <;> simp [(hu a).2]
    refine (sum_le_sum hh).trans ?_
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
    exact_mod_cast (by omega : T-(T-B) ≤ B)
  dsimp only
  rw [eq]
  have e : (∑ a ∈ range T, atOrigin w M W A a)*((reduced M W).card:ℝ) =
      ∑ r ∈ reduced M W, ∑ a ∈ range T, H r a := by
    unfold atOrigin H
    rw [← sum_div,sum_comm]
    by_cases hz : (reduced M W).card = 0
    · simp [card_eq_zero.mp hz]
    exact div_mul_cancel₀ _ (by positivity)
  rw [e]
  have h1 := sum_nonneg (s := reduced M W) fun r hr => (h r hr).1
  have h2 := sum_le_sum (s := reduced M W) fun r hr => (h r hr).2
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at h1 h2
  exact ⟨sub_nonneg.mp h1,by unfold B at h2; linarith⟩

end
end Liouville.Residues.Cyclic
