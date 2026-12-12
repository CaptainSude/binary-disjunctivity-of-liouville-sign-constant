import Liouville.LaunchLocal
import Liouville.LaunchPeriods
namespace Liouville.Launch
open Finset Sliding Fit NilCatalog
noncomputable section
open scoped Classical
variable {d k q x H : ℕ} {δ : ℝ} {L : Finset (Test d)} {v y : Row}

/-- Lower the correlation threshold to allow a sum of at most k terms,
then absorb the periodic weight into each test. -/
def budget (L : Finset (Test d)) (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    {q : ℕ} (hq : 0 < q) : Finset (Test d) :=
  L.image fun T => extend { T with ε := δ/((k:ℝ)+1), small := by positivity } hq

theorem detect (hδ : 0 < δ) (hq : 0 < q) (hv : ∀ j, |v j| ≤ 1)
    (hp : ∀ i j, i%q = j%q → v i = v j)
    (hy : Mixture L k H y)
    (hh : δ*H < |∑ i ∈ range H, sign (x+1+i)*v (x+1+i)*y i|) :
    ∃ T ∈ budget L k δ hδ hq, mismatch T sign x H := by
  obtain ⟨u,hu,hrow⟩ := hy
  let f (j : Fin k) := ∑ i ∈ range H, sign (x+1+i)*v (x+1+i)*u j i
  have hsum : (∑ i ∈ range H, sign (x+1+i)*v (x+1+i)*y i) = ∑ j, f j := by
    unfold f
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [hrow _ (mem_range.mp hi),mul_sum]
  rw [hsum] at hh
  have hj : ∃ j : Fin k, δ/((k:ℝ)+1)*H < |f j| := by
    by_contra! h
    have hle := sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => |f j|)
      (δ/((k:ℝ)+1)*H) (fun j _ => h j)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hle
    apply hh.not_ge
    apply ((abs_sum_le_sum_abs f univ).trans hle).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ((k:ℝ)+1)*(δ/((k:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨j,hj⟩ := hj
  rcases hu j with hz | ⟨T,hT,z,hz,a,b,ha,hb,he⟩
  · have hzero : f j = 0 := by simp [f,hz]
    rw [hzero,abs_zero] at hj
    exact False.elim (hj.not_ge (by positivity))
  let T' : Test d := { T with ε := δ/((k:ℝ)+1), small := by positivity }
  refine ⟨extend T' hq,mem_image.mpr ⟨T,hT,rfl⟩,mismatch_mul T' hq hv hp ?_⟩
  refine ⟨z,hz,a,b,ha,hb,?_⟩
  have hs : Ico a b ⊆ range H := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  have hcut : f j = ∑ i ∈ Ico a b, sign (x+1+i)*v (x+1+i)*z i := by
    unfold f
    rw [← sum_subset hs (show ∀ i ∈ range H, i ∉ Ico a b →
      sign (x+1+i)*v (x+1+i)*u j i = 0 from fun i _ hi => by rw [he,if_neg hi,mul_zero])]
    apply sum_congr rfl
    intro i hi
    rw [he,if_pos hi]
  rwa [hcut] at hj

end
end Liouville.Launch
