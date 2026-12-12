import Liouville.Transfer

namespace Liouville.Residues
open Finset
noncomputable section

structure Book (I C : Type) [Fintype C] (B : ℕ) where
  prior : C → ℝ
  pos : ∀ c, 0 < prior c
  total : ∑ c, prior c = 1
  label : C → Fin B → ℝ
  small : ∀ c i, |label c i| ≤ 1
  test : Fin B → (I → Prop) → ℝ
  bounded : ∀ i x, |test i x| ≤ 1

namespace Book
variable {I C : Type} [Fintype C] {B : ℕ} (A : Book I C B)

def gain (t : ℝ) (x : Fin B → I → Prop) :=
  ∑ c, A.prior c * ∏ i, (1 + t * (A.label c i * A.test i (x i)))

def clipped (t : ℝ) (x : Fin B → I → Prop) := min 1 (A.gain t x / B)

def score (c : C) (x : Fin B → I → Prop) :=
  (∑ i, A.label c i * A.test i (x i)) / B

def price (c : C) := -Real.log (A.prior c) / B

theorem small_term (c : C) (i : Fin B) (x : Fin B → I → Prop) :
    |A.label c i * A.test i (x i)| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (A.bounded _ _)).trans (A.small _ _)

theorem factor_pos {t : ℝ} (ht : |t| ≤ 1/2) (x : Fin B → I → Prop) (c : C) :
    0 < A.prior c * ∏ i, (1 + t * (A.label c i * A.test i (x i))) :=
  mul_pos (A.pos _) (prod_pos fun i _ => (log_factor ht (A.small_term c i x)).1)

theorem clipped_bounds {t : ℝ} (ht : |t| ≤ 1/2) (x : Fin B → I → Prop) :
    A.clipped t x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (sum_nonneg (fun c _ =>
    (A.factor_pos ht x c).le)) (Nat.cast_nonneg _)),min_le_left _ _⟩

theorem pointwise (hB : 0 < B) {t : ℝ} (ht : |t| ≤ 1/2) (c : C) (x : Fin B → I → Prop) :
    t * A.score c x ≤ A.price c + 2*t^2 + A.clipped t x := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast hB
  unfold clipped
  rw [← sub_le_iff_le_add']
  apply le_min
  · have hpr : A.prior c ≤ 1 := by
      rw [← A.total]
      exact single_le_sum (fun j _ => (A.pos j).le) (mem_univ c)
    have hcost : 0 ≤ A.price c := div_nonneg (neg_nonneg.mpr (Real.log_nonpos
      (A.pos c).le hpr)) hp.le
    have hs : |A.score c x| ≤ 1 := by
      unfold score
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using sum_le_sum (s := univ) (fun i _ => A.small_term c i x)
    have hm := mul_le_of_le_one_right (abs_nonneg t) hs
    rw [← abs_mul] at hm
    linarith [(abs_le.mp (hm.trans ht)).2,sq_nonneg t]
  · have hm := single_le_sum (fun d _ => (A.factor_pos ht x d).le) (mem_univ c)
    have h := Real.log_le_sub_one_of_pos (A.factor_pos ht x c)
    rw [Real.log_mul (A.pos c).ne' (prod_pos (fun i _ =>
      (log_factor ht (A.small_term c i x)).1)).ne',Real.log_prod _ _
        (fun i _ => (log_factor ht (A.small_term c i x)).1.ne')] at h
    have hs := sum_le_sum (s := univ) (fun i _ =>
      (log_factor ht (A.small_term c i x)).2)
    simp only [sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    unfold score price gain
    simp_rw [← mul_assoc t] at hm h hs
    field_simp
    linarith

variable [Fintype I] [DecidableEq I] (p : I → ℕ)

def centered : Prop := ∀ i : Fin B, ∑ x : Rows p, A.test i (fun j => (x j).val = i.val) = 0

theorem gain_mean (hp : ∀ j, 0 < p j) (hc : A.centered p) (t : ℝ) :
    ∑ w : Joint p B, A.gain t (randomBlock p B w) = Fintype.card (Joint p B) := by
  letI : Nonempty (Joint p B) := ⟨fun j => (⟨0,hp j⟩, fun _ => ⟨0,hp j⟩)⟩
  have hN : 0 < (Fintype.card (Joint p B) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hC : Nonempty C := by
    by_contra! h
    have := A.total
    simp at this
  let D : Block (Joint p B) C B := {
    μ := fun _ => (Fintype.card (Joint p B) : ℝ)⁻¹
    nonneg := fun _ => by positivity
    total := by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hN.ne']
    prior := A.prior
    pos := A.pos
    norm := A.total
    code := fun _ => Classical.choice hC
    label := A.label
    bound := A.small
    Z := fun w i => A.test i (randomBlock p B w i)
    centeredBound := fun _ _ => A.bounded _ _
    independent := by
      intro i s hi a
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have h := independent_rows p i s hi
        (fun r x => A.test r (fun j => (x j).val = r.val)) (hc i) a
      exact mul_eq_zero_of_right _ h
  }
  have h := D.mix_mean t
  change ∑ w, (Fintype.card (Joint p B) : ℝ)⁻¹ * A.gain t (randomBlock p B w) = 1 at h
  rw [← mul_sum] at h
  have hh := congrArg (fun x => (Fintype.card (Joint p B) : ℝ)*x) h
  simp only [← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul,mul_one] at hh
  exact hh

theorem clipped_mean (hp : ∀ j, 0 < p j) (hc : A.centered p) (t : ℝ) :
    (∑ w : Joint p B, A.clipped t (randomBlock p B w)) ≤
      (1/(B:ℝ)) * Fintype.card (Joint p B) := by
  refine (sum_le_sum (s := univ) (fun w _ => min_le_right (1:ℝ)
    (A.gain t (randomBlock p B w) / B))).trans ?_
  rw [← sum_div,A.gain_mean p hp hc]
  exact le_of_eq (by ring)

/-- Any choice of code at each integer is allowed, even one chosen after
observing the entire block of divisibility decisions. -/
theorem harmonic_score (hp : ∀ j, 0 < p j)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hb : ∀ j, B ≤ p j)
    (hB : 0 < B) (hz : A.centered p) (code : ℕ → C)
    (X Y : ℕ) {t : ℝ} (ht : |t| ≤ 1/2) :
    t * weightedSum X Y (fun n => A.score (code n) (actualBlock p B n)) ≤
      weightedSum X Y (fun n => A.price (code n)) + mass X Y * (2*t^2) +
      (mass X Y * (1/(B:ℝ) + loss p B) + (1/((X:ℝ)+1)) * (∏ j, p j : ℕ)) := by
  have hh := transfer p hp hc hb _ (A.clipped_bounds ht) _
    (A.clipped_mean p hp hz t) X Y
  refine le_trans ?_ (add_le_add le_rfl hh)
  unfold weightedSum mass
  rw [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm t, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (A.pointwise hB ht _ _) (by positivity)

end Book
end
end Liouville.Residues
