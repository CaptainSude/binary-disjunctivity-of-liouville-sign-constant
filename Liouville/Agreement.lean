import Liouville.History

namespace Liouville.Residues
open Finset
noncomputable section

variable {X Y B : ℕ} {N : Type} [Fintype N]

/-- Zero denotes an unmarked site. -/
def agree (u v : Block B) : Block B := fun i => if u i = v i then u i else 0

theorem agree_errors (u v w : Block B) :
    mistakes (agree u v) (agree u w) ≤ mistakes v w := by
  apply sum_le_sum
  intro i _
  dsimp only [agree]
  by_cases h : v i = w i
  · simp [h]
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem agreement_entropy (h : 0 < mass X Y) (u v : ℕ → Block B)
    (index : ℕ → N) (net : N → Block B) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    mass X Y * entropy X Y (fun n => agree (u n) (v n)) ≤
      mass X Y * (entropy X Y u + Real.log 2 + Real.log (Fintype.card N) + B * (2*t)) +
      weightedSum X Y (fun n => mistakes (net (index n)) (v n)) * (-Real.log t) := by
  letI : Nonempty N := ⟨index 0⟩
  have hn : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  let prior := fun a : Block B × N => smooth X Y u a.1 / Fintype.card N
  have hp (a : Block B × N) : 0 < prior a := div_pos (smooth_pos X Y u h _) hn
  have hs : ∑ a, prior a = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [prior,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
    exact smooth_total X Y u h
  refine (corrections h (fun n => agree (u n) (v n)) prior hp hs
    (fun n => (u n,index n)) (fun a => agree a.1 (net a.2)) ht).trans ?_
  apply add_le_add
  · have hc := smooth_cost X Y u h 1
    simp only [Nat.cast_one,div_one] at hc
    simp only [prior,Real.log_div (smooth_pos X Y u h _).ne' hn.ne',neg_sub]
    unfold weightedSum mass at *
    simp only [mul_sub,sum_sub_distrib,← sum_mul,mul_neg,sum_neg_distrib] at *
    linarith
  · apply mul_le_mul_of_nonneg_right _ (neg_nonneg.mpr (Real.log_nonpos ht.le hu))
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (agree_errors _ _ _) (by positivity)

/-- Data before compression. The approximation to the tile labels is
allowed a mean error under harmonic sampling. The separate predictor
net in toCompression is still a uniform approximation. -/
structure AgreementCode (B X Y : ℕ) (D : ℕ → ℝ) (ε : ℝ) where
  positive : 0 < mass X Y
  length : 0 < B
  remote : ℕ → Label
  a : ℕ
  m : ℕ
  splitLength : B = m*a
  historyCode : HistoryCode X Y a remote
  v : ℕ → Block B
  read : Label → ℝ
  exactD : ∀ n i, read (agree (labels remote B n) (v n) i) = D (n+i.val)
  A : Type
  [finite : Fintype A]
  index : ℕ → A
  net : A → Block B
  t : ℝ
  pos : 0 < t
  small : t ≤ 1
  e : ℝ
  errors : weightedSum X Y (fun n => mistakes (net (index n)) (v n)) ≤ mass X Y * (B*e)
  budget : historyCode.longCost m + 2*Real.log 2 + Real.log (Fintype.card A) +
    B * (2*t + e * (-Real.log t)) ≤ B * (ε/2)

namespace AgreementCode
attribute [local instance] finite
variable {D g : ℕ → ℝ} {ε : ℝ} (C : AgreementCode B X Y D ε)

theorem rate : (entropy X Y (fun n => agree (labels C.remote B n) (C.v n)) + Real.log 2) / B ≤ ε/2 := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast C.length
  apply (div_le_iff₀ hb).mpr
  apply le_of_mul_le_mul_left _ C.positive
  have he := mul_le_mul_of_nonneg_right C.errors
    (neg_nonneg.mpr (Real.log_nonpos C.pos.le C.small))
  have hc := agreement_entropy C.positive (labels C.remote B) C.v C.index C.net C.pos C.small
  have hs := mul_le_mul_of_nonneg_left C.budget C.positive.le
  have hr := mul_le_mul_of_nonneg_left (C.historyCode.bound C.positive C.splitLength) C.positive.le
  linarith

def toCompression (select : ℕ → N) (pred : N → Fin B → ℝ)
    (bound : ∀ a i, |pred a i| ≤ 1)
    (close : ∀ n i, |pred (select n) i - g (n+i.val)| ≤ ε)
    (size : Real.log (Fintype.card N) / B ≤ ε/2) : Compression B X Y D g ε where
  T := Block B
  N := N
  positive := C.positive
  word := fun n => agree (labels C.remote B n) (C.v n)
  read := fun w i => C.read (w i)
  exactD := C.exactD
  index := select
  net := pred
  bounded := bound
  close := close
  rate := C.rate
  complexity := size

end AgreementCode
end
end Liouville.Residues
