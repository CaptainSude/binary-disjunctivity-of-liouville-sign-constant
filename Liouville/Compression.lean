import Liouville.Entropy

namespace Liouville.Residues
open Finset
noncomputable section

def partialTest (D g : ℕ → ℝ) (n : ℕ) := |D n| - |D n - g n|

/-- Store the partial sign block exactly. A second index selects an approximate
block from the net for g. Only the first index needs a nonuniform prior. -/
structure Compression (B X Y : ℕ) (D g : ℕ → ℝ) (ε : ℝ) where
  T : Type
  N : Type
  [ft : Fintype T]
  [fn : Fintype N]
  positive : 0 < mass X Y
  word : ℕ → T
  read : T → Fin B → ℝ
  exactD : ∀ n i, read (word n) i = D (n+i.val)
  index : ℕ → N
  net : N → Fin B → ℝ
  bounded : ∀ a i, |net a i| ≤ 1
  close : ∀ n i, |net (index n) i - g (n+i.val)| ≤ ε
  rate : (entropy X Y word + Real.log 2) / B ≤ ε/2
  complexity : Real.log (Fintype.card N) / B ≤ ε/2

namespace Compression
attribute [local instance] ft fn
variable {B X Y : ℕ} {D g : ℕ → ℝ} {ε : ℝ} (K : Compression B X Y D g ε)
  {I : Type} [Fintype I] [DecidableEq I]

theorem card_pos : 0 < (Fintype.card K.N : ℝ) := by
  letI : Nonempty K.N := ⟨K.index 0⟩
  exact_mod_cast Fintype.card_pos

def encode (n : ℕ) := (K.word n,K.index n)

def book (p : I → ℕ) (hp : ∀ k, 0 < p k) (j : ℕ) : Book I (K.T × K.N) B where
  prior := fun a => smooth X Y K.word a.1 / Fintype.card K.N
  pos := fun a => div_pos (smooth_pos X Y K.word K.positive _) K.card_pos
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ K.card_pos.ne']
    exact smooth_total X Y K.word K.positive
  label := fun a i => |K.read a.1 i| - |K.read a.1 i - K.net a.2 i|
  small := by
    intro a i
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using K.bounded a.2 i)
  test := fun i => countTest p j i.val
  bounded := fun _ _ => count_bound p hp _ _ _

theorem coding (p : I → ℕ) (hp : ∀ k, 0 < p k) (j n : ℕ) (i : Fin B) :
    |(K.book p hp j).label (K.encode n) i - partialTest D g (n+i.val)| ≤ ε := by
  simp only [book,encode,partialTest,K.exactD,sub_sub_sub_cancel_left]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  simpa only [sub_sub_sub_cancel_left] using K.close n i

theorem price (p : I → ℕ) (hp : ∀ k, 0 < p k) (j : ℕ) :
    weightedSum X Y (fun n => (K.book p hp j).price (K.encode n)) ≤ mass X Y * ε := by
  have eq (n : ℕ) : (K.book p hp j).price (K.encode n) =
      -Real.log (smooth X Y K.word (K.word n)) / B + Real.log (Fintype.card K.N) / B := by
    simp only [Book.price,book,encode,Real.log_div (smooth_pos X Y K.word K.positive _).ne' K.card_pos.ne']
    ring
  simp_rw [eq]
  have h := (smooth_cost X Y K.word K.positive B).trans
    (mul_le_mul_of_nonneg_left K.rate K.positive.le)
  have hm : 0 ≤ mass X Y := sum_nonneg fun _ _ => by positivity
  have hc := mul_le_mul_of_nonneg_left K.complexity hm
  unfold weightedSum mass at *
  simp only [mul_add,sum_add_distrib,← sum_mul]
  linarith
end Compression
end
end Liouville.Residues
