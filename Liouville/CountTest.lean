import Liouville.Coded
namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

open Classical in
def event (j : ℕ) (x : I → Prop) := flag ((univ.filter x).card = j)

def rowMean (p : I → ℕ) (j r : ℕ) :=
  (∑ x : Rows p, event j (fun k => (x k).val = r)) / Fintype.card (Rows p)

def countTest (p : I → ℕ) (j r : ℕ) (x : I → Prop) := event j x - rowMean p j r

theorem rowMean_eq (p : I → ℕ) (j r : ℕ) (hr : ∀ k, r < p k) :
    rowMean p j r = rowMean p j 0 := by
  let e : Equiv.Perm (Rows p) := Equiv.piCongrRight (fun k =>
    Equiv.swap (⟨r,hr k⟩ : Fin (p k)) ⟨0,by have := hr k; omega⟩)
  unfold rowMean
  congr 1
  apply Fintype.sum_equiv e
  intro x
  apply congrArg (event j)
  funext k
  let a : Fin (p k) := ⟨r,hr k⟩
  let b : Fin (p k) := ⟨0,by have := hr k; omega⟩
  have he : Equiv.swap a b (x k) = b ↔ x k = a := by
    exact (show Equiv.swap a b (x k) = b ↔ Equiv.swap a b (x k) = Equiv.swap a b a by rw [Equiv.swap_apply_left]).trans (Equiv.swap a b).injective.eq_iff
  apply propext
  exact (show (x k).val = r ↔ x k = a from ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩).trans
    (he.symm.trans ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩)

theorem count_centered (p : I → ℕ) (hp : ∀ k, 0 < p k) (j r : ℕ) :
    ∑ x : Rows p, countTest p j r (fun k => (x k).val = r) = 0 := by
  letI : Nonempty (Rows p) := ⟨fun k => ⟨0,hp k⟩⟩
  have hN : 0 < (Fintype.card (Rows p):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold countTest rowMean
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hN.ne',sub_self]

theorem count_bound (p : I → ℕ) (hp : ∀ k, 0 < p k) (j r : ℕ) (x : I → Prop) :
    |countTest p j r x| ≤ 1 := by
  letI : Nonempty (Rows p) := ⟨fun k => ⟨0,hp k⟩⟩
  have hN : 0 < (Fintype.card (Rows p):ℝ) := by exact_mod_cast Fintype.card_pos
  have he (y : I → Prop) : event j y ∈ Set.Icc (0:ℝ) 1 := by
    unfold event flag; split <;> simp
  have hn : 0 ≤ rowMean p j r := div_nonneg (sum_nonneg fun _ _ => (he _).1) hN.le
  have hu : rowMean p j r ≤ 1 := by
    apply (div_le_iff₀ hN).mpr
    have hs := sum_le_sum (s := univ) (fun z : Rows p => fun _ =>
      (he (fun k => (z k).val = r)).2)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
    rwa [one_mul]
  unfold countTest
  exact abs_le.mpr ⟨by linarith [(he x).1],by linarith [(he x).2]⟩
end
end Liouville.Residues
