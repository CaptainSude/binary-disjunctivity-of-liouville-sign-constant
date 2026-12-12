import Liouville.CoeffField

namespace Liouville.Coeff
open Finset Filter Polynomial
noncomputable section
variable {α β : Type} {V W : ℕ → Finset α} {a b : Field α} {c d : ℕ}

namespace Level

theorem add (h : Level V d a) (g : Level V d b) : Level V d (a+b) := by
  filter_upwards [h,g] with i hi gi x hx
  exact (natDegree_add_le _ _).trans (max_le (hi x hx) (gi x hx))

theorem sub (h : Level V d a) (g : Level V d b) : Level V d (a-b) := by
  filter_upwards [h,g] with i hi gi x hx
  exact (natDegree_sub_le _ _).trans (max_le (hi x hx) (gi x hx))

theorem mul (h : Level V d a) (g : Level V c b) : Level V (d+c) (a*b) := by
  filter_upwards [h,g] with i hi gi x hx
  exact natDegree_mul_le.trans (Nat.add_le_add (hi x hx) (gi x hx))

theorem zero : Level V d 0 := by
  filter_upwards with i x _
  simp

theorem sum (S : Finset β) (f : β → Field α) (hf : ∀ t ∈ S, Level V d (f t)) :
    Level V d (∑ t ∈ S, f t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (V:=V) (d:=d))
  | @insert t S ht ih =>
    rw [sum_insert ht]
    exact (hf t (mem_insert_self t S)).add (ih (fun s hs => hf s (mem_insert_of_mem hs)))

theorem weaken (h : Level V d a) (hd : d ≤ c) : Level V c a := by
  filter_upwards [h] with i hi x hx
  exact (hi x hx).trans hd

theorem numberField {r : ℝ} : Level V 0 (Coeff.numberField r) := by
  filter_upwards with i x _
  simp [Coeff.numberField]

theorem mono (h : Level V d a) (hs : ∀ᶠ i in atTop, W i ⊆ V i) : Level W d a := by
  filter_upwards [h,hs] with i hi hV x hx
  exact hi x (hV hx)

end Level
end
end Liouville.Coeff
