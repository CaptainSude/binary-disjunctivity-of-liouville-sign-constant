import Liouville.CoeffField
namespace Liouville.Coeff
open Finset Filter Polynomial
noncomputable section
variable {α β : Type} {Y R : ℕ → ℕ} {V : ℕ → Finset α}
  {a d : Field α} {b c : ℕ}

namespace Controlled

theorem add (h : Controlled Y R V a) (g : Controlled Y R V d)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) : Controlled Y R V (a+d) := by
  intro j
  unfold atOrd
  simpa only [atOrd,Pi.add_apply,coeff_add] using (h j).add (g j) hy

theorem sub (h : Controlled Y R V a) (g : Controlled Y R V d)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) : Controlled Y R V (a-d) := by
  intro j
  unfold atOrd
  simpa only [atOrd,Pi.sub_apply,coeff_sub] using (h j).sub (g j) hy

theorem mul (h : Controlled Y R V a) (g : Controlled Y R V d)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) : Controlled Y R V (a*d) := by
  intro j
  unfold atOrd
  simp only [Pi.mul_apply,coeff_mul]
  refine Small.sum (antidiagonal j)
    (fun t i x => (a i x).coeff t.1 * (d i x).coeff t.2) ?_ hy
  intro t ht
  simpa only [mem_antidiagonal.mp ht,atOrd] using (h t.1).mul (g t.2)

theorem sum (S : Finset β) (f : β → Field α) (hf : ∀ t ∈ S, Controlled Y R V (f t))
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Controlled Y R V (∑ t ∈ S, f t) := by
  intro j
  unfold atOrd
  simpa only [atOrd,sum_apply,finset_sum_coeff] using
    Small.sum S (fun t => atOrd (f t) j) (fun t ht => hf t ht j) hy

theorem numberField (r : ℝ) (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) :
    Controlled Y R V (Coeff.numberField r) := by
  intro j
  unfold atOrd
  by_cases hj : j = 0
  · subst j
    simpa only [atOrd,Coeff.numberField,coeff_C,if_true] using Small.const (R:=R) (V:=V) r hy
  simpa only [atOrd,Coeff.numberField,coeff_C,if_neg hj] using
    Small.zero (Y:=Y) (R:=R) (V:=V) (j:=j)
end Controlled

namespace Fixed

theorem add (h : Fixed b V a) (g : Fixed b V d) : Fixed b V (a+d) := by
  intro j
  unfold atOrd
  simpa only [atOrd,Pi.add_apply,coeff_add] using (h j).add (g j)

theorem sub (h : Fixed b V a) (g : Fixed b V d) : Fixed b V (a-d) := by
  intro j
  unfold atOrd
  simpa only [atOrd,Pi.sub_apply,coeff_sub] using (h j).sub (g j)

theorem mul (h : Fixed b V a) (g : Fixed c V d) : Fixed (b*c) V (a*d) := by
  intro j
  unfold atOrd
  simp only [Pi.mul_apply,coeff_mul]
  exact Rational.sum (antidiagonal j)
    (fun t i x => (a i x).coeff t.1 * (d i x).coeff t.2) (fun t _ => (h t.1).mul (g t.2))

theorem sum (S : Finset β) (f : β → Field α) (hf : ∀ t ∈ S, Fixed b V (f t)) :
    Fixed b V (∑ t ∈ S, f t) := by
  intro j
  unfold atOrd
  simpa only [atOrd,sum_apply,finset_sum_coeff] using
    Rational.sum S (fun t => atOrd (f t) j) (fun t ht => hf t ht j)

theorem numberField {r : ℝ} (h : Near b 0 r) : Fixed b V (Coeff.numberField r) := by
  intro j
  unfold atOrd
  by_cases hj : j = 0
  · simpa only [atOrd,Coeff.numberField,coeff_C,if_pos hj] using Rational.const (V:=V) h
  simpa only [atOrd,Coeff.numberField,coeff_C,if_neg hj] using Rational.zero (V:=V) (b:=b)
end Fixed
end
end Liouville.Coeff
