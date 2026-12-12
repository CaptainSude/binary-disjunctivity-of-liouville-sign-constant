import Liouville.GeometricBridge
namespace Liouville.LocalSieve
open Finset
noncomputable section

variable {σ : Type}
def atInt (p : MvPolynomial σ ℚ) (x : σ → ℤ) : ℚ :=
  MvPolynomial.eval (fun i => (x i : ℚ)) p

def Whole (a : ℚ) := ∃ z : ℤ, a = z

theorem Whole.plus {a b : ℚ} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x+y,by simp⟩

theorem Whole.times {a : ℚ} (ha : Whole a) (b : ℤ) : Whole (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  exact ⟨x*b,by simp⟩

theorem denominator (p : MvPolynomial σ ℚ) :
    ∃ d : ℕ, 0 < d ∧ (∀ x, Whole (atInt p x * d)) ∧
      ∀ x y, (∀ i, (d:ℤ) ∣ y i - x i) → Whole (atInt p y - atInt p x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den,a.den_pos,fun x => ⟨a.num,?_⟩,fun x y _ => ⟨0,?_⟩⟩
    · simp only [atInt,MvPolynomial.eval_C]
      exact ((div_eq_iff (by exact_mod_cast a.den_pos.ne')).mp a.num_div_den).symm
    simp [atInt]
  | add p q hp hq =>
    obtain ⟨d,hd,hu,hv⟩ := hp
    obtain ⟨e,he,hw,hz⟩ := hq
    refine ⟨d*e,by positivity,?_,?_⟩
    · intro x
      have h := ((hu x).times e).plus ((hw x).times d)
      simp only [Int.cast_natCast] at h
      convert h using 1
      simp only [atInt,map_add,Nat.cast_mul]
      ring
    intro x y h
    simp only [Nat.cast_mul] at h
    have ht := (hv x y (fun i => dvd_trans (dvd_mul_right _ _) (h i))).plus
      (hz x y (fun i => dvd_trans (dvd_mul_left _ _) (h i)))
    convert ht using 1
    simp only [atInt,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨d,hd,hu,hv⟩ := hp
    refine ⟨d,hd,?_,?_⟩
    · intro x
      convert (hu x).times (x i) using 1
      simp only [atInt,map_mul,MvPolynomial.eval_X]
      ring
    intro x y h
    obtain ⟨z,hz⟩ := h i
    have ht : (y i:ℚ) - x i = (d:ℚ)*z := by exact_mod_cast hz
    convert ((hv x y h).times (y i)).plus ((hu x).times z) using 1
    simp only [atInt,map_mul,MvPolynomial.eval_X]
    linear_combination (MvPolynomial.eval (fun j => (x j : ℚ)) p) * ht
end
end Liouville.LocalSieve
