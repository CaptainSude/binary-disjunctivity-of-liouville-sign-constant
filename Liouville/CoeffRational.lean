import Liouville.CoeffExactScale
namespace Liouville.Coeff
open Filter Finset
noncomputable section

theorem near_zero_iff {b : ℕ} {a : ℝ} :
    Near b 0 a ↔ ∃ z : ℤ, (b:ℝ)*a = z := by
  simp [Near,sub_eq_zero]

theorem split_near {b : ℕ} (hb : 0 < b) {ε a : ℝ} (h : Near b ε a) :
    ∃ r : ℝ, Near b 0 r ∧ |a-r| ≤ ε := by
  obtain ⟨z,hz⟩ := h
  have hp : 0 < (b:ℝ) := by positivity
  have he : (b:ℝ)*(z/b) = z := mul_div_cancel₀ _ hp.ne'
  refine ⟨z/b,near_zero_iff.mpr ⟨z,he⟩,?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [← he,← mul_sub,abs_mul,abs_of_pos hp] at hz
  exact hz

theorem Near.exact_mul {b c : ℕ} {a d : ℝ} (ha : Near b 0 a) (hd : Near c 0 d) :
    Near (b*c) 0 (a*d) := by
  obtain ⟨x,hx⟩ := near_zero_iff.mp ha
  obtain ⟨y,hy⟩ := near_zero_iff.mp hd
  apply near_zero_iff.mpr
  refine ⟨x*y,?_⟩
  rw [Int.cast_mul,Nat.cast_mul,← hx,← hy]
  ring

theorem Near.exact_add {b : ℕ} {a d : ℝ} (ha : Near b 0 a) (hd : Near b 0 d) :
    Near b 0 (a+d) := by
  obtain ⟨x,hx⟩ := near_zero_iff.mp ha
  obtain ⟨y,hy⟩ := near_zero_iff.mp hd
  exact near_zero_iff.mpr ⟨x+y,by rw [mul_add,hx,hy,Int.cast_add]⟩

/-- The relevant coefficients belong eventually to one fixed denominator
lattice. Their numerators can vary freely with the scale and vertex. -/
def Rational (b : ℕ) {α : Type} (V : ℕ → Finset α) (a : ℕ → α → ℝ) :=
  ∀ᶠ i in atTop, ∀ x ∈ V i, Near b 0 (a i x)

namespace Rational
variable {α β : Type} {b c : ℕ} {V U : ℕ → Finset α} {W : ℕ → Finset β}
  {a d : ℕ → α → ℝ}

theorem const {r : ℝ} (h : Near b 0 r) :
    Rational b V (fun _ _ => r) :=
  Eventually.of_forall (fun _ _ _ => h)

theorem zero : Rational b V (fun _ _ => 0) :=
  const (near_zero_iff.mpr ⟨0,by simp⟩)

theorem mono (h : Rational b V a) (hU : ∀ᶠ i in atTop, U i ⊆ V i) :
    Rational b U a := by
  filter_upwards [h,hU] with i hi hu
  exact fun x hx => hi x (hu hx)

theorem pull (h : Rational b V a) (f : ℕ → β → α)
    (hf : ∀ᶠ i in atTop, ∀ x ∈ W i, f i x ∈ V i) :
    Rational b W (fun i x => a i (f i x)) := by
  filter_upwards [h,hf] with i hi hh
  exact fun x hx => hi _ (hh x hx)

theorem multiple (h : Rational b V a) (hbc : b ∣ c) : Rational c V a := by
  filter_upwards [h] with i hi
  exact fun x hx => (hi x hx).multiple hbc

theorem mul (h : Rational b V a) (g : Rational c V d) :
    Rational (b*c) V (fun i x => a i x*d i x) := by
  filter_upwards [h,g] with i hi gi
  exact fun x hx => (hi x hx).exact_mul (gi x hx)

theorem add (h : Rational b V a) (g : Rational b V d) :
    Rational b V (fun i x => a i x+d i x) := by
  filter_upwards [h,g] with i hi gi
  exact fun x hx => (hi x hx).exact_add (gi x hx)

theorem neg (h : Rational b V a) :
    Rational b V (fun i x => -a i x) := by
  filter_upwards [h] with i hi
  exact fun x hx => (hi x hx).neg

theorem sub (h : Rational b V a) (g : Rational b V d) :
    Rational b V (fun i x => a i x-d i x) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum (S : Finset β) (f : β → ℕ → α → ℝ)
    (hf : ∀ t ∈ S, Rational b V (f t)) :
    Rational b V (fun i x => ∑ t ∈ S, f t i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (V:=V) (b:=b))
  | @insert t S ht ih =>
    simpa only [sum_insert ht] using
      (hf t (mem_insert_self t S)).add (ih (fun s hs => hf s (mem_insert_of_mem hs)))

end Rational
end
end Liouville.Coeff
