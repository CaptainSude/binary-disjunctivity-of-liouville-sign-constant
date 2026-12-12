import Liouville.CoeffRatioBase
namespace Liouville.Coeff
noncomputable section
open scoped Classical
variable {α G : Type} [CommGroup G] {j e : ℕ}

theorem ratio_units (j : ℕ) (b : α → (ZMod e)ˣ) :
    ∃ a : α → (ZMod e)ˣ, ∀ x y : α, ∀ p q : ℕ, ∀ hp : p.Coprime e, ∀ hq : q.Coprime e,
      (q : ZMod e)^j * ↑(b x) = (p : ZMod e)^j * ↑(b y) →
      ∃ z : (ZMod e)ˣ, z^j = 1 ∧
        ZMod.unitOfCoprime q hq * a x = ZMod.unitOfCoprime p hp * (z*a y) := by
  obtain ⟨a,ha⟩ := ratio j b
  refine ⟨a,?_⟩
  intro x y p q hp hq h
  apply ha x y (ZMod.unitOfCoprime p hp) (ZMod.unitOfCoprime q hq)
  apply Units.ext
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime] using h

theorem ratio_mod (j : ℕ) (b : α → (ZMod e)ˣ) :
    ∃ a : α → (ZMod e)ˣ, ∀ x y : α, ∀ p q : ℕ, p.Coprime e → q.Coprime e →
      (q : ZMod e)^j * ↑(b x) = (p : ZMod e)^j * ↑(b y) →
      ∃ z : (ZMod e)ˣ, z^j = 1 ∧
        (q : ZMod e) * ↑(a x) = (p : ZMod e) * (↑z * ↑(a y)) := by
  obtain ⟨a,ha⟩ := ratio_units j b
  refine ⟨a,?_⟩
  intro x y p q hp hq h
  obtain ⟨z,hz,he⟩ := ha x y p q hp hq h
  refine ⟨z,hz,?_⟩
  simpa only [Units.val_mul,ZMod.coe_unitOfCoprime] using congrArg Units.val he
end
end Liouville.Coeff
