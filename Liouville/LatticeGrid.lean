import Liouville.LatticeDen
namespace Liouville.LocalSieve
open Finset
noncomputable section

variable {H : Type} [Group H] {b : ℕ}

structure Grid (H : Type) [Group H] (b : ℕ) where
  point : (Fin b → ℤ) → H
  lattice : Subgroup H
  law : Fin b → MvPolynomial (Fin b ⊕ Fin b) ℚ
  integral : ∀ x y, (point x)⁻¹*point y ∈ lattice ↔
    ∀ i, Whole (atInt (law i) (Sum.elim x y))

namespace Grid
variable (G : Grid H b)

theorem modulus_exists :
    ∃ L : ℕ, 0 < L ∧ ∀ x y : Fin b → ℤ,
      (∀ i, (x i : ZMod L) = (y i : ZMod L)) → (G.point x)⁻¹*G.point y ∈ G.lattice := by
  choose d hd _ he using fun i => denominator (G.law i)
  let L := ∏ i, d i
  refine ⟨L,prod_pos (fun i _ => hd i),?_⟩
  intro x y h
  have hx := (G.integral x x).mp (by simp)
  rw [G.integral]
  intro i
  have hi : (d i:ℤ) ∣ L := by exact_mod_cast (dvd_prod_of_mem d (mem_univ i))
  have ht := he i (Sum.elim x x) (Sum.elim x y) (by
    rintro (j|j)
    · simp
    · exact hi.trans ((ZMod.intCast_eq_intCast_iff _ _ L).mp (h j)).dvd)
  simpa only [sub_add_cancel] using ht.plus (hx i)

def period := G.modulus_exists.choose
theorem period_pos : 0 < G.period := G.modulus_exists.choose_spec.1
instance : NeZero G.period := ⟨G.period_pos.ne'⟩

def word (p : Fin b → Polynomial ℤ) (x : ZMod G.period) (i : Fin b) :=
  (p i).eval₂ (Int.castRingHom (ZMod G.period)) x

theorem read_word (p : Fin b → Polynomial ℤ) (n : ℤ) (i : Fin b) :
    G.word p n i = (((p i).eval n : ℤ) : ZMod G.period) := by
  exact Polynomial.eval₂_hom (Int.castRingHom (ZMod G.period)) n

def value (p : Fin b → Polynomial ℤ) (n : ℤ) := G.point fun i => (p i).eval n

theorem same_value {p q : Fin b → Polynomial ℤ} {n m : ℤ}
    (h : G.word p n = G.word q m) :
    (G.value p n)⁻¹ * G.value q m ∈ G.lattice := by
  apply G.modulus_exists.choose_spec.2
  intro i
  change (((p i).eval n : ℤ) : ZMod G.period) = (((q i).eval m : ℤ) : ZMod G.period)
  rw [← G.read_word,← G.read_word,h]

theorem periodic (p : Fin b → Polynomial ℤ) (n : ℤ) :
    (G.value p n)⁻¹ * G.value p (n + G.period) ∈ G.lattice := by
  apply G.same_value
  simp
end Grid
end
end Liouville.LocalSieve
