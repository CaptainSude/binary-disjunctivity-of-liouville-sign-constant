import Liouville.CharacterResidue
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}

local instance enough (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_,Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

def mode (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) := χ n * wave v n

def CharacterMean := ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, Mean (mode χ)

variable [NeZero q]

theorem orthogonal (hr : r.Coprime q) (v : ℝ) (n : ℕ) :
    (q.totient:ℂ)*select q r v n =
      ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * mode χ v n := by
  simp only [mode,← mul_assoc,← sum_mul]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime r q).mpr hr)]
  have he : (r:ZMod q) = n ↔ n ≡ r [MOD q] := eq_comm.trans (ZMod.natCast_eq_natCast_iff n r q)
  by_cases hn : n ≡ r [MOD q] <;> simp [select,he,hn]

theorem block_bound (hr : r.Coprime q) (v : ℝ) (H t : ℕ) :
    (q.totient:ℝ)*‖block (select q r v) H t‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖block (mode χ v) H t‖ := by
  have he : (q.totient:ℂ)*block (select q r v) H t =
      ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * block (mode χ v) H t := by
    simp only [block,mul_sum,orthogonal hr]
    rw [sum_comm]
  rw [← Complex.norm_natCast,← norm_mul,he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem total_bound (hr : r.Coprime q) (v : ℝ) (X H : ℕ) :
    (q.totient:ℝ)*total (select q r v) X H ≤
      ∑ χ : DirichletCharacter ℂ q, total (mode χ v) X H := by
  rw [total,mul_sum]
  apply (sum_le_sum fun t _ => block_bound hr v H t).trans
  rw [sum_comm]
  exact le_rfl

theorem CharacterMean.units (h : CharacterMean) : UnitMean := by
  intro m a hm ha A D ε he
  letI : NeZero m := ⟨hm.ne'⟩
  have hu : ∀ᶠ n in atTop, ∀ χ : DirichletCharacter ℂ m, ∀ v : ℝ, |v| ≤ (A.X n:ℝ)^D →
      total (mode χ v) (A.X n) (A.H n) ≤ ε*A.X n*A.H n :=
    eventually_all.mpr fun χ => h m hm χ A D ε he
  filter_upwards [hu] with n hn
  intro v hv
  apply le_of_mul_le_mul_left _ (show 0 < (m.totient:ℝ) by exact_mod_cast Nat.totient_pos.mpr hm)
  apply (total_bound ha v _ _).trans
  apply (sum_le_sum fun χ _ => hn χ v hv).trans
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,nsmul_eq_mul]

end
end Liouville.Characters
