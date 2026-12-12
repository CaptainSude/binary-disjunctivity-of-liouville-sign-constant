import Liouville.LocalTower
import Mathlib.Algebra.Field.ZMod
namespace Liouville.Coeff
open Finset
noncomputable section

def roots (e j : ℕ) [NeZero e] :=
  univ.filter fun x : (ZMod e)ˣ => x^j = 1

variable {e j n : ℕ} [NeZero e]

@[simp] theorem mem_roots {x : (ZMod e)ˣ} : x ∈ roots e j ↔ x^j = 1 := by
  simp [roots]

theorem roots_prime (he : Nat.Prime e) (hj : 0 < j) : (roots e j).card ≤ j := by
  letI : Fact e.Prime := ⟨he⟩
  exact (card_nthRoots_subgroup_units (Units.coeHom (ZMod e)) Units.val_injective hj 1).trans
    (Polynomial.card_nthRoots _ _)

/-- Multiplication by units with different j-th powers gives disjoint
translates of the roots of unity. -/
theorem roots_bound (t : Fin n → (ZMod e)ˣ)
    (ht : Function.Injective fun i => t i ^ j) :
    n*(roots e j).card ≤ Nat.totient e := by
  rw [← ZMod.card_units_eq_totient,← card_univ,← Fintype.card_fin n,
    ← card_univ,← card_product]
  apply card_le_card_of_injOn (fun a => t a.1 * a.2) (fun _ _ => mem_univ _)
  rintro ⟨i,x⟩ hi ⟨l,y⟩ hl h
  have hx : x^j = 1 := mem_roots.mp (mem_product.mp hi).2
  have hy : y^j = 1 := mem_roots.mp (mem_product.mp hl).2
  change t i*x = t l*y at h
  have hpow := congrArg (fun a => a^j) h
  simp only [mul_pow,hx,hy,mul_one] at hpow
  have he := ht hpow
  subst l
  exact Prod.ext rfl (mul_left_cancel h)

omit [NeZero e] in
/-- Choose one integer not divisible by p from each consecutive pair. -/
theorem small_units (n : ℕ) (he : ∃ p k : ℕ, Nat.Prime p ∧ e = p^k) :
    ∃ t : Fin n → ℕ, Function.Injective t ∧
      ∀ i, t i ≤ 2*n ∧ Nat.Coprime (t i) e := by
  obtain ⟨p,k,hp,he⟩ := he
  let t := fun i : Fin n => if p ∣ 2*i.val+1 then 2*i.val+2 else 2*i.val+1
  have hbounds (i) : 2*i.val < t i ∧ t i ≤ 2*i.val+2 := by
    unfold t
    split <;> omega
  refine ⟨t,?_,?_⟩
  · intro i l h
    have hi := hbounds i
    have hl := hbounds l
    exact Fin.ext (by omega)
  intro i
  refine ⟨(hbounds i).2.trans (by omega),?_⟩
  rw [he]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  unfold t
  split
  · intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (by assumption : p ∣ 2*i.val+1)).mpr hd)
  assumption

theorem sparse_bound (hj : 0 < j) (h : (2*n)^j < e)
    (he : ∃ p k : ℕ, Nat.Prime p ∧ e = p^k) :
    n*(roots e j).card ≤ Nat.totient e := by
  obtain ⟨t,ht,hu⟩ := small_units n he
  apply roots_bound (fun i => ZMod.unitOfCoprime (t i) (hu i).2)
  intro i l hil
  have hmod := congrArg Units.val hil
  simp only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow] at hmod
  have hb (a) : t a ^ j < e := (Nat.pow_le_pow_left (hu a).1 j).trans_lt h
  exact ht ((Nat.pow_left_inj hj.ne').mp
    (((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod).eq_of_lt_of_lt (hb i) (hb l)))

theorem sparse (j n : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, ∀ e : ℕ, ∀ [NeZero e], N < e →
      (∃ p k : ℕ, Nat.Prime p ∧ e = p^k) → n*(roots e j).card ≤ Nat.totient e :=
  ⟨(2*n)^j,fun _ _ h he => sparse_bound hj h he⟩

end
end Liouville.Coeff
