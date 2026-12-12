import Liouville.CoeffRoots
import Liouville.CoeffDivisor
import Mathlib.Data.ZMod.Units
namespace Liouville.Coeff
open Finset
noncomputable section
variable {e j n d : ℕ} [NeZero d]

/-- Lift a set of distinct j-th powers through reduction of units.
We require distinctness only modulo a prime-power divisor. -/
theorem roots_bound_of_dvd (hed : e ∣ d) (hj : 0 < j) (h : (2*n)^j < e)
    (he : ∃ p k : ℕ, Nat.Prime p ∧ e = p^k) :
    n*(roots d j).card ≤ Nat.totient d := by
  obtain ⟨s,hs⟩ := (ZMod.unitsMap_surjective hed).hasRightInverse
  obtain ⟨t,ht,hu⟩ := small_units n he
  let u (i) := ZMod.unitOfCoprime (t i) (hu i).2
  apply roots_bound (fun i => s (u i))
  intro i l hil
  have hp := congrArg (ZMod.unitsMap hed) hil
  change ZMod.unitsMap hed ((s (u i))^j) = ZMod.unitsMap hed ((s (u l))^j) at hp
  rw [map_pow,map_pow,hs,hs] at hp
  have hmod := congrArg Units.val hp
  simp only [u,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow] at hmod
  have hb (a) : t a ^ j < e := (Nat.pow_le_pow_left (hu a).1 j).trans_lt h
  exact ht ((Nat.pow_left_inj hj.ne').mp
    (((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod).eq_of_lt_of_lt (hb i) (hb l)))

theorem sparse_all (j n : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, ∀ d : ℕ, ∀ [NeZero d], N < d → n*(roots d j).card ≤ Nat.totient d := by
  obtain ⟨_,N,hN⟩ := divisor ((2*n)^j)
  refine ⟨N,?_⟩
  intro d _ hd
  obtain ⟨e,hed,hl,_,he⟩ := hN d hd
  exact roots_bound_of_dvd hed hj hl he

/-- Large moduli admit a divisor whose roots are both sparse and
bounded in absolute number by a constant depending only on j,n. -/
theorem sparse_divisor (j n : ℕ) (hj : 0 < j) :
    ∃ C D : ℕ, ∀ d : ℕ, D < d → ∃ (e : ℕ) (_ : NeZero e),
      e ∣ d ∧ (roots e j).card ≤ C ∧ n*(roots e j).card ≤ Nat.totient e := by
  obtain ⟨C,D,hD⟩ := divisor ((2*n)^j)
  refine ⟨max C j,D,?_⟩
  intro d hd
  obtain ⟨e,hed,hl,hu,he⟩ := hD d hd
  haveI : NeZero e := ⟨(Nat.zero_le _ |>.trans_lt hl).ne'⟩
  refine ⟨e,inferInstance,hed,?_,sparse_bound hj hl he⟩
  rcases hu with hp|hb
  · exact (roots_prime hp hj).trans (le_max_right _ _)
  have hs := card_le_univ (roots e j)
  rw [ZMod.card_units_eq_totient] at hs
  exact hs.trans ((Nat.totient_le e).trans (hb.trans (le_max_left _ _)))

end
end Liouville.Coeff
