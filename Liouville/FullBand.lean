import Liouville.PrimeSelection
import Mathlib.NumberTheory.Primorial
namespace Liouville.Residues
open Finset
noncomputable section

def intervalPrimes (P : ℕ) := (Ico (P+1) (P+P+1)).filter Nat.Prime

theorem in_interval {p P : ℕ} :
    p ∈ intervalPrimes P ↔ (P < p ∧ p ≤ 2*P) ∧ p.Prime := by
  simp only [intervalPrimes,mem_filter,mem_Ico]
  exact and_congr (by omega) Iff.rfl

theorem cop_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) {m : ℕ}
    (h : ∀ i ∈ s, Nat.Coprime m (f i)) : Nat.Coprime m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul_right (ih fun i hi => h i (mem_insert_of_mem hi))

def fullBand {P : ℕ} (hp : 0 < P) (hn : 0 < (intervalPrimes P).card) :
    PrimeBand (primorial P) P where
  mpos := primorial_pos _
  width := hp
  N := (intervalPrimes P).card
  nonempty := hn
  p i := ((intervalPrimes P).equivFin.symm i).val
  prime i := (in_interval.mp ((intervalPrimes P).equivFin.symm i).property).2
  distinct := Subtype.val_injective.comp (intervalPrimes P).equivFin.symm.injective
  lower i := (in_interval.mp ((intervalPrimes P).equivFin.symm i).property).1.1
  upper i := (in_interval.mp ((intervalPrimes P).equivFin.symm i).property).1.2
  fresh := by
    apply cop_prod
    intro i _
    have hi := in_interval.mp ((intervalPrimes P).equivFin.symm i).property
    apply Nat.Coprime.symm
    unfold primorial
    apply cop_prod
    intro q hq
    obtain ⟨hq, hpr⟩ := mem_filter.mp hq
    exact (Nat.coprime_primes hi.2 hpr).mpr (ne_of_gt
      (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hq)) hi.1.1))

theorem full_product {P : ℕ} (hp : 0 < P) (hn : 0 < (intervalPrimes P).card) :
    primorial (P*2) = primorial P * ∏ i, (fullBand hp hn).p i := by
  rw [Nat.mul_two,primorial_add]
  congr 1
  exact ((prod_coe_sort (intervalPrimes P) id).symm.trans
    (Fintype.prod_equiv (intervalPrimes P).equivFin _ _ (fun i => by
      simp [fullBand])))

theorem full_average {P k : ℕ} (hp : 0 < P) (hn : 0 < (intervalPrimes P).card)
    (w : Fin k → Bit) (x : ℕ) :
    (fullBand hp hn).average w x =
    (∑ p ∈ intervalPrimes P, meanOn x (signTest w p)) / (intervalPrimes P).card := by
  unfold PrimeBand.average
  rw [← sum_coe_sort (intervalPrimes P) (fun p => meanOn x (signTest w p))]
  exact congrArg (fun a : ℝ => a / ((intervalPrimes P).card:ℝ))
    (Fintype.sum_equiv (intervalPrimes P).equivFin.symm _ _ (fun _ => rfl))

end
end Liouville.Residues
