import Liouville.SieveBand
namespace Liouville.Sieve
open Finset Sliding Fit
noncomputable section

structure Packet (S : Finset ℕ) (η : ℝ) where
  X : ℕ
  H : ℕ
  pos : 0 < H
  short : H ≤ X
  space : Spaced X H S
  row : ℕ → Row
  unit : ∀ x ∈ S, ∀ j, |row x j| ≤ 1
  threshold : 0 < η
  corr : ∀ x ∈ S, η*H ≤ |localSum H x (row x)|
  menu : Finset (Finset ℕ)
  separate : (menu : Set (Finset ℕ)).PairwiseDisjoint id
  primes : ∀ p ∈ menu.biUnion id, Nat.Prime p
  dyadic : ∀ Q ∈ menu, ∃ R : ℝ, 0 < R ∧ ∀ p ∈ Q, R ≤ p ∧ (p:ℝ) ≤ 2*R ∧ p ≤ H
  room : largeMass (menu.biUnion id) X H S.card η

namespace Packet
variable {S : Finset ℕ} {η : ℝ} (D : Packet S η)

def f (x t : ℕ) := sign t * D.row x (t-(x+1))

theorem unit_f (x : ℕ) (hx : x ∈ S) (t : ℕ) (_ : t ∈ Ioc x (x+D.H)) : |D.f x t| ≤ 1 := by
  rw [f,abs_mul,Residues.sign_abs,one_mul]
  exact D.unit x hx _

theorem corr_f (x : ℕ) (hx : x ∈ S) : η*D.H ≤ |∑ t ∈ Ioc x (x+D.H), D.f x t| := by
  rw [← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sum_range,show x+D.H+1-(x+1) = D.H by omega]
  simpa only [f,Nat.add_sub_cancel_left,localSum] using D.corr x hx

theorem select_band :
    ∃ Q ∈ D.menu, η/16*S.card*Q.card < ((Good S Q D.H D.f η).card:ℝ) := by
  have ht := weighted D.space D.short D.threshold D.unit_f D.corr_f D.primes D.room
  unfold mass at ht
  rw [sum_biUnion D.separate,sum_biUnion D.separate,sum_mul] at ht
  obtain ⟨Q,hq,hh⟩ := exists_lt_of_sum_lt ht
  obtain ⟨R,hr,hp⟩ := D.dyadic Q hq
  exact ⟨Q,hq,good_count hr D.pos D.threshold D.unit_f hp hh⟩

def chosen := D.select_band.choose
def selected := Good S D.chosen D.H D.f η

theorem chosen_mem : D.chosen ∈ D.menu := D.select_band.choose_spec.1
theorem selected_size : η/16*S.card*D.chosen.card < (D.selected.card:ℝ) :=
  D.select_band.choose_spec.2

end Packet
end
end Liouville.Sieve
