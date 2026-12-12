import Liouville.RigidWeak
namespace Liouville.Tower.Priming
open Finset Polynomial
noncomputable section
variable {a b d : ℕ} {x y t : ℝ} {p q : ℝ[X]}

variable {B A : ℕ} {L : ℝ} {F : ℝ → ℝ}

theorem bad_prime (h : ¬ Weak F x L B d 1) (hs : Room A B d L) :
    ∃ p : ℕ, p.Prime ∧ ∀ a : ℕ, 0 < a → a ≤ A → Weak F x L B d a → p ∣ a := by
  classical
  by_cases hx : ∃ m : ℕ, 0 < m ∧ m ≤ A ∧ Weak F x L B d m
  · let m := Nat.find hx
    obtain ⟨hm,hA,hw⟩ := Nat.find_spec hx
    have hn : m ≠ 1 := by
      intro he
      exact h (he ▸ (show Weak F x L B d m from hw))
    refine ⟨m.minFac,Nat.minFac_prime hn,?_⟩
    intro a ha hl hu
    have hk := Nat.gcd_le_left a hm
    have ht := Nat.find_min' hx (m:=m.gcd a)
      ⟨Nat.gcd_pos_of_pos_left a hm,hk.trans hA,hw.gcd hu hm ha hs hA hl⟩
    have he : m.gcd a = m := le_antisymm hk ht
    exact (Nat.minFac_dvd m).trans (he ▸ Nat.gcd_dvd_right m a)
  exact ⟨2,Nat.prime_two,fun m hm he hh => (hx ⟨m,hm,he,hh⟩).elim⟩

theorem bad_set {ι : Type} (K : Finset ι) (P : Finset ℕ) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ K, ¬ Weak (F i) x L B d 1) (hs : Room A B d L) :
    ∃ D ⊆ P, D.card ≤ K.card ∧
      ∀ a : ℕ, 0 < a → a ≤ A → (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P) →
      (∀ p ∈ D, ¬ p ∣ a) → ∀ i ∈ K, ¬ Weak (F i) x L B d a := by
  classical
  choose p hp hu using fun i : ↥K => bad_prime (h i.val i.property) hs
  let D := P ∩ univ.image p
  refine ⟨D,inter_subset_left,?_,?_⟩
  · exact (card_le_card (inter_subset_right (s₁:=P))).trans
      (card_image_le.trans (by simp))
  intro a ha hl he hd i hi hw
  let j : ↥K := ⟨i,hi⟩
  have ht := hu j a ha hl hw
  exact hd (p j) (mem_inter.mpr ⟨he _ (hp j) ht,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩) ht
end
end Liouville.Tower.Priming
