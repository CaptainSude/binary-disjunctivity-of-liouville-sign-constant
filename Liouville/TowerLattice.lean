import Liouville.TowerCycle
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

def lattice (Γ : Subgroup G) (u : ℝ) : Subgroup (ℝ → G) where
  carrier := {g | ∀ n : ℤ, g (u*n) ∈ Γ}
  one_mem' := fun _ => Γ.one_mem
  mul_mem' := fun hx hy n => Γ.mul_mem (hx n) (hy n)
  inv_mem' := fun hx n => Γ.inv_mem (hx n)

variable {u : ℝ} {P : Subgroup (ℝ → G)}

theorem subgrid (Γ : Subgroup G) (u : ℝ) (a : ℕ) :
    lattice Γ u ≤ lattice Γ (u*a) := by
  intro g h n
  rw [mul_assoc,← Int.cast_natCast a,← Int.cast_mul]
  exact h _

def Chart (Γ : Subgroup G) (u : ℝ) (g : ℝ → G) :=
  ∃ (l : ℕ) (p : Fin l → Form), ∀ n k : ℤ,
    g (u*n) ^ k ∈ Γ ↔ ∀ i, Whole (sample (p i) n k)

theorem Chart.power (hc : Chart Γ u g) (ha : g ∈ lattice Γ (u*a)) :
    ∃ e : ℕ, g ^ (a^e : ℕ) ∈ lattice Γ u := by
  obtain ⟨l,p,h⟩ := hc
  obtain ⟨e,he⟩ := simultaneously p a
    (fun i n => (h n 0).mp (by simp) i) (by
      intro i n k
      apply (h _ _).mp _ i
      rw [Int.cast_mul,Int.cast_natCast,← mul_assoc]
      exact Γ.zpow_mem (ha n) k)
  refine ⟨e,fun n => ?_⟩
  have ht := (h n ((a:ℤ)^e)).mpr (fun i => he i n)
  rw [← Nat.cast_pow,zpow_natCast] at ht
  exact ht

def Charts (P : Subgroup (ℝ → G)) (Γ : Subgroup G) :=
  ∀ g ∈ P, ∀ (u : ℝ), 0 < u → ∀ a : ℕ, 0 < a →
    g ∈ lattice Γ (u*a) → Chart Γ u g

theorem bezout {H : Type} [Group H] (x : H) (hc : a.Coprime b) :
    ∃ j k : ℤ, x = (x^a)^j * (x^b)^k := by
  refine ⟨a.gcdA b,a.gcdB b,?_⟩
  have ht := Nat.gcd_eq_gcd_ab a b
  rw [hc.gcd_eq_one,Nat.cast_one] at ht
  rw [← zpow_natCast x a,← zpow_natCast x b,← zpow_mul,← zpow_mul,← zpow_add,← ht,zpow_one]
end
end Liouville.Tower
