import Liouville.TowerDifference
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

def vec (n k : ℤ) (i : Bool) := if i then k else n
def pair (n k : ℤ) := Sum.elim (vec n 0) (vec n k)

theorem mixed (p : Form) :
    ∃ d : ℕ, 0 < d ∧ ∀ m n k : ℤ, (d:ℤ) ∣ k*(n-m) →
      Whole ((sample p n k - sample p n 0) - (sample p m k - sample p m 0)) := by
  obtain ⟨u,hu⟩ := slope p id
  obtain ⟨v,hv⟩ := slope u (Sum.elim Bool.not Bool.not)
  obtain ⟨d,hd,hw,_⟩ := denominator v
  refine ⟨d,hd,?_⟩
  intro m n k h
  have he (t : ℤ) : sample p t k - sample p t 0 = k * atInt u (pair t k) :=
    hu (vec t 0) (vec t k) k (by intro i; cases i <;> simp [vec])
  have ht := hv (pair m k) (pair n k) (n-m) (by
    rintro (i|i) <;> cases i <;> simp [pair,vec])
  rw [he,he,← mul_sub,ht,← mul_assoc]
  obtain ⟨z,hz⟩ := h
  rw [← Int.cast_mul,hz,Int.cast_mul,Int.cast_natCast]
  convert (hw (Sum.elim (pair m k) (pair n k))).times z using 1
  ring
end
end Liouville.Tower
