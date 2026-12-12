import Liouville.RigidReady

namespace Liouville.Tower.Priming
open Finset
noncomputable section
variable {G V I : Type} {D : Network V I G} {Q : Finset ℕ} {T : ℝ} {x : V → ℝ}

def Separated (S : Finset V) (x : V → ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ |x a - x b|

theorem identify {S : Finset V} {a b : V} {t : ℝ} {q : ℕ}
    (hs : Separated S x) (ha : a ∈ S) (hb : b ∈ S)
    (ht : 0 < T) (hq : T ≤ q)
    (h₁ : |q*x a-t| ≤ T/10) (h₂ : |q*x b-t| ≤ T/10) : a = b := by
  by_contra he
  have hk := hs a ha b hb he
  have hr : (q:ℝ)*|x a-x b| ≤ T/10+T/10 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),← abs_mul,mul_sub,
      show (q:ℝ)*x a-q*x b = (q*x a-t)-(q*x b-t) by ring]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) q)]

theorem ordered (hs : Separated D.vertices x) (ht : 0 < T) (hq : ∀ p ∈ Q, T ≤ p)
    (hp : ∀ i ∈ D.edges, D.p i ∈ Q) (hr : ∀ i ∈ D.edges, D.q i ∈ Q)
    (he : ∀ i ∈ D.edges, |D.p i * x (D.src i) - D.q i * x (D.dst i)| ≤ T/10)
    (hu : ∀ i ∈ D.edges, ∀ j ∈ D.edges, D.src i = D.src j → D.dst i = D.dst j →
        D.p i = D.p j → D.q i = D.q j → i = j) : Ordered D Q := by
  refine ⟨hp,hr,?_,?_⟩
  · intro i hi j hj h h₁ h₂
    refine hu i hi j hj h ?_ h₁ h₂
    apply identify (t:=D.p j*x (D.src j)) hs (D.inside i hi).2 (D.inside j hj).2 ht
      (hq _ (hr j hj))
    · rw [abs_sub_comm,← h,← h₁,← h₂]
      exact he i hi
    rw [abs_sub_comm]
    exact he j hj
  intro i hi j hj h h₁ h₂
  refine hu i hi j hj ?_ h h₂ h₁
  apply identify (t:=D.q j*x (D.dst j)) hs (D.inside i hi).1 (D.inside j hj).1 ht
    (hq _ (hp j hj)) _ (he j hj)
  rw [← h,← h₁,← h₂]
  exact he i hi
end
end Liouville.Tower.Priming
