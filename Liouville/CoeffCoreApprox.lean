import Liouville.CoeffCoreSteps
import Liouville.CoeffIteration
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {P : Subgroup (ℝ → G)} {Γ : Subgroup G}
    {M : Model P Γ} {D : Network ℝ I G} {Y : ℕ} {Q : Finset ℕ}
    {p L ε₀ ε : ℝ} {a : ℝ → ℝ} {b j P₀ t k : ℕ}

/-- Pruning followed by the walk collision argument gives a rational
approximation at every retained vertex, with no numerator restriction. -/
theorem core_approx (H : M.Region D Y Q p L ε₀) (A : Part D)
    (h : ∀ i ∈ A.links, Near b ε ((D.q i:ℝ)^j*a (D.src i) - (D.p i:ℝ)^j*a (D.dst i)))
    (hP : ∀ p ∈ Q, p ≤ P₀) (hcount : (Nat.log 2 (P₀^k))^(2*k)*A.verts.card < t^k)
    (hj : 0 < j) (he : 0 ≤ ε) (h₀ : 1 ≤ P₀) :
    ∃ B : Part D, B.links ⊆ A.links ∧ B.verts ⊆ A.verts ∧
      A.links.card ≤ B.links.card + (t+2*Nat.log 2 ((P₀^k)^2)*Q.card)*A.verts.card ∧
      ∃ r : ℝ → ℚ, ∀ x ∈ B.verts, (r x).den ≤ (P₀^k)^(2*j)*2 ∧
        |(b:ℝ)*a x-r x| ≤ 2*((P₀:ℝ)^k)^j*(k*(P₀:ℝ)^(k*j)*(b*ε)) := by
  obtain ⟨B,hB,hv,hc,hd⟩ := core A (t+2*Nat.log 2 ((P₀^k)^2)*Q.card)
  obtain ⟨hs,hu⟩ := region_both H B
  have hn := both_distinct (A := B) fun i hi => H.ordered i (B.esub hi)
  have hl : (Nat.log 2 (P₀^k))^(2*k)*B.verts.card < t^k :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hv)) hcount
  have ht := both_steps (A := B) (fun i hi => h i (hB hi))
  have hw := walk_approx (A := both B) (a := fun x => (b:ℝ)*a x)
    (P := P₀) (k := k) (L := t) (ε := b*ε) H.primes hP (region_labels H B)
    hn hs hu h₀ hj (by positivity) ht hd hl
  choose! r hr using hw
  exact ⟨B,hB,hv,hc,r,hr⟩
end
end Liouville.Coeff
