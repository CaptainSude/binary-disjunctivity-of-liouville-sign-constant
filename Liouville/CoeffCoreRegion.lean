import Liouville.CoeffCorePrimes
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {P : Subgroup (ℝ → G)} {Γ : Subgroup G}
    {M : Model P Γ} {D : Network ℝ I G} {Y : ℕ} {Pr : Finset ℕ} {p L ε : ℝ}

theorem region_unique (A : M.Region D Y Pr p L ε) (B : Part D) :
    SrcUnique B ∧ Unique B := by
  have sep : Priming.Separated D.vertices id :=
    fun x hx y hy h => le_of_not_gt (fun he => h (A.window.separated x hx y hy he))
  have ho : Priming.Ordered D Pr :=
    Priming.ordered sep A.window.positive (fun _ h => (A.window.band _ h).1)
      (fun _ hi => (A.labels _ hi).1) (fun _ hi => (A.labels _ hi).2) A.narrow A.distinct
  exact ⟨fun i hi j hj he h => ho.source i (B.esub hi) j (B.esub hj) he h.1 h.2,
    fun i hi j hj he h => ho.target i (B.esub hi) j (B.esub hj) he h.2 h.1⟩

theorem region_both (A : M.Region D Y Pr p L ε) (B : Part D) :
    SrcUnique (both B) ∧ Unique (both B) := by
  obtain ⟨hs,hu⟩ := region_unique A B
  have ho : Ordered B := fun i hi => A.ordered i (B.esub hi)
  exact ⟨src_both ho hu hs,unique_both ho hu hs⟩

theorem region_labels (A : M.Region D Y Pr p L ε) (B : Part D) :
    ∀ i ∈ (both B).links, (oriented D).p i ∈ Pr ∧ (oriented D).q i ∈ Pr :=
  both_primes fun i hi => A.labels i (B.esub hi)

theorem region_primes (A : M.Region D Y Pr p L ε) (B : Part D) :
    ∀ i ∈ (both B).links, ((oriented D).p i).Prime ∧ ((oriented D).q i).Prime := by
  intro i hi
  obtain ⟨hp,hq⟩ := region_labels A B i hi
  exact ⟨A.primes _ hp,A.primes _ hq⟩

end
end Liouville.Coeff
