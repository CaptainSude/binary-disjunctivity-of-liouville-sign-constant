import Liouville.CoeffThinExact
import Liouville.CoeffSparse

namespace Liouville.Coeff
open Finset Tower
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {M : Model P Γ} {Q : Finset ℕ} {Y Z j P' : ℕ}
  {L p ε₀ ε F : ℝ} {a : ℝ → ℝ} {r : ℝ → ℚ}

theorem thin_compatible (A : Part D) (H : M.Region D Y Q p L ε₀)
    (hP : ∀ q ∈ Q, q ≤ P')
    (Hr : ∀ x ∈ A.verts, (r x).den ≤ Z ∧ |a x - (r x:ℝ)| ≤ F)
    (he : ∀ i ∈ A.links, Near 1 ε ((D.q i:ℝ)^j*a (D.src i) - (D.p i:ℝ)^j*a (D.dst i)))
    (small : (ε + 2*(P':ℝ)^j*F)*(Z:ℝ)^2 < 1) :
    ∃ E ⊆ A.links, A.links.card ≤ E.card + 2*A.verts.card*Q.card*Nat.log 2 Z ∧
      Compatible D E r j := by
  have hs : Priming.Separated D.vertices id :=
    fun x hx y hy h => le_of_not_gt (fun he => h (H.window.separated x hx y hy he))
  have ho : Priming.Ordered D Q :=
    Priming.ordered hs H.window.positive (fun _ h => (H.window.band _ h).1)
      (fun _ hi => (H.labels _ hi).1) (fun _ hi => (H.labels _ hi).2) H.narrow H.distinct
  have hu : Replicate.SrcUnique A :=
    fun i hi j hj he h => ho.source i (A.esub hi) j (A.esub hj) he h.1 h.2
  have hv : Replicate.Unique A :=
    fun i hi j hj he h => ho.target i (A.esub hi) j (A.esub hj) he h.2 h.1
  obtain ⟨E,hE,hc,ht⟩ := thin_exact A H.primes (fun _ h => Nat.cast_le.mpr (hP _ h))
    (fun _ hi => H.labels _ (A.esub hi)) hu hv (fun x hx => (Hr x hx).1)
    (fun x hx => (Hr x hx).2) he small
  refine ⟨E,hE,hc,fun i hi => ?_⟩
  obtain ⟨hd,hq,hp,hm⟩ := ht i hi
  exact ⟨hd,hp,hq,hm⟩

end
end Liouville.Coeff
