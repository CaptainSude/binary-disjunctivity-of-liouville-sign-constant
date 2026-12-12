import Liouville.CoeffThin

namespace Liouville.Coeff
open Finset Tower
noncomputable section
variable {G I V : Type} {D : Network V I G} {Pr : Finset ℕ} {Z : ℕ}

theorem thin_ordered (A : Part D) (d : V → ℕ)
    (hp : ∀ p ∈ Pr, Nat.Prime p) (ho : Priming.Ordered D Pr)
    (hd : ∀ x ∈ A.verts, 0 < d x ∧ d x ≤ Z) :
    ∃ E ⊆ A.links, A.links.card ≤ E.card + 2*A.verts.card*Pr.card*Nat.log 2 Z ∧
      ∀ i ∈ E, (D.q i).Coprime (d (D.src i)) ∧ (D.p i).Coprime (d (D.dst i)) := by
  refine thin A d hp (fun i hi => ⟨ho.first i (A.esub hi),ho.second i (A.esub hi)⟩) ?_ ?_ hd
  · exact fun i hi j hj he h => ho.source i (A.esub hi) j (A.esub hj) he h.1 h.2
  exact fun i hi j hj he h => ho.target i (A.esub hi) j (A.esub hj) he h.2 h.1

theorem thin_window {D : Network ℝ I G} {p : ℝ} {Y : ℕ} (A : Part D) (d : ℝ → ℕ)
    (geo : ClusterPack.Window A.verts Pr p Y)
    (hp : ∀ p ∈ Pr, Nat.Prime p)
    (mem : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hdist : Priming.InjectiveEdges D)
    (hn : ∀ i ∈ A.links, |D.p i*D.src i-D.q i*D.dst i| ≤ p/10)
    (hd : ∀ x ∈ A.verts, 0 < d x ∧ d x ≤ Z) :
    ∃ E ⊆ A.links, A.links.card ≤ E.card + 2*A.verts.card*Pr.card*Nat.log 2 Z ∧
      ∀ i ∈ E, (D.q i).Coprime (d (D.src i)) ∧ (D.p i).Coprime (d (D.dst i)) := by
  have hs : Priming.Separated A.verts id :=
    fun x hx y hy h => le_of_not_gt (fun he => h (geo.separated x hx y hy he))
  have ho : Priming.Ordered (restricted A) Pr :=
    Priming.ordered (D:=restricted A) hs geo.positive (fun _ h => (geo.band _ h).1)
      (fun _ hi => (mem _ hi).1) (fun _ hi => (mem _ hi).2) hn
      (fun i hi j hj => hdist i (A.esub hi) j (A.esub hj))
  exact thin_ordered (restricted A).full d hp ho hd

end
end Liouville.Coeff
