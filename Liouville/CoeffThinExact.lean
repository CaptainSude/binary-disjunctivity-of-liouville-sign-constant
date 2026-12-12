import Liouville.CoeffThinWindow
import Liouville.CoeffExact

namespace Liouville.Coeff
open Finset Tower
noncomputable section
variable {G I V : Type} {D : Network V I G} {Pr : Finset ℕ} {Z j : ℕ}
  {P ε E : ℝ} {a : V → ℝ} {b : V → ℚ}

/-- Exact transport of reduced numerators on the surviving edges.
The congruence persists on every divisor of the common denominator. -/
theorem thin_exact (A : Part D)
    (hp : ∀ p ∈ Pr, Nat.Prime p) (hb : ∀ p ∈ Pr, (p:ℝ) ≤ P)
    (mem : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hu : Replicate.SrcUnique A) (hv : Replicate.Unique A)
    (hd : ∀ x ∈ A.verts, (b x).den ≤ Z)
    (ha : ∀ x ∈ A.verts, |a x-(b x:ℝ)| ≤ E)
    (he : ∀ i ∈ A.links, Near 1 ε ((D.q i:ℝ)^j*a (D.src i) - (D.p i:ℝ)^j*a (D.dst i)))
    (small : (ε + 2*P^j*E)*(Z:ℝ)^2 < 1) :
    ∃ F ⊆ A.links, A.links.card ≤ F.card + 2*A.verts.card*Pr.card*Nat.log 2 Z ∧
      ∀ i ∈ F, (b (D.src i)).den = (b (D.dst i)).den ∧
        (D.q i).Coprime (b (D.src i)).den ∧ (D.p i).Coprime (b (D.dst i)).den ∧
        ∀ e : ℕ, e ∣ (b (D.src i)).den →
          (D.q i:ZMod e)^j*(b (D.src i)).num = (D.p i:ZMod e)^j*(b (D.dst i)).num := by
  obtain ⟨F,hF,hc,hs⟩ := thin A (fun x => (b x).den) hp mem hu hv
    (fun x hx => ⟨(b x).den_pos,hd x hx⟩)
  refine ⟨F,hF,hc,fun i hi => ?_⟩
  obtain ⟨hx,hy⟩ := A.endpoints _ (hF hi)
  obtain ⟨hp,hq⟩ := mem _ (hF hi)
  obtain ⟨hs,ht⟩ := hs _ hi
  have h := exact_edge (ha _ hx) (ha _ hy) (Nat.cast_le.mpr (hd _ hx))
    (Nat.cast_le.mpr (hd _ hy)) (hb _ hp) (hb _ hq) (he _ (hF hi)) small
  obtain ⟨h₁,h₂⟩ := den_edge h hs ht
  exact ⟨h₁,hs,ht,h₂⟩

end
end Liouville.Coeff
