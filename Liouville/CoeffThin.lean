import Liouville.CoeffDivisor

namespace Liouville.Coeff
open Finset Tower
open scoped Classical
noncomputable section
variable {G I V : Type} {D : Network V I G} {Pr : Finset ℕ} {Z : ℕ}

theorem factor_card {d : ℕ} (hz : d ≤ Z) : d.primeFactors.card ≤ Nat.log 2 Z := by
  by_cases hd : 0 < d
  · refine Nat.le_log_of_pow_le (by decide) ?_
    exact (pow_card_le_prod d.primeFactors id 2
      (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
        ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans hz)
  simp [show d = 0 by omega]

theorem bad_card (hp : ∀ p ∈ Pr, Nat.Prime p) {d : ℕ} (hd : 0 < d) (hz : d ≤ Z) :
    (Pr.filter (fun p => ¬p.Coprime d)).card ≤ Nat.log 2 Z := by
  have hs : Pr.filter (fun p => ¬p.Coprime d) ⊆ d.primeFactors := by
    intro p hp'
    obtain ⟨he,hn⟩ := mem_filter.mp hp'
    exact Nat.mem_primeFactors.mpr ⟨hp _ he,by
      by_contra h
      exact hn ((hp _ he).coprime_iff_not_dvd.mpr h),hd.ne'⟩
  exact (card_le_card hs).trans (factor_card hz)

def restricted (A : Part D) : Network V I G :=
  { D with vertices := A.verts, edges := A.links, inside := A.endpoints }

theorem thin (A : Part D) (d : V → ℕ)
    (hp : ∀ p ∈ Pr, Nat.Prime p)
    (mem : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hu : Replicate.SrcUnique A) (hv : Replicate.Unique A)
    (hd : ∀ x ∈ A.verts, 0 < d x ∧ d x ≤ Z) :
    ∃ E ⊆ A.links, A.links.card ≤ E.card + 2*A.verts.card*Pr.card*Nat.log 2 Z ∧
      ∀ i ∈ E, (D.q i).Coprime (d (D.src i)) ∧ (D.p i).Coprime (d (D.dst i)) := by
  let bad (x : V) := if x ∈ A.verts then Pr.filter (fun p => ¬ p.Coprime (d x)) else ∅
  have hb (x : V) : (bad x).card ≤ Nat.log 2 Z := by
    by_cases hx : x ∈ A.verts
    · rw [show bad x = _ from if_pos hx]
      exact bad_card hp (hd x hx).1 (hd x hx).2
    simp [bad,hx]
  have ho : Priming.Ordered (restricted A) Pr :=
    ⟨fun _ hi => (mem _ hi).1,fun _ hi => (mem _ hi).2,
      fun i hi j hj he h₁ h₂ => hu i hi j hj he ⟨h₁,h₂⟩,
      fun i hi j hj he h₁ h₂ => hv i hi j hj he ⟨h₂,h₁⟩⟩
  have safe (x : V) (hx : x ∈ A.verts) (p : ℕ) (he : p ∈ Pr) (hn : p ∉ bad x) :
      p.Coprime (d x) := by
    rw [show bad x = _ from if_pos hx] at hn
    by_contra hh
    exact hn (mem_filter.mpr ⟨he,hh⟩)
  refine ⟨_,(Priming.clean (restricted A) bad).esub,Priming.clean_cost ho hb,?_⟩
  intro i hi
  obtain ⟨hi,hs,ht⟩ := mem_filter.mp hi
  exact ⟨safe _ (A.endpoints i hi).1 _ (mem i hi).2 hs,
    safe _ (A.endpoints i hi).2 _ (mem i hi).1 ht⟩

end
end Liouville.Coeff
