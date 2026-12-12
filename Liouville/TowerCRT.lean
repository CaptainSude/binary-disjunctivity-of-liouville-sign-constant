import Liouville.TowerLattice
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {u : ℝ} {P : Subgroup (ℝ → G)}

theorem Charts.intersect (H : Charts P Γ) (hg : g ∈ P) (hu : 0 < u)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h₁ : g ∈ lattice Γ (u*a)) (h₂ : g ∈ lattice Γ (u*b)) : g ∈ lattice Γ u := by
  obtain ⟨e,he⟩ := (H g hg u hu a ha h₁).power h₁
  obtain ⟨f,hf⟩ := (H g hg u hu b hb h₂).power h₂
  obtain ⟨j,k,h⟩ := bezout g (hc.pow e f)
  exact h.symm ▸ (lattice Γ u).mul_mem ((lattice Γ u).zpow_mem he j)
    ((lattice Γ u).zpow_mem hf k)

theorem Charts.split (H : Charts P Γ) (hg : g ∈ P) (hu : 0 < u)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (h : g ∈ lattice Γ u) :
    ∃ x ∈ P, ∃ y ∈ P, x ∈ lattice Γ (u/a) ∧ y ∈ lattice Γ (u/b) ∧ g = x*y := by
  have lift (d : ℕ) (hd : 0 < d) : ∃ e : ℕ, g ^ (d^e : ℕ) ∈ lattice Γ (u/d) := by
    have ht : g ∈ lattice Γ (u/d*d) := by rwa [div_mul_cancel₀ _ (by positivity)]
    exact (H g hg (u/d) (by positivity) d hd ht).power ht
  obtain ⟨e,he⟩ := lift a ha
  obtain ⟨f,hf⟩ := lift b hb
  obtain ⟨j,k,hh⟩ := bezout g (hc.pow e f)
  exact ⟨_,P.zpow_mem (P.pow_mem hg _) j,_,P.zpow_mem (P.pow_mem hg _) k,
    (lattice Γ (u/a)).zpow_mem he j,(lattice Γ (u/b)).zpow_mem hf k,hh⟩

theorem Charts.meet (H : Charts P Γ) (hu : 0 < u) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) :
    P ⊓ lattice Γ (u/a) ⊓ lattice Γ (u/b) = P ⊓ lattice Γ (u/(a*b)) := by
  have h₁ : u/((a:ℝ)*b)*b = u/a := by field_simp
  have h₂ : u/((a:ℝ)*b)*a = u/b := by field_simp
  ext g
  constructor
  · rintro ⟨⟨hg,hx⟩,hy⟩
    exact ⟨hg,H.intersect hg (by positivity) ha hb hc (by rwa [h₂]) (by rwa [h₁])⟩
  rintro ⟨hg,hx⟩
  exact ⟨⟨hg,h₁ ▸ subgrid Γ _ b hx⟩,h₂ ▸ subgrid Γ _ a hx⟩
end
end Liouville.Tower
