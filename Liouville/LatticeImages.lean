import Liouville.LatticeWords
namespace Liouville.LocalSieve
open Finset
noncomputable section

variable {H S : Type} [Group H] [Group S] {a : ℕ}

def pairImage (p q : S →* H) := Set.range fun z => (p z,q z)
def autoGraph (φ : H ≃* H) := {x : H × H | x.2 = φ x.1}

theorem pair_graph {p q : S →* H} {φ : H ≃* H}
    (hp : Function.Surjective p) (he : ∀ z, q z = φ (p z)) :
    pairImage p q = autoGraph φ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact he z
  intro hx
  obtain ⟨z,hz⟩ := hp x.1
  exact ⟨z,Prod.ext hz ((he z).trans ((congrArg φ hz).trans (Eq.symm hx)))⟩

theorem graph_unique {φ ψ : H ≃* H} (h : autoGraph φ = autoGraph ψ) : φ = ψ := by
  ext x
  have he : (x,φ x) ∈ autoGraph ψ := h ▸ (show (x,φ x) ∈ autoGraph φ from rfl)
  exact he

theorem auto_list (images : Fin a → Set (H × H)) :
    ∃ f : Fin a → H ≃* H, ∀ i φ, images i = autoGraph φ → f i = φ := by
  classical
  have h (i : Fin a) : ∃ ψ : H ≃* H, ∀ φ, images i = autoGraph φ → ψ = φ := by
    by_cases he : ∃ φ, images i = autoGraph φ
    · obtain ⟨ψ,hψ⟩ := he
      exact ⟨ψ,fun _ hφ => graph_unique (hψ.symm.trans hφ)⟩
    exact ⟨MulEquiv.refl H,fun φ hφ => (he ⟨φ,hφ⟩).elim⟩
  exact Classical.axiomOfChoice h
end
end Liouville.LocalSieve
