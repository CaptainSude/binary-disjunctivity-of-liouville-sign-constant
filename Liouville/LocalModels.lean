import Liouville.LocalGraphMap
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {S H : Type} [Group S] [Group H]

variable {m : ℕ}

structure Models (H : Type) [Group H] (m : ℕ) where
  small : Set (ℝ → H)
  lattice : Subgroup (ℝ → H)
  autom : Fin m → (H ≃* H)
  rep : Fin m → (ℝ → H)

namespace Models
variable (M : Models H m) (path : Pair → ℝ → H)

def model (i : Pair) (c : Fin m) := act (M.autom c) (path i) * M.rep c

def Rel (i j : Pair) :=
  ∃ c : Fin m, ∃ e ∈ M.small, ∃ γ ∈ M.lattice, path j = e * M.model path i c * γ

def Chart (t : Finset Pair) (p : Pair → S →* H) (u : ℝ → S)
    (e r : Pair → ℝ → H) :=
  (∀ i ∈ t, Function.Surjective (p i)) ∧
  (∀ i ∈ t, path i = e i*(p i ∘ u)*r i) ∧
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ φ : H ≃* H, (∀ z, p j z = φ (p i z)) →
    e j * (act φ (e i))⁻¹ ∈ M.small ∧
    ∃ c : Fin m, M.autom c = φ ∧ (M.rep c)⁻¹*((act φ (r i))⁻¹*r j) ∈ M.lattice

variable {M path} {t : Finset Pair} {p : Pair → S →* H} {u : ℝ → S} {e r : Pair → ℝ → H}

theorem Chart.rel (hc : M.Chart path t p u e r) {i j : Pair} (hi : i ∈ t) (hj : j ∈ t)
    (hne : i ≠ j) (he : (p i).ker = (p j).ker) : M.Rel path i j := by
  obtain ⟨hp,hx,hd⟩ := hc
  obtain ⟨φ,hφ⟩ := graph_map (hp i hi) (hp j hj) he
  obtain ⟨hs,c,hc',hγ⟩ := hd i hi j hj hne φ hφ
  refine ⟨c,_,hs,_,hγ,?_⟩
  rw [transport hφ (hx i hi) (hx j hj),model,hc']
  group

theorem Chart.test (hc : M.Chart path t p u e r)
    (ht : Test (fun i j => (p i).ker = (p j).ker) t) : Test (M.Rel path) t := by
  obtain ⟨n,f,g,a,b,c,d,ha,hb,hf,hg,hn,hk,hd⟩ := ht
  exact ⟨n,f,g,a,b,c,d,ha,hb,hf,hg,hn,hk,fun i hi j hj hne h =>
    hd i hi j hj hne (fun he => h (hc.rel hi hj hne he))⟩
end Models
end
end Liouville.LocalSieve
