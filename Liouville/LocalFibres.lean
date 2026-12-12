import Liouville.LocalModels
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {S H : Type} [Group S] [Group H]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Fixed (T : S → E → E) (K : Subgroup S) (x : E) :=
  ∀ g ∈ K, T g x = x

def Centred (T : S → E → E) (p : Pair → S →* H) (t : Finset Pair) (v : Pair → E) :=
  (∀ i ∈ t, Fixed T (p i).ker (v i)) ∧
  ∀ i ∈ t, ∀ j ∈ t, ¬ (p j).ker ≤ (p i).ker →
    ∀ w, Fixed T (p j).ker w → inner ℂ (v i) w = 0

theorem Centred.vanish {T : S → E → E} {p : Pair → S →* H} {t : Finset Pair} {v : Pair → E}
    (h : Centred T p t v) {i j : Pair} (hi : i ∈ t) (hj : j ∈ t)
    (hn : (p i).ker ≠ (p j).ker) : inner ℂ (v i) (v j) = 0 := by
  by_cases he : (p j).ker ≤ (p i).ker
  · have hz := h.2 j hj i hi (fun hu => hn (le_antisymm hu he)) _ (h.1 i hi)
    rw [← inner_conj_symm,hz,map_zero]
  exact h.2 i hi j hj he _ (h.1 j hj)

def Comparison (p : Pair → S →* H) (t : Finset Pair) :=
  ∃ (n : ℕ) (f : EuclideanSpace ℂ (Fin n)) (g : Pair → EuclideanSpace ℂ (Fin n))
    (r b a e : ℝ), 0 ≤ r ∧ 0 ≤ e ∧ ‖f‖^2 ≤ a ∧
    (∀ i ∈ t, r ≤ ‖inner ℂ f (g i)‖) ∧ (∀ i ∈ t, ‖g i‖^2 ≤ b) ∧
    a*(t.card*(b+t.card*e)) < ((t.card:ℝ)*r)^2 ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (T : S → E → E) (v : Pair → E), Centred T p t v ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ‖inner ℂ (g i) (g j) - inner ℂ (v i) (v j)‖ ≤ e

theorem Comparison.test {p : Pair → S →* H} {t : Finset Pair} (h : Comparison p t) :
    Test (fun i j => (p i).ker = (p j).ker) t := by
  obtain ⟨n,f,g,r,b,a,e,hr,he,hf,hc,hn,hk,F,N,I,T,v,ht,hd⟩ := h
  refine ⟨n,f,g,r,b,a,e,hr,he,hf,hc,hn,hk,?_⟩
  intro i hi j hj hne hu
  simpa only [ht.vanish hi hj hu,sub_zero] using hd i hi j hj hne
end
end Liouville.LocalSieve
