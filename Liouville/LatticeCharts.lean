import Liouville.LatticeImages
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {H : Type} [Group H] {b m a : ℕ}
namespace Grid
variable (G : Grid H b)

variable {A : Mesh} {G : Graph A} {η : ℝ} {D : Packet A.S η} {k j : ℕ}

def Inputs (G : Graph A) (D : Packet A.S η) (k m j : ℕ) (H : Type) [Group H] :=
  ∃ (b a : ℕ) (L : Grid H b) (images : Fin a → Set (H × H)) (small : Set (ℝ → H))
    (path : Pair → ℝ → H), a*(L.period^b)^L.period ≤ m ∧
    (∀ t ⊆ cell G D j, t.card = k+1 →
      ∃ (S : Type) (_ : Group S) (p : Pair → S →* H) (u : ℝ → S) (e r : Pair → ℝ → H),
        Comparison p t ∧ (∀ i ∈ t, Function.Surjective (p i)) ∧
        (∀ i ∈ t, path i = e i*(p i ∘ u)*r i) ∧
        ∀ i ∈ t, ∀ l ∈ t, i ≠ l → (p i).ker = (p l).ker →
          (∃ w, images w = pairImage (p i) (p l)) ∧
          ∀ φ : H ≃* H, (∀ z, p l z = φ (p i z)) →
            e l * (act φ (e i))⁻¹ ∈ small ∧ L.Rational ((act φ (r i))⁻¹*r l)) ∧
    ∀ x ∈ cell G D j, ∀ y ∈ cell G D j, ∀ e ∈ small, ∀ f ∈ small, ∀ γ ∈ L.paths,
      path x = (e*f⁻¹)*path y*γ → (x.1,y.1) ∈ G.edges (y.2,x.2)

theorem Inputs.geometry (h : Inputs G D k m j H) : Geometry G D k m j H := by
  obtain ⟨b,a,L,images,small,path,hm,ht,he⟩ := h
  obtain ⟨f,hf⟩ := auto_list images
  obtain ⟨M,hs,hl,hd⟩ := L.dictionary small f hm
  refine ⟨M,path,?_,by rw [hs,hl]; exact he⟩
  intro t hu hk
  obtain ⟨S,I,p,u,e,r,hc,hp,hx,hq⟩ := ht t hu hk
  refine ⟨S,I,p,u,e,r,⟨hp,hx,?_⟩,hc⟩
  intro i hi l hli hn φ hφ
  have hker : (p i).ker = (p l).ker := by
    ext z
    simp only [MonoidHom.mem_ker,hφ]
    exact (φ.map_eq_one_iff).symm
  obtain ⟨⟨w,hw⟩,hb⟩ := hq i hi l hli hn hker
  obtain ⟨ha,hr⟩ := hb φ hφ
  obtain ⟨c,hc',hγ⟩ := hd w _ hr
  exact ⟨hs.symm ▸ ha,c,hc'.trans (hf w φ (hw.trans (pair_graph (hp i hi) hφ))),hγ⟩

end Grid
end
end Liouville.LocalSieve
