import Liouville.PhysicalSum
namespace Liouville.Interval
open Fit Finset Residues Filter Subgrid
noncomputable section

theorem cell_scale {x T d : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)
    (ε : ℝ) : ε * ((T:ℝ) / modulus s f)^(d+1) = sliceWeight s f * ε * (T:ℝ)^(d+1) := by
  rw [sliceWeight,weight_modulus,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv,pow_succ (modulus s f:ℝ),mul_inv]
  ring

def CellLaw (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c e : ℕ, ∀ z : ℚ, ∀ ε : ℝ, 0 < ε →
    ∃ B n K R : ℕ, 0 < K ∧
    ∀ᶠ x : ℕ in atTop, ∀ g w, (D.O c).onTiles (width a b i x) g →
      (D.O e).onTiles (width a b (i+1) x) w →
      ∀ u v : Finset (Band a x), Disjoint u v →
      ∀ j : Index x (width a b (i+1) x), ∀ f : Assignment u d,
      R * strideCap a x ^ 2 ≤ width a b (i+1) x / modulus u f / K →
      ∀ h : Directions u f, ∀ r : Fin (modulus u f),
      ∃ bad : Finset ℕ, Reduction B n bad ∧
      ∀ l : v, prime v l ∉ bad → |cellError u f g w z j (prime v l) h r| ≤
        ε * ((width a b (i+1) x:ℝ) / modulus u f)^(d+1)

theorem CellLaw.raw {D : Catalog} {d : ℕ} {a b : ℝ} (h : CellLaw D d a b)
    (ha : 0 < a) (hr : ReindexRoom a b d) : RawLaw D d a b := by
  intro i c e z ε he
  obtain ⟨B,n,K,R,hk,hh⟩ := h i c e z ε he
  refine ⟨B,n,?_⟩
  filter_upwards [hh,reindexed_growth ha hr i K R hk] with x hx hsize
  intro g w hg hw u v huv j f
  obtain ⟨r,hor⟩ := select_origin u f.1 g w z j f.2
  obtain ⟨bad,hb,hd⟩ := hx g w hg hw u v huv j f.1 (hsize u f.1) f.2 r
  refine ⟨bad,hb,fun l hl => ?_⟩
  rw [hor _ (prime_pos v l),← cell_scale]
  exact hd l hl

end
end Liouville.Interval
