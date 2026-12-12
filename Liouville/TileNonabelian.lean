import Liouville.TileConstruct
import Liouville.TileScene
import Liouville.TileOriginal
namespace Liouville.Tile
open Finset Filter Tower Collision Polynomial
open scoped Classical
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {C : Coeff.Chart M}
  {b d n h : ℕ} {x y L Y t : ℝ}

/-- On the original windows no fixed nonzero horizontal character is
approximable with bounded period and error. -/
def Excluded (A : M.Sequence I) :=
  ∀ m : Fin M.h → ℤ, m ≠ 0 → ∀ (d : ℕ) (H : ℝ), ∀ᶠ i in atTop,
    ∀ x ∈ (A.D i).vertices, ∀ p : Polynomial ℝ,
      (∀ t, M.Z.FormValue ((A.D i).path x) m t = p.eval t) →
      ¬ Collision.Horizontal p (Tower.Priming.window x (A.L i)) d H

/-- Choose representatives coordinate by coordinate, preserving the
scaling relation even away from the vertices. -/
theorem character_polynomials (A : M.Sequence I) :
    ∃ g : ℕ → ℝ → (Fin M.h → ℤ) → ℝ[X],
      (∀ i x m (q : ℕ), g i x (q • m) = Polynomial.C (q:ℝ) * g i x m) ∧
      ∀ i, ∀ x ∈ (A.D i).vertices, ∀ m, (g i x m).natDegree ≤ M.N ∧
        ∀ t, M.Z.FormValue ((A.D i).path x) m t = (g i x m).eval t := by
  have h (i : ℕ) (x : ℝ) (j : Fin M.h) :
      ∃ p : ℝ[X], x ∈ (A.D i).vertices →
        p.natDegree ≤ M.N ∧ ∀ t, M.Z.hor ((A.D i).path x t) j = p.eval t := by
    by_cases hx : x ∈ (A.D i).vertices
    · obtain ⟨p,hp,he⟩ := M.poly _ ((A.sites i).paths x hx) (M.project.hor j)
      exact ⟨p,fun _ => ⟨hp,fun t => (M.project.horizontal _ j).trans (he t)⟩⟩
    exact ⟨0,fun hx' => False.elim (hx hx')⟩
  choose p hp using h
  refine ⟨fun i x m => ∑ j, Polynomial.C (m j:ℝ)*p i x j,?_,?_⟩
  · intro i x m q
    simp only [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,map_mul,
      Finset.mul_sum,mul_assoc]
  intro i x hx m
  refine ⟨natDegree_sum_le_of_forall_le _ _
    (fun j _ => (natDegree_C_mul_le _ _).trans (hp i x j hx).1),fun t => ?_⟩
  simp only [Priming.Layer.FormValue,eval_finset_sum,eval_mul,eval_C,
    fun j => (hp i x j hx).2 t]

theorem nonabelian (D : Coeff.Normalized A C) (v : Fin M.z)
    (J : Fin M.h → Fin M.h → ℤ) (hn : ∃ i, J i ≠ 0) (he : Excluded A)
    (F : Run A D.U D.D.width M.N J (D.X.x-D.r)
      ((Coeff.vertical C.J D.X.x D.r D.X.z - D.s) v)) :
    Collision.Nonabelian F.mesh := by
  obtain ⟨g,hs,hg⟩ := character_polynomials A
  have hV : ∀ᶠ i in atTop, ∀ x ∈ (F.mesh i).S,
      (F.frame i).T.pos x ∈ (A.D (F.ψ i)).vertices := by
    filter_upwards [F.grows.eventually D.many.2] with i hi x hx
    rcases mem_union.mp ((F.frame i).pos_mem hx) with h|h
    · obtain ⟨e,hh,he⟩ := mem_image.mp h
      rw [← he]
      exact ((A.D _).inside _ (hi.1 hh)).1
    obtain ⟨e,hh,he⟩ := mem_image.mp h
    rw [← he]
    exact ((A.D _).inside _ (hi.1 hh)).2
  let O : Original (F.fields hn) := {
    I := fun i x => Priming.window ((F.frame i).T.pos x) (A.L (F.ψ i))
    g := fun i x => g (F.ψ i) ((F.frame i).T.pos x)
    scale := fun _ _ m q => hs _ _ m q
    compare := by
      intro m _
      refine ⟨M.N,D.b,2,0,D.horizontal.den,by norm_num,?_⟩
      filter_upwards [F.grows.eventually (pullback D m),
        F.height.eventually (eventually_ge_atTop 2),hV] with i hi hy hv w x hx
      obtain ⟨hl,hu⟩ := (F.frame i).T.loc x hx
      obtain ⟨hd,hf⟩ := hg _ _ (hv x hx) m
      exact hi _ ((F.frame i).pos_mem hx) _ hy hl hu _ hd hf
  }
  refine ⟨_,_,_,_,O,?_⟩
  intro m hm d H τ hτ
  filter_upwards [F.grows.eventually (he m hm d H),hV] with i hi hv T hT ht
  have hp : 0 < (T.card:ℝ) := (mul_pos hτ (F.frame i).T.positive).trans ht
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  have h := hv x (hT hx)
  exact ⟨x,hx,hi _ h _ (hg _ _ h m).2⟩

end
end Liouville.Tile
