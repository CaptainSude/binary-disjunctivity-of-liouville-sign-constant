import Liouville.LineWeight
namespace Liouville.Interval
open Fit Finset Residues Filter
noncomputable section
variable {x W r H J : ℕ} {D : Catalog} {c e u : ℕ} {f g : Row} {τ : ℝ}

theorem line_pieces {I : Type} {p : I → ℕ} (hp : ∀ i, 0 < p i)
    (hx : 2 ≤ x) (hr : 0 < r) (hh : 0 < H) (hw : r*H ≤ W)
    (hj : 0 < J) (ht : 0 ≤ τ)
    (hm : ∀ F ∈ (D.O c).family, ∀ G ∈ (D.O e).family, F*G ∈ (D.O u).family)
    (hf : (D.O c).onTiles W f) (hg : (D.O e).onTiles H g) :
    Nonempty (ReturnPieces D 0 u u 3 τ H 1 J p
      (fun l => lineDiff hx W r f g (p l))) := by
  let b := (Fintype.equivFin (LineIndex x W r H)).symm
  choose t he using fun i => line_identity (W := W) hx hr hh (hp i) f g
  refine ⟨{
    count := Fintype.card (LineIndex x W r H)
    size := fun _ => H
    cover := fun _ => by rw [mul_one]; exact Nat.le_mul_of_pos_right _ hj
    rows := fun k => linePiece f g (b k)
    segment := fun k _ => Or.inl (chunk_segment (b k).1 hr hh hm hf hg _)
    weight := fun k => lineWeight hx (b k)
    total := ?_
    residue := fun k i => t i (b k)
    remainder := ?_ }⟩
  · apply le_trans _ (line_weight hx hr hh hw)
    exact le_of_eq (Fintype.sum_equiv b _ _ (fun _ => rfl))
  intro i
  rw [he i,← Equiv.sum_comp b (fun j : LineIndex x W r H => lineWeight hx j *
    boxError (t i j) (segmentProduct (N := H) (linePiece f g j))),sub_self,abs_zero]
  positivity

def CubePieces (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c : ℕ, ∃ (J : ℕ) (B : ReturnSampler d), 0 < J ∧
    ∀ᶠ x : ℕ in atTop, ∀ hx : 2 ≤ x,
      let W := returnWidth a b i x
      let p := bandPrimes (radius a x)
      ∀ f, (D.O c).onTiles W f →
      ∀ r, 1 ≤ r → r < stopAt a i x →
        Nonempty (ReturnPieces B.D d B.c B.e B.L ((tolerance i/12)^(2^d)) W r J p
          (fun l => cubeDiff hx W d r f (p l)))

theorem CubePieces.pieces {d : ℕ} {a b : ℝ} (h : CubePieces D d a b)
    (prod : D.Products) (geom : AmbientLaw D 0) : PieceLaw D d a b := by
  intro i c e
  obtain ⟨u,hu⟩ := prod c e
  obtain ⟨J,B,hJ,hc⟩ := h i c
  refine ⟨J,⟨D,u,u,3,by norm_num,geom⟩,B,hJ,?_⟩
  filter_upwards [hc] with x hx
  intro h2 W p f g hf hg r hr ht
  have hw : r*positiveLen b x ≤ W := by
    rw [show W = _ from stop_width a b i x]
    apply Nat.mul_le_mul ht.le
    exact Nat.le_mul_of_pos_right _ (pow_pos (len_pos _ _) _)
  exact ⟨line_pieces (p := p) (fun l => (logBand_mem.mp l.property).1.pos)
    h2 hr (len_pos _ _) hw hJ (by have := tolerance_pos i; positivity) hu hf hg,
    hx h2 f hf r hr ht⟩

end
end Liouville.Interval
