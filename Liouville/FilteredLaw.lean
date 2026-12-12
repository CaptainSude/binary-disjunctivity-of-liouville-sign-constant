import Liouville.VertexSystem
namespace Liouville.Interval
open Fit Subgrid Finset
noncomputable section

def FilteredLaw (D : Catalog) (d : ℕ) :=
  ∀ c e : ℕ, ∃ (G : Type) (_ : Group G) (S : System (d+1) G) (P : Layers S),
    (D.O c).family ⊆ P.rows ∧ (D.O e).family ⊆ P.rows ∧
    ∃ n : ℕ, FilteredTower (d+1) n (P.power (Vertex d))

theorem FilteredLaw.uniform {D : Catalog} {d : ℕ} (h : FilteredLaw D d) (c e : ℕ) :
    UniformGrid (orbitTests d (D.O c) (D.O e)) := by
  obtain ⟨G,hG,S,P,hc,he,n,ht⟩ := h c e
  exact ht.descent.uniform.mono (P.cover hc he)

theorem FilteredLaw.plain {D : Catalog} {d : ℕ} (h : FilteredLaw D d) : PlainLaw D d := by
  intro c e C δ hc hd
  let η := δ / C^(2^d)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨B,R,hs⟩ := h.uniform c e η he
  refine ⟨B,R,fun Y N _ hy V hv => ?_⟩
  by_cases hy' : 2 ≤ Y
  swap
  · exact ⟨∅,by simp,fun p hp h' => False.elim (hy' (hp.two_le.trans h'))⟩
  rcases plain_extract hv with ⟨A,hA⟩|⟨W,hw,s,habs,heq⟩
  · refine ⟨∅,by simp,fun p _ _ _ t => ?_⟩
    have hz (n : BlockPoint (d+1) N) : segmentProduct V n = 0 :=
      prod_eq_zero (mem_univ A) (by rw [hA]; rfl)
    simp only [boxError,hz,mul_zero,sum_const_zero,abs_zero]
    positivity
  obtain ⟨bad,hb,hg⟩ := hs Y N hy' hy (orbitProduct W) ⟨W,hw,rfl⟩
  refine ⟨bad,hb,fun p hp hpy hm t => ?_⟩
  have hscale : boxError t (segmentProduct (N := N) V) =
      s * boxError t (onBox N (orbitProduct W)) := by
    rw [boxError,boxError,mul_sum]
    exact sum_congr rfl (fun n _ => by rw [heq,mul_left_comm]; rfl)
  rw [hscale,abs_mul]
  apply (mul_le_mul habs (hg p hp hpy hm t) (abs_nonneg _) (by positivity)).trans_eq
  unfold η
  field_simp

end
end Liouville.Interval
