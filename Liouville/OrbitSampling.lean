import Liouville.GridNormalization
namespace Liouville.Interval
open Fit Subgrid Finset
noncomputable section
variable {d : ℕ}

def orbitProduct (W : Vertex d → Row) (n : Fin (d+1) → ℕ) :=
  ∏ A, W A (linearIndex A n)

def Sampling (D : Catalog) (d : ℕ) :=
  ∀ c e : ℕ, ∀ η : ℝ, 0 < η →
    ∃ B R : ℕ, ∀ Y N : ℕ, 2 ≤ Y → R*Y^2 ≤ N →
      ∀ W : Vertex d → Row, (∀ A, W A ∈ (D.O c).family ∨ W A ∈ (D.O e).family) →
      ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint (d+1) p,
        |gridMean N p (digitRow t) (orbitProduct W) - boxMean N (orbitProduct W)| ≤ η

theorem product_unit {O P : OrbitClass} {W : Vertex d → Row}
    (h : ∀ A, W A ∈ O.family ∨ W A ∈ P.family) (n : Fin (d+1) → ℕ) :
    |orbitProduct W n| ≤ 1 := by
  unfold orbitProduct
  rw [Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun A _ =>
    (h A).elim (fun ha => O.bounded _ ha _) (fun ha => P.bounded _ ha _))

theorem plain_extract {O P : OrbitClass} {V : Vertex d → Row} {C : ℝ}
    (h : ∀ A, plain O C (V A) ∨ plain P C (V A)) :
    (∃ A, V A = 0) ∨
    ∃ W : Vertex d → Row, (∀ A, W A ∈ O.family ∨ W A ∈ P.family) ∧
    ∃ s : ℝ, |s| ≤ C^(2^d) ∧ ∀ H : ℕ, ∀ n : BlockPoint (d+1) H,
      segmentProduct V n = s * orbitProduct W (fun i => (n i).val) := by
  by_cases hv : ∃ A, V A = 0
  · exact Or.inl hv
  right
  have hw (A : Vertex d) : ∃ w, (w ∈ O.family ∨ w ∈ P.family) ∧
      ∃ s : ℝ, |s| ≤ C ∧ ∀ m, V A m = s * w m := by
    rcases h A with (h0|⟨w,hw,hs⟩)|(h0|⟨w,hw,hs⟩)
    · exact False.elim (hv ⟨A,h0⟩)
    · exact ⟨w,Or.inl hw,hs⟩
    · exact False.elim (hv ⟨A,h0⟩)
    exact ⟨w,Or.inr hw,hs⟩
  choose W hW s hs he using hw
  refine ⟨W,hW,∏ A, s A,?_,fun H n => ?_⟩
  · rw [Finset.abs_prod]
    apply (prod_le_prod (fun _ _ => abs_nonneg _) (fun A _ => hs A)).trans_eq
    simp [Vertex]
  rw [segmentProduct,orbitProduct,← prod_mul_distrib]
  exact prod_congr rfl (fun A _ => he A _)

theorem Sampling.plain {D : Catalog} (h : Sampling D d) : PlainLaw D d := by
  intro c e C δ hc hd
  let η := δ / (2*C^(2^d))
  have he : 0 < η := by unfold η; positivity
  obtain ⟨B,R,hs⟩ := h c e η he
  obtain ⟨L,hL⟩ := exists_nat_gt (8*((d+1:ℕ):ℝ)*2^(d+1)/η)
  have hl : 8*((d+1:ℕ):ℝ)*2^(d+1) ≤ η*L := by
    rw [mul_comm η]
    exact ((div_lt_iff₀ he).mp hL).le
  refine ⟨B,R+L+1,?_⟩
  intro Y N hy hn V hv
  by_cases hy' : 2 ≤ Y
  swap
  · exact ⟨∅,by simp,fun p hp h' => False.elim (hy' (hp.two_le.trans h'))⟩
  rcases plain_extract hv with ⟨A,hA⟩|⟨W,hw,s,habs,heq⟩
  · refine ⟨∅,by simp,fun p _ _ _ t => ?_⟩
    have hz (n : BlockPoint (d+1) N) : segmentProduct V n = 0 :=
      prod_eq_zero (mem_univ A) (by rw [hA]; rfl)
    simp only [boxError,hz,mul_zero,sum_const_zero,abs_zero]
    positivity
  obtain ⟨bad,hb,hg⟩ := hs Y N hy'
    ((Nat.mul_le_mul_right _ (by omega : R ≤ R+L+1)).trans hn) W hw
  refine ⟨bad,hb,fun p hp hpy hm t => ?_⟩
  have hq : (L+1)*p ≤ N := by
    apply le_trans _ hn
    exact Nat.mul_le_mul (by omega) (hpy.trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ hy))
  have hlen := (Nat.le_mul_of_pos_left p (Nat.succ_pos L)).trans hq
  have hbound := hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((Nat.le_succ L).trans ((Nat.le_div_iff_mul_le hp.pos).mpr hq))) he.le)
  have hnorm := normalized_grid t hp.pos hlen he hbound (orbitProduct W)
    (product_unit hw) (hg p hp hpy hm t)
  have hscale : boxError t (segmentProduct (N := N) V) =
      s * boxError t (fun n : BlockPoint (d+1) N => orbitProduct W (fun i => (n i).val)) := by
    rw [boxError,boxError,mul_sum]
    exact sum_congr rfl (fun n _ => by rw [heq,mul_left_comm])
  rw [hscale,abs_mul]
  apply (mul_le_mul habs hnorm (abs_nonneg _) (by positivity)).trans_eq
  unfold η
  field_simp

end
end Liouville.Interval
