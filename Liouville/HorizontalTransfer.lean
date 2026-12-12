import Liouville.CentralObstruction
namespace Liouville.Collision
open Polynomial
noncomputable section

def IntegralPoly (P : ℝ[X]) := ∀ z : ℤ, ∃ k : ℤ, P.eval (z:ℝ) = k

def Horizontal (P : ℝ[X]) (I : Set ℝ) (d : ℕ) (H : ℝ) :=
  ∃ U V : ℝ[X], U.natDegree ≤ d ∧ V.natDegree ≤ d ∧ P = U + V ∧
    IntegralPoly V ∧ ∀ t ∈ I, |U.eval t| ≤ H

theorem clear_constant {P V : ℝ[X]} {d q : ℕ} {I : Set ℝ} {H c : ℝ}
    (hp : P.natDegree ≤ d) (hv : V.natDegree ≤ d) (hi : IntegralPoly (C (q:ℝ)*V))
    (hb : ∀ t ∈ I, |(P-V).eval t - c| ≤ H) :
    Horizontal (C (q:ℝ)*P) I d (q*H+1) := by
  let k : ℤ := ⌊(q:ℝ)*c⌋
  refine ⟨C (q:ℝ)*(P-V)-C (k:ℝ),C (q:ℝ)*V+C (k:ℝ),?_,?_,by ring,?_,?_⟩
  · apply (natDegree_sub_le _ _).trans
    apply max_le _ (by simp)
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_sub_le _ _).trans (max_le hp hv)
  · apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by simpa using hv)) (by simp)
  · intro z
    obtain ⟨u,hu⟩ := hi z
    exact ⟨u+k,by rw [eval_add,hu,eval_C,Int.cast_add]⟩
  intro t ht
  rw [eval_sub,eval_mul,eval_C,eval_C]
  have ha : |(q:ℝ)*c-k| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one ((q:ℝ)*c)]
  have he := mul_le_mul_of_nonneg_left (hb t ht) (Nat.cast_nonneg (α := ℝ) q)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q),← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at he
  apply le_trans _ (add_le_add he ha)
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (by congr 1; ring)

def Pullback (P : ℝ[X]) (I : Set ℝ) (f : ℝ → ℝ) (d q : ℕ) (R E : ℝ) :=
  ∃ (V : ℝ[X]) (c : ℝ), P.natDegree ≤ d ∧ V.natDegree ≤ d ∧
    IntegralPoly (C (q:ℝ)*V) ∧ ∀ t ∈ I, ∃ s : ℝ, |s| ≤ R ∧
      |(P-V).eval t - c - f s| ≤ E

theorem Pullback.transfer {P : ℝ[X]} {I : Set ℝ} {d q : ℕ} {f : ℝ → ℝ} {R E B : ℝ}
    (h : Pullback P I f d q R E) (hr : 1 ≤ R)
    (hb : ∀ t u : ℝ, |t| ≤ R → |u| ≤ R → |f t-f u| ≤ B*|t-u|) :
    Horizontal (C (q:ℝ)*P) I d (q*(E+|B| * R)+1) := by
  obtain ⟨V,c,hp,hv,hi,he⟩ := h
  apply clear_constant (c := c+f 0) hp hv hi
  intro t ht
  obtain ⟨s,hs,hu⟩ := he t ht
  have ha := hb s 0 hs (by rw [abs_zero]; linarith)
  rw [sub_zero] at ha
  have hl := ha.trans (mul_le_mul (le_abs_self B) hs (abs_nonneg _) (abs_nonneg _))
  apply le_trans _ (add_le_add hu hl)
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (by congr 1; ring)

end
end Liouville.Collision
