import Liouville.FiberGeometry
namespace Liouville.Subgrid
open Interval
noncomputable section

theorem Geometry.stage {k n : ℕ} {U : Set (BoxTest k)} (h : Geometry k n U) :
    Stage k n U := by
  induction n generalizing U with
  | zero => simpa only [Stage,Geometry] using h
  | succ n ih =>
    rw [Geometry] at h
    rw [Stage]
    refine ⟨h.1,fun η ε hη he => ?_⟩
    obtain ⟨B,D,m,L,C,V,hm,hl,hc,hs,hv,hF⟩ := h.2 η hη
    let A := allowance k D L*(scale k D)^(k*D)
    let Z := C*Fintype.card (Index k D)*A*(k*D:ℕ)
    obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (Z/ε))
    have hj : 0 < (J:ℝ) := (le_max_left _ _).trans_lt hJ
    have hcost : C*(Fintype.card (Index k D)*(A*((1/(J:ℝ))*(k*D:ℕ)))) ≤ ε := by
      have hz := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hJ)
      apply le_of_mul_le_mul_right _ hj
      convert hz.le using 1
      · unfold Z
        field_simp
      · ring
    refine ⟨B,D,m,J,L,V,hm,hl,ih hv,fun N hn F hf => ?_⟩
    obtain ⟨haar,coeff,hχ,hg⟩ := hF N hn F hf
    refine ⟨haar,coeff,hχ,fun i hi => ?_⟩
    obtain ⟨a,v,hv',heq⟩ := hi
    exact fiber_freeze hs hm hn (by exact_mod_cast hj) hc hv' (hg i a v hv' heq) hcost

end
end Liouville.Subgrid

namespace Liouville.Interval
open Fit Subgrid Finset
noncomputable section

def orbitTests (d : ℕ) (O P : OrbitClass) : Set (BoxTest (d+1)) :=
  {F | ∃ W : Vertex d → Row, (∀ A, W A ∈ O.family ∨ W A ∈ P.family) ∧ F = orbitProduct W}

def GeometryLaw (D : Catalog) (d : ℕ) :=
  ∀ c e : ℕ, ∃ n : ℕ, Geometry (d+1) n (orbitTests d (D.O c) (D.O e))

theorem GeometryLaw.plain {D : Catalog} {d : ℕ} (h : GeometryLaw D d) : PlainLaw D d := by
  intro c e C δ hc hd
  obtain ⟨n,hn⟩ := h c e
  let η := δ / C^(2^d)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨B,R,hs⟩ := hn.stage.uniform η he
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
