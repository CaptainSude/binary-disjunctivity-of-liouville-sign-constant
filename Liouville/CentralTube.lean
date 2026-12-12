import Liouville.CentralTrack
namespace Liouville.Collision
open Finset Polynomial
noncomputable section

variable {A : Mesh} {v : Fin A.V} {x b n : ℕ} {K : ℝ} {w : Fin b → ℝ}

theorem cell_box (hx : x ∈ A.S) (hf : A.mesh ≤ 1) (i : ℕ) (hi : i ∈ A.pieces v x)
    (t : ℝ) (ht : t ∈ Set.Icc ((A.cells x).left i) ((A.cells x).right i)) : |t| ≤ 2 := by
  have hl := abs_le.mp (A.localize v x hx i hi)
  have hw := A.fine v x hx i hi
  unfold Cells.width at hw
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

def centerCost (b : ℕ) (K : ℝ) := 1+b*(1*K)

theorem Central.tube (D : Central A v x b n K w) (hx : x ∈ A.S) (hf : A.mesh ≤ 1)
    {T η : ℝ} {u : Fin b → ℝ} (ht : 0 < T) (he : residual b K ≤ η*T)
    (hu : form D.J w = T • u) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ i ∈ A.pieces v x,
      ∀ t ∈ Set.Icc ((A.cells x).left i) ((A.cells x).right i),
        (∀ j, |(D.a t+liftZ (D.l i)) j| ≤ K) ∧
        |u ⬝ᵥ (D.a t+liftZ (D.l i))-P.eval (coord A.Y t)| ≤ η := by
  refine ⟨C T⁻¹ * D.p,natDegree_mul_le.trans (by simpa using D.degree),?_⟩
  intro i hi t h
  obtain ⟨ha,hd,hc⟩ := D.normalized i hi t h
  have hr := (central_residual D.bounded ha hd hc).trans he
  rw [hu,smul_dotProduct,smul_eq_mul,← D.formula t (cell_box hx hf i hi t h)] at hr
  refine ⟨ha,?_⟩
  rw [eval_mul,eval_C,abs_sub_comm]
  apply le_of_mul_le_mul_right _ ht
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht]
  apply le_trans _ hr
  exact le_of_eq (by congr 1; field_simp)

theorem Central.large (D : Central A v x b n K w) (hx : x ∈ A.S) (hf : A.mesh ≤ 1)
    {T ε r : ℝ} {u : Fin b → ℝ} {N : ℕ} (hK : 0 ≤ K) (hN : 2 ≤ N)
    (he : 0 < ε) (he' : ε ≤ 1) (hn : b*((1/(N:ℝ))*K) ≤ ε/2)
    (ho : 24*ε < A.occupied v x) (hctl : A.Controlled v x n r 2)
    (ht : 0 < T) (hT : residual b K ≤ ε/(2*(N:ℝ)^b)*T)
    (hu : form D.J w = T • u) (hv : ∀ j, |u j| ≤ 1) (hj : ∃ j, |u j| = 1) :
    Slow w ((N:ℝ)^b+1) (max 1 (2*(b*(((N:ℝ)^b+1)*uniformCost r 2 K n)+
      (N:ℝ)^b*(2*uniformCost r 2 (centerCost b K) n)))) := by
  obtain ⟨P,hp,hb⟩ := D.tube hx hf ht hT hu
  have hpos : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh : ε/(2*(N:ℝ)^b) ≤ 1 := by
    have := one_le_pow₀ hpos (n := b)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have ha (i) (hi : i ∈ A.pieces v x) :
      |P.eval (coord A.Y ((A.cells x).left i))| ≤ centerCost b K := by
    obtain ⟨hm,hq⟩ := hb i hi _ ⟨le_rfl,((A.cells x).positive i (A.valid v x hx hi)).le⟩
    rw [abs_sub_comm] at hq
    unfold centerCost
    have hl := pair_bound hv hm
    linarith only [hl,hq,hh,abs_sub_abs_le_abs_sub (P.eval (coord A.Y ((A.cells x).left i)))
      (u ⬝ᵥ (D.a ((A.cells x).left i)+liftZ (D.l i)))]
  have hbound := hctl P _ (by unfold centerCost; positivity) hp ha
  rw [A.length v x hx] at ho
  exact tube_slow (B := fun t => P.eval (coord A.Y t)) (l := D.l) (A.valid v x hx)
    (A.localize v x hx) (cell_box hx hf) hN he he' hn ho (fun _ _ ht hs => D.linear hx hK hctl ht hs) hv hj
    (fun t s ht hs => (hbound t s ht hs).2) hb

end
end Liouville.Collision
