import Liouville.TowerStages
namespace Liouville.Tower.Closure
open Finset Replicate ClusterPack
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {p L ρ K β τ : ℝ} {J Y k l H N w d u n a B : ℕ}
  {coord : G → Fin w → ℝ}
namespace Bounds
variable (F : Bounds X Pr coord N Y J l H ρ p L)
  (hsize : l*(2*H+1) < k)
  (R : Parameters Pr.card J d k H a B u n)

def advance (j : ℕ) (hj : j ≤ 2*J) :
    Step X Pr coord N ρ p L H l (F.cover j) (F.source (j+1)) := by
  let i := indexAt J j
  have hi : i+4 ≤ cutoff J := by
    unfold i
    rw [index_eq (by omega)]
    unfold cutoff
    omega
  have he : indexAt J (j+1) = i+4 := by
    unfold i
    rw [index_eq (by omega),index_eq (by omega)]
    omega
  have hp := widthAt_pos F.geo.positive (i+2)
  have hs := widthAt_mono F.geo.positive (show i+2 ≤ cutoff J by omega)
  refine ⟨widthAt p (i+2),F.b (i+2),F.b (i+3),F.b (i+4),?_,?_,?_,?_,
    F.ready (i+2) (by omega),F.ready (i+3) (by omega),F.covered hj,?_⟩
  · apply F.narrow.mono
    simpa [widthAt] using widthAt_mono F.geo.positive (Nat.zero_le (i+2))
  · linarith only [F.space,hp,hs]
  · exact (F.around _ (by omega)).shrink (by linarith only [hp,hs])
  · exact (F.chain _ (by omega)).shrink (by linarith only [hp,hs])
  intro x y
  unfold source
  rw [he]
  apply rel_mono le_rfl
  rw [widthAt_succ _ (i+3),widthAt_succ _ (i+2)]
  linarith only [hp]

include F in
theorem unique : SrcUnique X.A ∧ Replicate.Unique X.A := by
  have sep : Priming.Separated X.A.verts id :=
    fun x hx y hy h => le_of_not_gt (fun he => h (F.geo.separated x hx y hy he))
  constructor
  · intro i hi j hj hs h
    obtain ⟨hp,hq⟩ := h
    refine F.distinct _ (X.A.esub hi) _ (X.A.esub hj) hs ?_ hp hq
    apply Priming.identify (t:=D.p j * D.src j) sep (X.A.endpoints _ hi).2
      (X.A.endpoints _ hj).2 F.geo.positive (F.geo.band _ (F.mem j hj).2).1
    · change |(D.q j:ℝ)*D.dst i-D.p j*D.src j| ≤ p/10
      rw [abs_sub_comm,← hp,← hq,← hs]
      exact F.narrow i hi
    rw [abs_sub_comm]
    exact F.narrow j hj
  intro i hi j hj hd h
  obtain ⟨hp,hq⟩ := h
  refine F.distinct _ (X.A.esub hi) _ (X.A.esub hj) ?_ hd hp hq
  apply Priming.identify (t:=D.q j * D.dst j) sep (X.A.endpoints _ hi).1
    (X.A.endpoints _ hj).1 F.geo.positive (F.geo.band _ (F.mem j hj).1).1 _ (F.narrow j hj)
  rw [← hp,← hq,← hd]
  exact F.narrow i hi

def laws (hsize : l*(2*H+1) < k) (R : Parameters Pr.card J d k H a B u n) :
    (F.schedule hsize R).Laws (2*H+1) k := by
  refine Closure.laws _ F.geo F.unique.1 F.unique.2 F.mem ?_ hsize (F.advance (k:=k))
  intro j hj x hx
  apply diag F.geo _ _ x hx
  · linarith only [widthAt_pos F.geo.positive (indexAt J j)]
  exact fun i => (F.unit i).trans (F.mono (Nat.zero_le _))
end Bounds
end
end Liouville.Tower.Closure
