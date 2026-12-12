import Liouville.MaskedClip
import Liouville.ConstraintCut
import Liouville.ScalarOperators
namespace Liouville.ScalarData
open Filter Topology Residues Windows Metric
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V) (hm : MertensInput)

def ClosedClips : Prop := ∀ y, ∃ w ∈ D.B, D.v w = fun n t => unitClip (D.v y n t)

def K := closure ((D.slices hm).S.inc '' D.B)

theorem seed_mem : (D.slices hm).S.inc D.seed ∈ D.K hm :=
  subset_closure ⟨D.seed,D.member,rfl⟩

theorem convex_K (hc : Convex ℝ D.B) : Convex ℝ (D.K hm) :=
  (hc.linear_image (D.slices hm).S.inc).closure

theorem clipped_distance (hc : D.ClosedClips) (j : ℕ) {x : V} (hx : x ∈ D.B) (y : V) :
    infDist ((D.slices hm).S.inc y) (D.K hm) ≤
      ‖(D.A hm).R j ((D.slices hm).S.inc x) - (D.A hm).J j ((D.slices hm).S.inc y)‖ := by
  obtain ⟨w,hw,he⟩ := hc y
  have hw' : (D.slices hm).S.inc w ∈ D.K hm := subset_closure ⟨w,hw,rfl⟩
  apply (infDist_le_dist_of_mem hw').trans
  rw [dist_comm,dist_eq_norm,← (D.A hm).iso hm j,map_sub]
  have hj (z : V) : (D.A hm).J j ((D.slices hm).S.inc z) = D.W.space.inc (D.J hm j z) :=
    ((D.slices hm).operators hm).jread j z
  have hr : (D.A hm).R j ((D.slices hm).S.inc x) = D.W.space.inc (D.R j x) :=
    ((D.slices hm).operators hm).rread j x
  rw [hj,hj,hr,← map_sub D.W.space.inc,← map_sub D.W.space.inc]
  apply D.W.norm_mono
  intro n t
  change |D.W.mask D.a (j+1) (D.v w) n t - D.W.mask D.a (j+1) (D.v y) n t| ≤ _
  rw [he]
  exact D.W.clipped_mask D.a j (D.v x) (D.v y) (D.bounded x hx) n t

theorem distance_bound (hc : D.ClosedClips) (j : ℕ) (x : (D.slices hm).S.H)
    (hx : x ∈ D.K hm) (y : (D.slices hm).S.H) :
    infDist y (D.K hm) ≤ ‖(D.A hm).R j x - (D.A hm).J j y‖ := by
  refine (D.slices hm).S.dense.induction_on y
    (isClosed_le (continuous_infDist_pt (D.K hm))
      (continuous_const.sub ((D.A hm).J j).continuous).norm) ?_
  intro z
  refine closure_minimal (s := (D.slices hm).S.inc '' D.B)
    (t := {u | infDist ((D.slices hm).S.inc z) (D.K hm) ≤
      ‖(D.A hm).R j u - (D.A hm).J j ((D.slices hm).S.inc z)‖}) ?_
    (isClosed_le continuous_const (((D.A hm).R j).continuous.sub continuous_const).norm) hx
  rintro _ ⟨w,hw,rfl⟩
  exact D.clipped_distance hm hc j hw z

def cuts (hb : Convex ℝ D.B) (hc : D.ClosedClips) :
    ConstraintCut (D.K hm) (D.A hm).J (D.A hm).R :=
  constraintCut ⟨_,D.seed_mem hm⟩ isClosed_closure (D.convex_K hm hb)
    _ _ ((D.A hm).iso hm) (D.distance_bound hm hc)

end
end Liouville.ScalarData
