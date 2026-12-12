import Liouville.TowerRadii
import Liouville.StrongClosurePackMono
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

def source (j : ℕ) := rel X Pr coord N (F.b (indexAt J j)) p L (widthAt p (indexAt J j))
def cover (j : ℕ) :=
  rel X Pr coord N (F.b (indexAt J j+2)) p L (2*(2*widthAt p (indexAt J j)))
def last := rel X Pr coord N (F.b (cutoff J)) p L (widthAt p (cutoff J))

include hsize R in
theorem packed (j : ℕ) :
    Nonempty (Bed (X.A.verts ×ˢ Pr) (F.source j) (F.cover j) (levelSize J u n j)) := by
  have hi := index_le J j
  have hp := widthAt_pos F.geo.positive (indexAt J j)
  have hw := widthAt_mono F.geo.positive hi
  have hr : k ≤ u := by have := R.clique; omega
  have hu : u ≤ levelSize J u n j := Parameters.lower_of_pos R.np j
  exact pack F.geo (F.ready _ (show indexAt J j < cutoff J+3 by omega))
    (F.ready _ (show indexAt J j+1 < cutoff J+3 by omega))
    ((F.chain _ (by omega)).shrink (by linarith))
    ((F.chain _ (by omega)).shrink (by linarith))
    (by linarith [F.space]) hsize (hr.trans hu) (R.room.trans (Nat.pow_le_pow_left hu 2))

theorem covered {j : ℕ} (_hj : j ≤ 2*J) (x y : Point) :
    F.cover j x y → rel X Pr coord N (F.b (indexAt J j+2)) p L
      (widthAt p (indexAt J j+2)) x y := by
  apply rel_mono le_rfl
  rw [widthAt_succ _ (indexAt J j+1),widthAt_succ]
  linarith only [widthAt_pos F.geo.positive (indexAt J j)]

def schedule (hsize : l*(2*H+1) < k)
    (R : Parameters Pr.card J d k H a B u n) : Schedule X Pr J u n u where
  θ := levelSize J u n
  R := F.source
  S := F.cover
  Z := F.last
  beds j := Classical.choice (F.packed hsize R j)
  positive := R.np
  decrease := R.decrease
  lower := R.lower
  weak j _ _ _ := rel_mono (F.mono (index_le J j)) (widthAt_mono F.geo.positive (index_le J j))
  pass := by
    intro j hj x y h
    have ht : indexAt J j+2 ≤ cutoff J := by rw [index_eq (by omega)]; unfold cutoff; omega
    exact rel_mono (F.mono ht) (widthAt_mono F.geo.positive ht) (F.covered hj x y h)
  ordered := F.order

include hsize in
theorem first : ClusterPack.Closure k X.A.incident (F.source 0) := by
  have hp := widthAt_pos F.geo.positive (cutoff J)
  have hw : p/10 ≤ widthAt p (cutoff J) := by
    simpa [widthAt] using widthAt_mono F.geo.positive (Nat.zero_le (cutoff J))
  have hc := seed_net F.geo (F.ready 0 (by omega))
    ((F.chain 0 (by omega)).shrink (show p/10 ≤ 8*widthAt p (cutoff J) by linarith))
    (by linarith [F.space]) hsize F.mem F.narrow F.net
  intro x y Z hz h
  unfold source
  rw [index_eq (by omega)]
  exact rel_mono le_rfl (by norm_num [widthAt]; linarith [F.geo.positive]) (hc x y Z hz h)
end Bounds
end
end Liouville.Tower.Closure
