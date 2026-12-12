import Liouville.TowerStageLaws
import Liouville.RigidCornerBounds
import Liouville.TowerRates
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
variable {h z e b T c : ℕ} {ξ : ℝ} {Z : Priming.Layer Γ h z}

structure Screen (F : Bounds X Pr coord N Y J l H ρ p L) (B : ℕ) where
  h : ℕ
  z : ℕ
  e : ℕ
  b : ℕ
  Z : Priming.Layer Γ h z
  bad : ℝ → Finset ℕ
  bound : ∀ x, (bad x).card ≤ B
  tests : Priming.Tests Z (fun x => L*x) L e b Pr D bad
  clean : X.A.links ⊆ (Priming.clean D bad).links
  prime : ∀ r ∈ Pr, Nat.Prime r
  positive : 0 < L
  nonneg : 0 ≤ F.b (cutoff J+3)
  project : Priming.Projection Z coord
  atlas : Atlas X coord N
  degree : N ≤ e
  chart : Priming.CornerChart coord (enlarged (F.b (cutoff J+3)) (2*(2+H)) N) b

theorem terminal (S : F.Screen B) (hsize : l*(2*H+1) < k)
    (R : Parameters Pr.card J d k H a B u n) :
    Nonempty ((F.schedule hsize R).Terminal k k k (Pr.card*(2*(2*H)+1))) := by
  let i := cutoff J
  have hp := widthAt_pos F.geo.positive i
  have he : 48*widthAt p i ≤ H*p := F.space
  have hlo : p/10 ≤ widthAt p i := by
    simpa [widthAt] using widthAt_mono F.geo.positive (Nat.zero_le i)
  have hcorner := Priming.cornerBounds_oriented F.geo S.positive S.nonneg
    (show 2*(2*(2*widthAt p i)) ≤ H*p by linarith only [hp,he]) S.project S.atlas
    S.degree S.chart F.mem (F.narrow.mono (by linarith only [hlo,hp]))
    (F.mono (Nat.zero_le _)) F.net
  exact Priming.terminal (F.schedule hsize R) S.tests (fun j hj => (F.mem _ hj).2)
    S.clean S.prime R.safe S.bound F.geo hp.le (by linarith only [hp,he])
    (fun _ _ h => h) (F.ready i (by unfold i; omega))
    (F.ready (i+1) (by unfold i; omega)) (F.ready (i+2) (by unfold i; omega))
    ((F.chain i (by unfold i; omega)).shrink (by change _ ≤ 8*widthAt p i; linarith))
    ((F.chain (i+1) (by unfold i; omega)).shrink (by change _ ≤ 8*widthAt p i; linarith))
    ((F.chain (i+2) (by unfold i; omega)).shrink (by change _ ≤ 8*widthAt p i; linarith))
    hcorner hsize (by have := R.clique; omega) R.room

include hsize R in
theorem plan (S : F.Screen B) (hd : 0 < d) (hs : 2*K ≤ d*τ^2)
    (ht : Rates K τ d k T c a ξ β) : Nonempty (Plan X Pr Y J β τ K) :=
  ⟨d,k,2*H+1,k,k,Pr.card*(2*(2*H)+1),a,u,n,u,F.schedule hsize R,F.laws hsize R,
    F.first hsize,⟨k,k,F.terminal S hsize R⟩,hd,ht.ap,R.up,ht.allowance,hs,ht.frequent,
    R.primes,R.threshold,R.root_room,R.cut_room,R.relative,R.clique,R.rows,R.pairs⟩
end Bounds
end
end Liouville.Tower.Closure
