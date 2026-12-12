import Liouville.StrongClosureChart
import Liouville.RigidCover
import Liouville.ClusterPackLinks
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Replicate ClusterPack
open scoped Classical
variable {I : Type} {D : Network ℝ I G} {U : State D P Γ}
  {Pr : Finset ℕ} {k K H Y₀ : ℕ} {R' C B₀ : ℝ}
  {A T : Point → Point → Prop} {x y z : Point}

variable {l u : ℕ} {B₁ B₂ : ℝ}

/-- Two applications of the chain rule give a bed. Intermediate points
with the same prime label cost at most a factor of `2*H+1`. -/
theorem pack (geo : Window U.A.verts Pr R' Y₀)
    (hr₁ : Ready U Pr coord N ρ B₁ R' L l) (hr₂ : Ready U Pr coord N ρ B₂ R' L l)
    (hw₁ : ViaBounds U Pr coord N B₀ B₁ R' L C)
    (hw₂ : ViaBounds U Pr coord N B₁ B₂ R' L (2*C))
    (bound : 4*C ≤ H*R') (size : l*(2*H+1) < k) (small : k ≤ u)
    (room : 2*k*(Pr.card*(2*(2*H)+1)) ≤ u^2) :
    Nonempty (Bed (U.A.verts ×ˢ Pr) (rel U Pr coord N B₀ R' L C)
      (rel U Pr coord N B₂ R' L (2*(2*C))) u) := by
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) geo.positive.le
  have h₁ : C ≤ H*R' := by linarith
  have h₂ : 2*C ≤ H*R' := by linarith
  have h₃ : 2*(2*C) ≤ H*R' := by linarith
  exact Schedule.make_bed (by omega) small small room
    (restricted_closure geo hr₁ h₁ size hw₁) (restricted_closure geo hr₂ h₂ size hw₂)
    (Priming.ball_bound geo h₃)

/-- The identity path witnesses the diagonal, regardless of the coordinates
chosen for the identity element. -/
theorem diag (geo : Window U.A.verts Pr R' Y₀) (hc : 0 ≤ C) (hb : box coord B 1)
    (x : Point) (hx : x ∈ U.A.verts ×ˢ Pr) :
    rel U Pr coord N B R' L C x x := by
  have hp : 0 < x.2 := by
    exact_mod_cast geo.positive.trans_le (geo.band _ (mem_product.mp hx).2).1
  refine ⟨hx,hx,by simpa using hc,1,⟨?_,fun _ _ => hb⟩,
    hp,hp,1,(valid P Γ U.M).one_mem,by simp⟩
  intro i
  exact ⟨Polynomial.C (coord 1 i),by simp,fun _ => by simp⟩

theorem seed (geo : Window U.A.verts Pr R' Y₀)
    (hr : Ready U Pr coord N ρ B R' L l)
    (hw : ViaBounds U Pr coord N B₀ B R' L C)
    (bound : C ≤ H*R') (size : l*(2*H+1) < k)
    (pre : ∀ x y, U.A.incident x y → rel U Pr coord N B₀ R' L C x y) :
    ClusterPack.Closure k U.A.incident (rel U Pr coord N B R' L (2*C)) := by
  intro x y F hF he
  exact restricted_closure geo hr bound size hw x y F hF
    (fun z hz => ⟨pre _ _ (he z hz).1,pre _ _ (he z hz).2⟩)

theorem incident_rel (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U C)
    (net : ∀ i ∈ (both U.A).links, OnWindows coord N B₀ R' L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i)) :
    ∀ x y, U.A.incident x y → rel U Pr coord N B₀ R' L C x y := by
  have h (i : I × Bool) (hi : i ∈ (both U.A).links) :
      rel U Pr coord N B₀ R' L C ((oriented D).src i,(oriented D).p i)
        ((oriented D).dst i,(oriented D).q i) := by
    obtain ⟨hp,hq⟩ := both_primes mem i hi
    obtain ⟨hs,ht⟩ := (both U.A).endpoints i hi
    obtain ⟨hd,he⟩ := oriented_edge hn i hi
    exact ⟨mem_product.mpr ⟨hs,hp⟩,mem_product.mpr ⟨ht,hq⟩,hd,_,net i hi,he⟩
  rintro x y ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact h (i,false) (mem_both.mpr hi)
  exact h (i,true) (mem_both.mpr hi)

theorem seed_net (geo : Window U.A.verts Pr R' Y₀)
    (hr : Ready U Pr coord N ρ B R' L l)
    (hw : ViaBounds U Pr coord N B₀ B R' L C)
    (bound : C ≤ H*R') (size : l*(2*H+1) < k)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U C)
    (net : ∀ i ∈ (both U.A).links, OnWindows coord N B₀ R' L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i)) :
    ClusterPack.Closure k U.A.incident (rel U Pr coord N B R' L (2*C)) :=
  seed geo hr hw bound size (incident_rel mem hn net)
end
end Liouville.Tower.Closure
