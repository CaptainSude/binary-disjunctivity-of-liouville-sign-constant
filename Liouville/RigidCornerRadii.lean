import Liouville.RigidCornerCompact
import Liouville.StrongClosurePackBounds
namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

open Closure
variable {x y t v : ℝ} {s q : ℕ} {E F U : ℝ → G} {a e f : Point}

/-- All coordinate radii can be chosen before selecting the network, state,
width, time scale or anchor. -/
theorem Growth.step (hg : Growth coord) (N H : ℕ) (b : ℝ) :
    ∃ c : ℝ, b ≤ c ∧ ViaChart coord (enlarged b (2*(2+H)) N) c ∧
      AroundChart coord (enlarged b (2*(2+H)) N) (enlarged b (2*(2*(2+H)+H)) N) c := by
  let u := enlarged b (2*(2+H)) N
  let v := enlarged b (2*(2*(2+H)+H)) N
  obtain ⟨M,hm⟩ := hg.via u
  obtain ⟨L,hl⟩ := hg.around u v
  exact ⟨max b (max M L),le_max_left _ _,
    hm _ ((le_max_left _ _).trans (le_max_right _ _)),
    hl _ ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Growth.ladder (hg : Growth coord) (N J H : ℕ) (b₀ : ℝ) :
    Nonempty (Ladder coord N J H b₀) := by
  obtain ⟨u,hu,_,hi⟩ := hg (enlarged b₀ 6 N)
  choose f h₁ h₂ h₃ using hg.step N H
  let b := fun i : ℕ => Nat.rec (motive:=fun _ => ℝ) (max u ‖coord 1‖) (fun _ x => f x) i
  have h : Monotone b := monotone_nat_of_le_succ (fun i => h₁ (b i))
  have hv : ‖coord 1‖ ≤ b 0 := le_max_right _ _
  have hw : u ≤ b 0 := le_max_left _ _
  exact ⟨⟨b,h,(norm_nonneg _).trans hv,hu.trans hw,fun g he => enlarge (hi g he) hw,
    box_norm hv,fun i _ => h₂ (b i),fun i _ => h₃ (b i)⟩⟩

end
end Liouville.Tower.Priming
