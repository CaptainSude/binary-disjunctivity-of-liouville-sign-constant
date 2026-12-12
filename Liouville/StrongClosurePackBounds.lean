import Liouville.StrongClosurePackEdges
import Liouville.TowerRadii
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
variable {J l : ℕ} {B₁ : ℝ}

open Liouville.Collision (cost)

theorem cost_mono (h : B₀ ≤ B₁) (hr : 0 ≤ R') (N : ℕ) :
    cost 1 R' N B₀ ≤ cost 1 R' N B₁ := by
  induction N generalizing B₀ B₁ with
  | zero => exact h
  | succ n ih =>
    rw [Collision.cost,Collision.cost]
    exact add_le_add h (mul_le_mul_of_nonneg_left (ih (by linarith)) (by positivity))

theorem limit_mono (h : B₀ ≤ B₁) (hr : 0 < ρ) (N : ℕ) :
    limit N B₀ ρ ≤ limit N B₁ ρ := by
  unfold limit
  apply max_le_max le_rfl
  apply max_le_max le_rfl
  apply div_le_div_of_nonneg_right _ hr.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (cost_mono h (by positivity) _) (by norm_num)

theorem Threshold.shrink (ht : Threshold d B₁ ρ l) (hb : B₀ ≤ B₁) :
    Threshold d B₀ ρ l :=
  fun J f hj hf => ht J f hj (fun a ha i => (hf a ha i).trans hb)

theorem ready_of_top (geo : Window U.A.verts Pr R' Y₀)
    (a : Atlas U coord N) (inj : Function.Injective coord)
    (disc : Discrete Γ coord B₁ ρ) (hr : 0 < ρ) (hb : 0 ≤ B₀)
    (hle : B₀ ≤ B₁) (large : limit N B₁ ρ ≤ R') (long : R'^10 ≤ L)
    (number : Threshold d B₁ ρ l) (primes : ∀ q ∈ Pr, Nat.Prime q) :
    Ready U Pr coord N ρ B₀ R' L l := by
  intro F hs hc
  refine ⟨a.sys,inj,?_,hr,hb,U.pos,(limit_mono hle hr N).trans large,long,
    number.shrink hle,hc,fun q hq => primes q (hs hq),
    fun q hq => (geo.band q (hs hq)).2⟩
  exact fun x y z hx hy => disc x y z
    (fun i => (hx i).trans hle) (fun i => (hy i).trans hle)

/-- Pointwise chart bounds for a finite sequence of enlargements. These
bounds are independent of the network, the scale, and the lattice index. -/
structure Ladder (coord : G → Fin d → ℝ) (N J H : ℕ) (B₀ : ℝ) where
  b : ℕ → ℝ
  mono : Monotone b
  nonneg : 0 ≤ b 0
  start : enlarged B₀ 6 N ≤ b 0
  inv : ∀ g, box coord (enlarged B₀ 6 N) g → box coord (b 0) g⁻¹
  unit : box coord (b 0) 1
  via : ∀ i < cutoff J+3,
    ViaChart coord (enlarged (b i) (2*(2+H)) N) (b (i+1))
  around : ∀ i < cutoff J,
    AroundChart coord (enlarged (b i) (2*(2+H)) N)
      (enlarged (b i) (2*(2*(2+H)+H)) N) (b (i+1))

namespace Ladder
variable (F : Ladder coord N J H B₀)

def top := F.b (cutoff J+3)

def bounds (geo : Window U.A.verts Pr R' Y₀)
    (a : Atlas U coord N) (inj : Function.Injective coord)
    (disc : Discrete Γ coord F.top ρ) (hr : 0 < ρ) (hb : 0 ≤ B₀)
    (large : limit N F.top ρ ≤ R') (long : R'^10 ≤ L)
    (number : Threshold d F.top ρ l) (primes : ∀ q ∈ Pr, Nat.Prime q)
    (space : 48*widthAt R' (cutoff J) ≤ H*R') (hn : Narrow U (R'/10))
    (order : Ordered U.A) (distinct : Priming.InjectiveEdges D)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (net : ∀ i ∈ D.edges, ∀ t : ℝ, |D.q i*t/L - D.src i| ≤ 1 →
      box coord B₀ (D.left i t)) :
    Bounds U Pr coord N Y₀ J l H ρ R' L := by
  have hl := (pow_pos geo.positive 10).trans_le long
  have hm := original_windows geo a hl hb mem hn net F.start F.inv
  have hwidth := widthAt_pos geo.positive (cutoff J)
  have hbound : R'/10 ≤ widthAt R' (cutoff J) := by
    simpa [widthAt] using widthAt_mono geo.positive (Nat.zero_le (cutoff J))
  have pos (i : ℕ) : 0 ≤ F.b i := F.nonneg.trans (F.mono (Nat.zero_le _))
  refine ⟨F.b,F.mono,geo,space,hn,order,distinct,mem,hm,F.unit,?_,?_,?_⟩
  · intro i hi
    exact ready_of_top geo a inj disc hr (pos (i+1)) (F.mono hi) large long number primes
  · intro i hi
    exact viaBounds geo hl (pos i) (by linarith) a (F.via i hi)
  intro i hi
  apply aroundBounds geo mem (hn.mono (by linarith)) hl (pos i) (by linarith) _ a (F.around i hi)
  exact fun j hj => (hm j hj).mono (F.mono (Nat.zero_le _))
end Ladder
end
end Liouville.Tower.Closure
