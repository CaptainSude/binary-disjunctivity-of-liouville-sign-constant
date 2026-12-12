import Liouville.RigidCover
import Liouville.StrongClosureChart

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

/-- Undo a product of two dilations at the first endpoint. -/
theorem product_window (hl : 0 < L) (ht : ((s*q:ℕ):ℝ)*t ∈ window x L) :
    |(s:ℝ)*(q*t)-x*L| ≤ L ∧ |(q:ℝ)*(s*t)-x*L| ≤ L := by
  rw [mem_window hl,Nat.cast_mul,mul_comm L x] at ht
  exact ⟨by rwa [← mul_assoc],by rwa [← mul_assoc,mul_comm (q:ℝ)]⟩

/-- The unscaled endpoints are at distance at most the widened radius. -/
theorem across (hr : 0 < p) (hs : p ≤ s) (hu : (r:ℝ) ≤ 2*p) (hl : 0 < L)
    (ht : |(s:ℝ)*(q*t)-x*L| ≤ L) (hd : |(r:ℝ)*x-s*y| ≤ H*p) :
    |(q:ℝ)*(r*t)-y*L| ≤ (2+H)*L := by
  rw [abs_sub_comm] at hd
  have hv := shift_slope hr hs hu hl (by norm_num : (0:ℝ) ≤ 1)
    (u:=y) (v:=x) (t:=(q:ℝ)*t) (by simpa using ht) hd
  simpa [mul_left_comm (q:ℝ) (r:ℝ)] using hv

omit [Group G] in
theorem corner_box (hr : 0 < p) (hs : p ≤ s) (hl : 0 < L) (hb : 0 ≤ b)
    (he : OnWindows coord N b p L (x*L/s) v E)
    (ht : |(s:ℝ)*t-x*L| ≤ (2+H)*L) :
    box coord (enlarged b (2*(2+H)) N) (E t) :=
  he.wide hb hl hr (by positivity : (0:ℝ) ≤ 2*(2+H)) t
    (Or.inl (wide_arg hr hs hl (by positivity) ht))

omit [Group G] in
theorem root_box (hr : 0 < p) (hs : p ≤ s) (hl : 0 < L) (hb : 0 ≤ b)
    (he : OnWindows coord N b p L (x*L/s) v E)
    (ht : |(s:ℝ)*t-x*L| ≤ L) :
    box coord (enlarged b (2*(2+H)) N) (E t) :=
  corner_box hr hs hl hb he (ht.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) H]))

end
end Liouville.Tower.Priming
