import Liouville.CoeffCentral
import Liouville.CoeffLogLaws
import Liouville.CoeffLogs
import Liouville.CoeffRescale
import Liouville.CoeffWindow
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}


theorem Chart.coupled (C : Chart M) (D : Rescaled A)
    (X : Logs M (ends A D.E) D.path) (L : Logs M D.E D.left) (F : Logs M D.E D.right) :
    Coupled A D.E D.R M.N M.N.factorial C.J X.x L.x F.x X.z L.z F.z := by
  obtain ⟨hx,hz⟩ := F.fixed D.right_mem
  obtain ⟨hu,hv⟩ := log_laws C D X L F
  refine ⟨⟨Nat.factorial_pos _,X.hx,F.hx,hx,?_,hu⟩,X.hz,F.hz,hz,?_,hv⟩
  · intro u
    apply window A D.many (L.hx u) D.width_bounds
    filter_upwards [D.net,L.hor] with i hi hh e he t ht
    rw [hh e he t u,M.project.horizontal]
    exact hi _ he _ ht _
  intro v
  apply window A D.many (L.hz v) D.width_bounds
  filter_upwards [D.net,L.ver] with i hi hh e he t ht
  rw [hh e he t v,M.project.vertical]
  exact hi _ he _ ht _

/-- Data obtained after a lift and two successive right corrections.
The corrected horizontal path is X.x - r and the vertical path is
vertical C.J X.x r X.z - s. Both right edge corrections are constant.
All estimates hold simultaneously on a graph of positive density. -/
structure Normalized (A : M.Sequence I) (C : Chart M) where
  D : Rescaled A
  X : Logs M (ends A D.E) D.path
  L : Logs M D.E D.left
  F : Logs M D.E D.right
  U : ℕ → Finset I
  δ : ℝ
  many : Many A U δ
  sub : ∀ᶠ i in atTop, U i ⊆ D.E i
  b : ℕ
  c : ℕ
  r : Fin M.h → Field ℝ
  s : Fin M.z → Field ℝ
  horizontal : Reduced A U D.R M.N b X.x r L.x F.x
  central : Reduced A U D.R (M.N+M.N) c (vertical C.J X.x r X.z) s
    (centralError A C.J (X.x-r) L.x (adjusted A F.x r) L.z)
    (transported A C.J r F.x F.z)

theorem normalize (pnt : PrimeAsymptotics) (hp : LinearInput)
    (A : M.Sequence I) (C : Chart M) : Nonempty (Normalized A C) := by
  obtain ⟨_,_,_,h⟩ := A.local_tower pnt hp.expansion
  obtain ⟨D,_⟩ := rescale h
  obtain ⟨X⟩ := logs M D.paths
  obtain ⟨L⟩ := logs M D.errors
  obtain ⟨F⟩ := logs M (V:=D.E) (f:=D.right)
    (D.right_mem.mono fun _ hi e he => (hi e he).1)
  obtain ⟨U,δ,b,c,r,s,hm,hs,hr,ht⟩ :=
    (C.coupled D X L F).remove pnt hp D.many D.large C.pos C.rat
  exact ⟨⟨D,X,L,F,U,δ,hm,hs,b,c,r,s,hr,ht⟩⟩
end
end Liouville.Coeff
