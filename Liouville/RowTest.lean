import Liouville.UltraGroups
namespace Liouville
open Filter Windows Topology Residues Finset Subgrid
open scoped RealInnerProductSpace
noncomputable section

namespace Subgrid.LiftSample
variable {b b' ε C τ B : ℝ} (S : LiftSample b ε C (τ/2) B)
attribute [local instance] fi fj

def enlarge (ht : 0 < τ) (hb : |b'-b| ≤ τ/2) (S : LiftSample b ε C (τ/2) B) :
    LiftSample b' ε C τ B := by
  have h : (τ/2)^(S.m+1) ≤ τ^(S.m+1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact { S with
    small := S.small.trans h
    compare := fun j => { S.compare j with budget := (S.compare j).budget.trans h }
    link := by linarith [S.link,abs_sub_abs_le_abs_sub b' b] }

end Subgrid.LiftSample

namespace Windows
variable (W : Windows)

def RowTest (u : W.rows) (y : W.space.H) (v : W.rows) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ w : W.rows, ‖y-W.space.inc w‖ ≤ τ ∧
      ∃ᶠ n in (along : Filter ℕ), Nonempty (LiftSample (W.pair (u-w) v n) ε C τ B)

theorem lift {u v : W.rows} {y : W.space.H} (h : W.RowTest u y v) :
    LiftTest (W.space.inc u) y (W.space.inc v) := by
  obtain ⟨B,hB,tests⟩ := h
  refine ⟨B,hB,fun ε he => ?_⟩
  obtain ⟨C,hC,h⟩ := tests ε he
  refine ⟨C,hC,fun τ ht hu => ?_⟩
  obtain ⟨w,hw,hs⟩ := h (τ/2) (by positivity) (by linarith)
  refine ⟨W.space.inc w,by linarith,?_⟩
  rw [← map_sub,W.space.read]
  have he' := Metric.tendsto_nhds.mp (W.reads (u-w) v) (τ/2) (by positivity)
  obtain ⟨n,⟨S⟩,hn⟩ := (hs.and_eventually he').exists
  rw [dist_comm,Real.dist_eq] at hn
  exact ⟨S.enlarge ht hn.le⟩

end Windows

namespace ScalarData
variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V) (hm : MertensInput)

def GroupTests {x : (D.slices hm).S.H} (hx : x ∈ (D.A hm).G)
    (U : Submodule ℝ (D.slices hm).S.H) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ c : ∀ n, Band D.a (D.W.X n) → Fin K,
    ∀ hc : ∀ i, Tendsto (fun n => groupMass (bin (c n) i)) atTop (𝓝 (Real.log 2/K)),
      ∀ i j, i ≠ j → ∀ y ∈ U, (∀ z ∈ U,
        ⟪D.W.space.inc (D.portion hm hx c hc i) - D.embed hm y,D.embed hm z⟫ = 0) →
        D.W.RowTest (D.portion hm hx c hc i) (D.embed hm y) (D.portion hm hx c hc j)

theorem projected {x : (D.slices hm).S.H} {hx : x ∈ (D.A hm).G}
    {U : Submodule ℝ (D.slices hm).S.H} (h : D.GroupTests hm hx U) :
    (D.A hm).ProjectedGroups x (D.raw hm x) U (D.embed hm) := by
  refine ⟨(D.A hm).v x,(D.A hm).bounded x hx,(D.A hm).norm x hx,fun K hk => ?_⟩
  obtain ⟨c,hc⟩ := partition_band hm D.pos D.grows hk
  obtain ⟨φ,hφ,he⟩ := D.W.sequence (D.portion hm hx c hc)
  refine ⟨c,hc,φ,fun i => D.W.space.inc (D.portion hm hx c hc i),hφ,
    D.portion_sum hm hx c hc,he,?_⟩
  intro i j hij y hy ho
  exact D.W.lift (h K hk c hc i j hij y hy ho)

end ScalarData
end
end Liouville
