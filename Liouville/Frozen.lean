import Liouville.SiteMean
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section

structure RemoteSource (k : ℕ) (X : ℕ → ℕ) (W : ℕ) (η budget : ℝ) where
  hw : 0 < W
  base : ℕ → ℕ
  stable : StableWindows base
  sub : ℕ → ℕ
  grows : Tendsto sub atTop atTop
  window : ∀ n, X n = base (sub n)
  d : Honest base
  maximal : Honest.value stable d = Honest.best stable
  ε : ℝ
  pos : 0 < ε
  small : η < Honest.allowance stable maximal pos
  half : η < 1/2
  predictor : RemoteBias stable
  continuity : ContinuousAt predictor.F η
  slack : ℝ
  cost : k * ε + slack ≤ budget
  slack_pos : 0 < slack
 
structure Frozen {k : ℕ} (_w : Fin k → Bit) (X _P : ℕ → ℕ) (W : ℕ) (η budget : ℝ)
    extends RemoteSource k X W η budget where
  G : ℕ → ℕ → ℝ
  unit : ∀ n j, G n j ∈ Set.Icc (0:ℝ) 1

namespace Frozen
variable {k W : ℕ} {w : Fin k → Bit} {X P : ℕ → ℕ} {η budget γ : ℝ}
    (F : Frozen w X P W η budget)

def A (n : ℕ) := F.predictor.A (F.sub n)
def tape (n : ℕ) := F.d.tape (F.sub n)

def sample (n : ℕ) :=
  sampleOf (le_max_left 2 (X n)) F.hw (le_max_left W (P (X n))) w (F.A n) (F.G n)
    (F.tape n) (F.predictor.unit _) (F.unit n)

def site (n : ℕ) (r : Fin (F.sample n).size) : Fin k → ℕ :=
  drawSite (max W (P (X n))) (pick (max 2 (X n)) (max W (P (X n))) r)

def margins : MarginData w X F.sample η budget where
  base := F.base
  stable := F.stable
  sub := F.sub
  grows := F.grows
  window := F.window
  d := F.d
  maximal := F.maximal
  ε := F.ε
  pos := F.pos
  small := F.small
  half := F.half
  predictor := F.predictor
  continuity := F.continuity
  site := F.site
  bias n r i := by
    change matchProb (w i) (F.A n (F.site n r i)) = _
    simp [matchProb,A]
  label _ _ _ := rfl
  slack := F.slack
  cost := F.cost
  slack_pos := F.slack_pos

theorem law (hx : Tendsto X atTop atTop) (hg : GoodPath w γ P) :
    ∀ᶠ n in atTop, SampleLaw (X n) (P (X n)) W (F.sample n) (F.site n) := by
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    (hg.grows.comp hx).eventually (eventually_ge_atTop W)] with n hn hm
  have h : SampleLaw (max 2 (X n)) (max W (P (X n))) W (F.sample n) (F.site n) :=
    sample_law (le_max_left 2 (X n)) F.hw (le_max_left W (P (X n))) w (F.A n) (F.G n)
      (F.tape n) (F.predictor.unit _) (F.unit n)
  rwa [max_eq_right hn,max_eq_right (show W ≤ P (X n) from hm)] at h

structure Projection (D : TileScale k W γ) (n : ℕ) where
  N : ℕ
  nz : NeZero N
  upper : N ≤ D.C*(D.B*P (X n))
  tiles : ∀ j, @TileCube k (D.B*P (X n)) (P (X n)) N nz
    (onTile (F.A n) (X n) (D.B*P (X n)) j)
    (onTile (F.G n) (X n) (D.B*P (X n)) j) D.δ
  orthogonal : balanced (X n) (D.B*P (X n)) (F.A n) (F.G n)

theorem data {D : TileScale k W γ} {ε : ℝ} (hx : Tendsto X atTop atTop)
    (hg : GoodPath w ε P) (h : ∀ᶠ n in atTop, Nonempty (F.Projection D n)) :
    ∀ᶠ n in atTop, Nonempty (TileData w D (X n) (P (X n)) (F.sample n) (F.margins.site n)
      (F.margins.predictor.A (F.margins.sub n))) := by
  filter_upwards [F.law hx hg,h] with n hl hn
  obtain ⟨Q⟩ := hn
  exact ⟨⟨hl,F.G n,fun _ _ => rfl,F.unit n,Q.N,Q.nz,Q.upper,Q.tiles⟩⟩

end Frozen
end
end Liouville.Residues.Cyclic
