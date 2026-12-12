import Liouville.TileFrame
import Liouville.TileSites
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}
variable {J : Fin b → Fin b → ℤ} {K H : ℝ}
variable {d m : ℕ} {R : ℕ → ℕ} {W : ℕ → ℝ}
  {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}
  {L : Fin b → Coeff.Field I} {Z : Coeff.Field I}


structure Run (A : M.Sequence I) (E : ℕ → Finset I) (W : ℕ → ℝ)
    (d : ℕ) (J : Fin b → Fin b → ℤ) (a : Fin b → Coeff.Field ℝ) (z : Coeff.Field ℝ) where
  ψ : ℕ → ℕ
  grows : Tendsto ψ atTop atTop
  K : ℝ
  B : ℕ
  D : ℕ
  C : ℕ
  pos : 0 < D
  large : 1 ≤ K
  bound : ∀ i j, |(J i j:ℝ)| ≤ K
  frame : ∀ i, Frame A E W d J a z K B D C (ψ i)

namespace Run
variable (F : Run A E W d J a z)

def mesh := fun i => (F.frame i).mesh

theorem height : Tendsto (fun i => (F.mesh i).Y) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [(A.grows.comp F.grows).eventually (eventually_ge_atTop (2*x))] with i hi
  change 2*x ≤ A.Y (F.ψ i) at hi
  change x ≤ (F.frame i).T.Y
  linarith only [hi,(F.frame i).fits.2.2.2.1]

theorem thin : Tendsto (fun i => (F.mesh i).mesh) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => ?_) (fun i => (F.frame i).small)
    (tendsto_const_nhds.div_atTop F.height)
  change 0 ≤ (2:ℝ)/5/(F.frame i).n
  positivity

theorem paint : Coeff.Paint A E F.ψ F.mesh := by
  refine ⟨F.height,F.thin,F.B,b+1,F.D,F.C,F.pos,?_⟩
  filter_upwards with i
  let f := F.frame i
  exact ⟨f.fits.2.2.1,f.pal.fine f.model F.C f.pos f.fine,
    f.pal.active f.model F.C f.pos,f.pal.compatible f.model F.C f.pos,
    f.pal.graph f.model F.C f.pos,f.pal.colored f.model F.C f.pos f.connect,
    f.fits.1,f.fits.2.1,f.pal.labels f.model F.C f.pos f.fits,
    fun v _ => f.pal.overlap f.model F.C f.pos v⟩

theorem supplied (hm : Coeff.Many A E δ) (ht : Spectrum.PrimeTwists) :
    Graph.Supplied F.mesh := (F.paint.massive hm F.grows).supplied ht
end Run
end
end Liouville.Tile
