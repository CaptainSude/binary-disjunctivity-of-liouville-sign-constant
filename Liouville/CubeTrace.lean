import Liouville.LinePieces
namespace Liouville.Interval
open Fit Finset Residues
open scoped Classical
noncomputable section
variable {x W r p d : ℕ} (j : Index x W)

def tileProduct (f : Row) (c : Box d W) :=
  ∏ A, f (first j+(atV c A).val+1)

def restrictedSum (d r : ℕ) (f : Row) :=
  ∑ c : Box d W with onGrid j r c, tileProduct j f c

theorem restricted_sum (d : ℕ) (hr : 0 < r) (f : Row) :
    restrictedSum j d r f = ∑ b : Box d (size j r), ∏ A, subrow j r f (atV b A) := by
  symm
  apply sum_bij (fun b _ => embedCube j hr b)
  · exact fun b _ => mem_filter.mpr ⟨mem_univ _,embed_onGrid j hr b⟩
  · exact fun _ _ _ _ h => embed_injective j hr h
  · intro c hc
    obtain ⟨b,hb⟩ := embed_surjective j hr c (mem_filter.mp hc).2
    exact ⟨b,mem_univ _,hb⟩
  intro b _
  simp only [tileProduct,embed_site,subrow]

theorem grid_power (hd : 0 < d) (hr : 0 < r) (f : Row) :
    gridNorm d j r f ^ (2^d) = restrictedSum j d r f / cubeCount d (size j r) := by
  rw [gridNorm,gauge_power hd,restricted_sum j d hr]
  rfl

def returnFrame (d : ℕ) (hr : 0 < r) : CellFrame d W r :=
  ⟨first j,⟨0,hr⟩,fun _ => ⟨0,hr⟩⟩

theorem frame_on (hr : 0 < r) (c : Box d W) :
    (returnFrame j d hr).matchesCell c ↔ onGrid j r c := by
  simp only [CellFrame.matchesCell,returnFrame,origin,one_mul,Nat.cast_zero,← Int.dvd_iff_emod_eq_zero,
    Int.natCast_dvd_natCast,onGrid]

def returnRows (d : ℕ) (hr : 0 < r) (f : Row) :=
  (returnFrame j d hr).rows (fun _ => f)

theorem return_segments {O : OrbitClass} {f : Row} (hr : 0 < r)
    (hf : O.onTiles W f) (hw : 0 < W) (A : Vertex d) :
    segments O 1 (returnRows j d hr f A) := by
  have he : f = fun t => 1 * liftDiv 1 f t := by simp [liftDiv]
  unfold returnRows CellFrame.rows
  rw [he]
  exact gate_segments hf hw abs_one.le _ _ hr one_pos (one_dvd _) (by simp)

end
end Liouville.Interval
