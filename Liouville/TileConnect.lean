import Liouville.TileRun
import Liouville.TileAdjoint
import Liouville.TileUniform
import Liouville.TileProfileGrowth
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


theorem Regular.mono {F : ℝ → Jet b} (hf : Regular H F) (hh : H ≤ K) : Regular K F := by
  intro t s ht hs
  obtain ⟨ha,hd,h₁,h₂,h₃⟩ := hf t s ht hs
  have hi := mul_le_mul_of_nonneg_right hh (abs_nonneg (t-s))
  exact ⟨fun j => (ha j).trans hh,fun j => (hd j).trans hh,
    fun j => (h₁ j).trans hi,fun j => (h₂ j).trans hi,h₃.trans hi⟩

theorem connect {T : Block} {F : ℕ → ℝ → Jet b}
    (hn : 0 < n) (h : T.Links J m H F) (hh : H ≤ K)
    (hu : ∀ x ∈ T.S, Uniform J K n (F x)) {f : Models (b+1) D}
    (hf : ∀ (X Y : Jet b) (v w : Key (b+1)), Related J m K X Y →
      Mark J K X v → Mark J K Y w → matchBoth f C v w) :
    T.Connect (grid n) (fun x => shade J n (F x)) f C := by
  have hcell {i : ℕ} {t : ℝ} (hi : i ∈ (grid n).ids)
      (ht : t ∈ Set.Icc ((grid n).left i) ((grid n).right i)) : |t| ≤ 1/5 := by
    have hb := grid_bounds hn hi
    exact abs_le.mpr ⟨by linarith only [hb.1,ht.1],ht.2.trans hb.2⟩
  intro k hk e he i hi j hj t ht s hs ha
  obtain ⟨hx,hy⟩ := T.endpoints _ hk _ he
  exact hf _ _ _ _ ((h k hk e he t s (hcell hi ht) (hcell hj hs) ha).mono hh)
    ⟨_,hu _ hx i hi t ht⟩ ⟨_,hu _ hy j hj s hs⟩

theorem sequence_blocks (ha : Aligned A) (hm : Coeff.Many A E δ)
    (pnt : Residues.Cyclic.PrimeAsymptotics) :
    ∃ T : ℕ → Block, (∀ᶠ i in atTop, Fits A E i (T i)) ∧
      Tendsto (fun i => (T i).Y) atTop atTop := by
  have h := blocks ha hm pnt
  obtain ⟨_,T,_⟩ := h.exists
  letI : Nonempty Block := ⟨T⟩
  obtain ⟨U,hu⟩ := Coeff.select_eventually h
  refine ⟨U,hu,tendsto_atTop.2 fun x => ?_⟩
  filter_upwards [hu,A.grows.eventually (eventually_ge_atTop (2*x))] with i hi hx
  linarith only [hx,hi.2.2.2.1]
end
end Liouville.Tile
