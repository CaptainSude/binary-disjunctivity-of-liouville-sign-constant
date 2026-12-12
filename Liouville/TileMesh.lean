import Liouville.TilePalette
import Liouville.TileUniformGrid
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}
variable {T : Block} {key : ℕ → ℕ → Key b}
namespace Palette
variable (p : Palette T (grid n) key) (hn : 0 < n) (f : Models b D) (C : ℕ)


def pairs := (univ : Finset (Fin p.V × Fin p.V)).filter
  fun e => matchBoth f C (p.code e.1) (p.code e.2)

include hn in
theorem capacity (x : ℕ) :
    (∑ v, ∑ i ∈ p.pieces v x, (grid n).width i) ≤ 1 := by
  apply (p.disjoint x).trans
  apply le_trans ((grid n).capacity Subset.rfl (by norm_num : (-1:ℝ)/5 ≤ 1/5)
    (fun _ hi => (grid_bounds hn hi).1) (fun _ hi => (grid_bounds hn hi).2))
  norm_num

def raw (hn : 0 < n) (overlap : Fin p.V × Fin p.V → ℝ) : Mesh where
  V := p.V
  S := T.S
  Y := T.Y
  positive := T.positive
  size := T.size
  occupied v x := ∑ i ∈ p.pieces v x, (grid n).width i
  nonneg _ _ _ := sum_nonneg fun i hi =>
    sub_nonneg.mpr ((grid n).positive i (p.mem_pieces.mp hi).1).le
  disjoint x _ := p.capacity hn x
  pairs := p.pairs f C
  symmetric e he := by
    have h := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,h.2,h.1⟩
  overlap := overlap
  cells _ := grid n
  pieces := p.pieces
  valid _ _ _ := filter_subset _ _
  localize _ _ _ i hi := by
    have hm := (p.mem_pieces.mp hi).1
    have ht := grid_bounds hn hm
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2,(grid n).positive _ hm]⟩
  length _ _ _ := rfl
  mesh := 2/5/n
  fine _ _ _ _ _ := (grid_width hn _).le

def build (hn : 0 < n) (overlap : Fin p.V × Fin p.V → ℝ) :
    Graph (p.raw f C hn overlap) where
  P := T.p
  positive := T.posP
  band := T.Q
  populated := T.populated
  dyadic := T.dyadic
  pos := T.pos
  loc := T.loc
  apart := T.apart
  edges := T.edges
  endpoints := T.endpoints
  aligned := T.aligned

def mesh (hn : 0 < n) := p.raw f C hn (p.build f C hn 0).avg

def graph (hn : 0 < n) : Graph (p.mesh f C hn) :=
  p.build f C hn (p.build f C hn 0).avg

theorem overlap (hn : 0 < n) (v : Fin p.V × Fin p.V) :
    (p.mesh f C hn).overlap v = (p.graph f C hn).avg v := rfl

theorem active (hn : 0 < n) : Graph.Active (p.mesh f C hn) := by
  intro v
  obtain ⟨x,hx,i,hi,he⟩ := p.used v
  exact ⟨x,hx,i,p.mem_pieces.mpr ⟨hi,he⟩⟩

theorem compatible (hn : 0 < n) : CompatibleColors (p.mesh f C hn) b D C := by
  refine ⟨p.code,fun k v => f k (p.code v),p.inj,?_⟩
  intro e he
  change e ∈ p.pairs f C at he
  exact (mem_filter.mp he).2.1
end Palette
end
end Liouville.Tile
