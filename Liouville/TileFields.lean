import Liouville.TileFrame

namespace Liouville.Tile.Frame
open Finset Tower Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
    {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
    {b D C B i d : ℕ} {J : Fin b → Fin b → ℤ} {K : ℝ}
    {W : ℕ → ℝ} {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}
    (F : Frame A E W d J a z K B D C i)

def axis (v : Fin F.mesh.V) (x : ℕ) (hx : x ∈ F.mesh.S) :
    Axis F.mesh v x b d K (F.velocity v) where
  a t := (observe W a z i F.T x t).a
  d t := (observe W a z i F.T x t).d
  diff j t := speed_deriv (W i) (F.T.pos x) F.T.Y (a j i (F.T.pos x)) t
  horizontal j := point_horizontal (W := W i) (x := F.T.pos x)
    F.T.positive (F.hor x hx) (z i (F.T.pos x)) (F.velocity v) j
  small l hl j := by
    have hi := (F.pal.mem_pieces.mp hl).1
    exact (F.piece (v := v) hx hl
      (Set.left_mem_Icc.mpr ((grid F.n).positive l hi).le)).2.1 j

def central (hn : ∃ i, J i ≠ 0) (hj : ∀ i j, |(J i j:ℝ)| ≤ K)
    (v : Fin F.mesh.V) (x : ℕ) (hx : x ∈ F.mesh.S) :
    Central F.mesh v x b (d+d) K (F.velocity v) := by
  let h := point_central (W := W i) (x := F.T.pos x) F.T.positive
    (F.hor x hx) (F.ver x hx) J (head (F.pal.code v))
  exact {
    J := J
    nonzero := hn
    bounded := hj
    a := fun t => (observe W a z i F.T x t).a
    d := fun t => (observe W a z i F.T x t).d
    l := offset F.n (observe W a z i F.T x)
    z := fun t => (observe W a z i F.T x t).z
    c := head (F.pal.code v)
    p := Classical.choose h
    degree := (Classical.choose_spec h).1
    formula := fun t _ => (Classical.choose_spec h).2 t
    diff := (F.axis v x hx).diff
    horizontal := fun j => by
      obtain ⟨q,hq,he⟩ := (F.axis v x hx).horizontal j
      exact ⟨q,hq.trans (Nat.le_add_right _ _),he⟩
    normalized := fun l hl t ht => F.piece (v := v) hx hl ht
  }

theorem velocity_bound (_hK : 1 ≤ K) (_hy : 1 ≤ F.T.Y) (v : Fin F.mesh.V) (j : Fin b) :
    |F.velocity v j| ≤ F.T.Y^B+K := by
  obtain ⟨x,hx,l,hl,he⟩ := F.pal.used v
  have hm : l ∈ F.mesh.pieces v x := F.pal.mem_pieces.mpr ⟨hl,he⟩
  let t := (grid F.n).left l
  have ht : |t| ≤ 1/5 := by
    obtain ⟨h₁,h₂⟩ := grid_bounds F.pos hl
    exact abs_le.mpr ⟨by unfold t; linarith only [h₁],((grid F.n).positive l hl).le.trans h₂⟩
  let u := (observe W a z i F.T x t).d j
  have hu : |u| ≤ F.T.Y^B := (F.regular x hx t t ht ht).2.1 j
  have hd : |u - F.velocity v j| ≤ K := (F.axis v x hx).small l hm j
  calc
    _ = |u - (u - F.velocity v j)| := by rw [sub_sub_cancel]
    _ ≤ |u| + |u - F.velocity v j| := abs_sub _ _
    _ ≤ _ := add_le_add hu hd

end
end Liouville.Tile.Frame
