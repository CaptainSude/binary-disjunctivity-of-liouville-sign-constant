import Liouville.IntegerModel
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {x T : ℕ}

def Full (x T q : ℕ) := q ≤ x^2 ∧ x < q*T ∧ q*T+T ≤ x^2+1
abbrev Index (x T : ℕ) := {q : ℕ // Full x T q}

instance : Fintype (Index x T) :=
  Fintype.ofInjective (fun j => (⟨j.val,Nat.lt_succ_of_le j.property.1⟩ : Fin (x^2+1)))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

def tile (j : Index x T) := Ico (j.val*T-1) (j.val*T-1+T)

theorem tile_iff (j : Index x T) (i : ℕ) :
    i ∈ tile j ↔ j.val*T ≤ i+1 ∧ i+1 < j.val*T+T := by
  have := j.property.2.1
  rw [tile,mem_Ico]
  omega

theorem tile_div (j : Index x T) {i : ℕ} (hi : i ∈ tile j) : (i+1)/T = j.val := by
  obtain ⟨hl,hu⟩ := (tile_iff j i).mp hi
  have ht : 0 < T := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rwa [Nat.div_lt_iff_lt_mul ht,Nat.succ_mul]
  exact (Nat.le_div_iff_mul_le ht).mpr hl

def layout (hx : 2 ≤ x) (T : ℕ) : Layout x where
  large := hx
  J := Index x T
  block := tile
  inside := by
    intro j i hi
    have h := (tile_iff j i).mp hi
    have := j.property.2
    rw [mem_Ico]
    omega
  disjoint := by
    intro j _ k _ hj
    exact disjoint_left.mpr fun _ h h' => hj (Subtype.ext ((tile_div j h).symm.trans (tile_div k h')))
  last j := j.val*T-1+T-1
  upper := by
    intro j i hi
    have := mem_Ico.mp hi
    omega
  width := T
  span := by
    intro j i hi
    have := mem_Ico.mp hi
    omega

def blocks (hx : 2 ≤ x) (ht : 0 < T) : Blocks (layout hx T) where
  start j := j.val*T-1
  len _ := T
  pos _ := ht
  interval _ := rfl

def Piece (O : OrbitClass) (j : Index x T) : Set Row :=
  {g | ∃ f ∈ O.family, ∀ i < T, g (j.val*T+i) = f i}

theorem glue (hx : 2 ≤ x) (ht : 0 < T) {O : OrbitClass} (hz : 0 ∈ O.family)
    (g : Index x T → Row) (hg : ∀ j, g j ∈ Piece O j) :
    ∃ b, O.onTiles T b ∧ (∀ j, ∀ i ∈ tile j, b (i+1) = g j (i+1)) ∧
      ∀ i ∈ Ico x (x^2), i ∉ (layout hx T).sites → b (i+1) = 0 := by
  classical
  let b : Row := fun t => if h : Full x T (t/T) then g ⟨t/T,h⟩ t else 0
  refine ⟨b,?_,?_,?_⟩
  · intro q
    have eq (i : ℕ) (hi : i < T) : (q*T+i)/T = q := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ ht,Nat.div_eq_of_lt hi,zero_add]
    by_cases h : Full x T q
    · obtain ⟨f,hf,hg'⟩ := hg ⟨q,h⟩
      refine ⟨f,hf,fun i hi => ?_⟩
      simpa [b,eq i hi,h] using hg' i hi
    exact ⟨0,hz,fun i hi => by simp [b,eq i hi,h]⟩
  · intro j i hi
    simp [b,tile_div j hi,j.property]
  intro i _ hi
  unfold b
  split
  · rename_i h
    exfalso
    apply hi
    letI := (layout hx T).fj
    let j : Index x T := ⟨(i+1)/T,h⟩
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,(tile_iff j i).mpr ?_⟩
    have hl := Nat.div_mul_le_self (i+1) T
    have hu := Nat.lt_mul_div_succ (i+1) ht
    rw [Nat.mul_succ,Nat.mul_comm T] at hu
    exact ⟨hl,hu⟩
  rfl

end
end Liouville.Interval
