import Liouville.SegmentLaw
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {k K H N p d : ℕ}

abbrev BlockPoint (k H : ℕ) := Fin k → Fin H

def joinPoint (b : BlockPoint k K) (n : BlockPoint k H) (i : Fin k) :=
  (n i).val + (b i).val*H

theorem joined_sum (hh : 0 < H) (hn : N ≤ K*H) (F : (Fin k → ℕ) → ℝ) :
    ∑ x : BlockPoint k N, F (fun i => (x i).val) =
    ∑ b : BlockPoint k K, ∑ n : BlockPoint k H,
      if ∀ i, joinPoint b n i < N then F (joinPoint b n) else 0 := by
  let e : BlockPoint k N → BlockPoint k K × BlockPoint k H := fun x =>
    (fun i => ⟨(x i).val/H,(Nat.div_lt_iff_lt_mul hh).mpr ((x i).isLt.trans_le hn)⟩,
      fun i => ⟨(x i).val%H,Nat.mod_lt _ hh⟩)
  have he (x : BlockPoint k N) (i : Fin k) : joinPoint (e x).1 (e x).2 i = (x i).val := by
    simp only [joinPoint,e,mul_comm _ H,Nat.mod_add_div]
  rw [← Fintype.sum_prod_type (fun bn : BlockPoint k K × BlockPoint k H =>
    if ∀ i, joinPoint bn.1 bn.2 i < N then F (joinPoint bn.1 bn.2) else 0),← sum_filter]
  apply sum_bij (fun x _ => e x)
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,fun i => by rw [he]; exact (x i).isLt⟩
  · intro x _ y _ h
    funext i
    exact Fin.ext (by rw [← he x,← he y,h])
  · intro bn hb
    let x : BlockPoint k N := fun i => ⟨_,(mem_filter.mp hb).2 i⟩
    refine ⟨x,mem_univ _,Prod.ext ?_ ?_⟩
    · funext i
      apply Fin.ext
      simp only [e,x,joinPoint,Nat.add_mul_div_right _ _ hh,Nat.div_eq_of_lt (bn.2 i).isLt,zero_add]
    funext i
    apply Fin.ext
    simp only [e,x,joinPoint,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (bn.2 i).isLt]
  exact fun x _ => congrArg F (funext (he x)).symm

theorem translate_grid (hp : 0 < p) (t : BlockPoint k p) (b : BlockPoint k K) (H : ℕ) :
    ∃ u : BlockPoint k p, ∀ n : BlockPoint k H,
      (∀ i, joinPoint b n i % p = (t i).val) ↔ ∀ i, (n i).val % p = (u i).val := by
  choose u hu using fun i => CellFrame.grid_digit hp (Nat.coprime_one_right p)
    (((b i).val:ℤ)*H - (t i).val) (0 : Fin 1)
  refine ⟨u,fun n => forall_congr' fun i => ?_⟩
  rw [← hu i]
  have he : joinPoint b n i % p = (t i).val ↔ (t i).val ≡ joinPoint b n i [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (t i).isLt,eq_comm]
  rw [he,Nat.modEq_iff_dvd]
  simp only [expandCoord,anchor,Fin.val_zero,Nat.cast_one,Int.ediv_one,one_mul,
    joinPoint,Nat.cast_add,Nat.cast_mul]
  convert Iff.rfl using 2; ring

def linearIndex (A : Vertex d) (x : Fin (d+1) → ℕ) := x 0 + ∑ i ∈ A, x i.succ

def localProduct (N : ℕ) (V : Vertex d → Row) (b : BlockPoint (d+1) K)
    (n : BlockPoint (d+1) H) :=
  if ∀ i, joinPoint b n i < N then ∏ A, V A (linearIndex A (joinPoint b n)) else 0

theorem block_sum (hh : 0 < H) (hn : N ≤ K*H) (hp : 0 < p)
    (t : BlockPoint (d+1) p) (V : Vertex d → Row) :
    ∃ u : BlockPoint (d+1) K → BlockPoint (d+1) p,
      boxError t (segmentProduct (N := N) V) =
      ∑ b, boxError (u b) (localProduct (H := H) N V b) := by
  choose u hu using fun b : BlockPoint (d+1) K => translate_grid hp t b H
  let F := fun x : Fin (d+1) → ℕ =>
    ((if ∀ i, x i % p = (t i).val then (p:ℝ)^(d+1) else 0)-1) * ∏ A, V A (linearIndex A x)
  refine ⟨u,(joined_sum hh hn F).trans ?_⟩
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro n _
  unfold localProduct F
  rw [if_congr (hu b n) rfl rfl,mul_ite,mul_zero]

end
end Liouville.Interval
