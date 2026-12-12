import Liouville.BoxBlocks
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {d K H N : ℕ}

def crossing (K H : ℕ) (A : Vertex d) (t : ℕ) :=
  univ.filter fun b : BlockPoint (d+1) K =>
    vertexIndex A b * H < t ∧ t ≤ vertexIndex A b * H + (d+1)*H

theorem crossing_count (hh : 0 < H) (A : Vertex d) (t : ℕ) :
    (crossing K H A t).card ≤ (d+2)*K^d := by
  let S := crossing K H A t
  have high (b : S) : t/H ≤ vertexIndex A b.val + (d+1) := by
    have hb := (mem_filter.mp b.property).2.2
    rw [← add_mul] at hb
    exact (Nat.div_le_div_right (c := H) hb).trans_eq (Nat.mul_div_cancel _ hh)
  have low (b : S) : vertexIndex A b.val ≤ t/H :=
    (Nat.le_div_iff_mul_le hh).mpr (mem_filter.mp b.property).2.1.le
  let e : S → Fin (d+2) × BlockPoint d K := fun b =>
    (⟨t/H - vertexIndex A b.val,by have := high b; omega⟩,fun i => b.val i.succ)
  have he : Function.Injective e := by
    intro b c h
    have hd := (Prod.mk.inj h).2
    have hx := congrArg Fin.val (Prod.mk.inj h).1
    change t/H - vertexIndex A b.val = t/H - vertexIndex A c.val at hx
    have h' : vertexIndex A b.val = vertexIndex A c.val := by
      have := low b
      have := low c
      omega
    have hs (i : Fin d) : b.val i.succ = c.val i.succ := congrFun hd i
    unfold vertexIndex at h'
    simp_rw [hs] at h'
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext (Nat.add_right_cancel h')
    | succ i => exact hs i
  simpa [S,BlockPoint,Fintype.card_fun] using Fintype.card_le_of_injective e he

def outerBlocks (d K : ℕ) :=
  univ.biUnion fun i : Fin (d+1) =>
    univ.filter fun b : BlockPoint (d+1) K => (b i).val = K-1

theorem outer_count (d K : ℕ) : (outerBlocks d K).card ≤ (d+1)*K^d := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => K^d) ?_).trans_eq
  · simp
  intro i _
  let S := univ.filter fun b : BlockPoint (d+1) K => (b i).val = K-1
  let e : S → BlockPoint d K := fun b j => b.val (i.succAbove j)
  have he : Function.Injective e := by
    intro b c h
    apply Subtype.ext
    funext l
    exact Fin.succAboveCases (α := fun l => b.val l = c.val l) i
      (Fin.ext ((mem_filter.mp b.property).2.trans (mem_filter.mp c.property).2.symm))
      (fun j => congrFun h j) l
  simpa only [Fintype.card_coe,BlockPoint,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective e he

theorem outer_clear {b : BlockPoint (d+1) K} (hb : b ∉ outerBlocks d K)
    (hn : (K-1)*H ≤ N) (n : BlockPoint (d+1) H) (i : Fin (d+1)) :
    joinPoint b n i < N := by
  have h : (b i).val ≠ K-1 := fun he =>
    hb (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have he := Nat.mul_le_mul_right H (show (b i).val+1 ≤ K-1 by omega)
  unfold joinPoint
  rw [add_mul,one_mul] at he
  omega

theorem index_join (A : Vertex d) (b : BlockPoint (d+1) K) (n : BlockPoint (d+1) H) :
    linearIndex A (joinPoint b n) = vertexIndex A b * H + vertexIndex A n := by
  unfold linearIndex joinPoint vertexIndex
  rw [sum_add_distrib,← sum_mul,add_mul]
  omega

theorem index_bound (A : Vertex d) (n : BlockPoint (d+1) H) :
    vertexIndex A n ≤ (d+1)*H := by
  have h : (∑ i ∈ A, (n i.succ).val) ≤ d*H := by
    apply (sum_le_sum (g := fun _ => H) (fun i _ => (n i.succ).isLt.le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ A)
  rw [vertexIndex,add_mul,one_mul]
  omega

theorem cut_stable {A : Vertex d} {b : BlockPoint (d+1) K} {t : ℕ}
    (hb : b ∉ crossing K H A t) (n : BlockPoint (d+1) H) :
    linearIndex A (joinPoint b n) < t ↔ vertexIndex A b * H < t := by
  rw [index_join]
  constructor
  · omega
  intro ht
  by_contra he
  exact hb (mem_filter.mpr ⟨mem_univ _,ht,(le_of_not_gt he).trans (Nat.add_le_add_left (index_bound A n) _)⟩)

end
end Liouville.Interval
