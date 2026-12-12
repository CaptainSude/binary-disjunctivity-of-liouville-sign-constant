import Liouville.BlockCuts
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {d K H N : ℕ} {O P : OrbitClass} {C : ℝ} {V : Row}

def plain (O : OrbitClass) (C : ℝ) (V : Row) :=
  V = 0 ∨ ∃ a ∈ O.family, ∃ c : ℝ, |c| ≤ C ∧ ∀ m, V m = c * a m

theorem segments_plain (hv : segments O C V) (A : Vertex d) (K : ℕ) (hh : 0 < H) :
    ∃ S : Finset (BlockPoint (d+1) K), S.card ≤ 3*(d+2)*K^d ∧
      ∀ b ∉ S, ∃ W : Row, plain O C W ∧ ∀ n : BlockPoint (d+1) H,
        V (linearIndex A (joinPoint b n)) = W (vertexIndex A n) := by
  classical
  rcases hv with rfl|⟨l,m,e,hl,a,ha,v,hv,c,hc,he⟩
  · exact ⟨∅,by simp,fun _ _ => ⟨0,Or.inl rfl,fun _ => rfl⟩⟩
  let S := crossing K H A l ∪ crossing K H A m ∪ crossing K H A e
  have hs : S.card ≤ 3*(d+2)*K^d := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (crossing_count hh A l) (crossing_count hh A m))) (crossing_count hh A e)).trans
    exact le_of_eq (by ring)
  refine ⟨S,hs,fun b hb => ?_⟩
  simp only [S,mem_union,not_or] at hb
  let t := vertexIndex A b * H
  have hh' (n : BlockPoint (d+1) H) : V (linearIndex A (joinPoint b n)) =
      if l ≤ t ∧ t < e then c * (if t < m then a (t+vertexIndex A n-l)
        else v (t+vertexIndex A n-m)) else 0 := by
    have hu : l ≤ linearIndex A (joinPoint b n) ↔ l ≤ t :=
      le_iff_le_iff_lt_iff_lt.mpr (cut_stable hb.1.1 n)
    rw [he]
    simp only [hu,cut_stable hb.2 n,cut_stable hb.1.2 n]
    simp only [index_join,t]
  by_cases hx : l ≤ t ∧ t < e
  · by_cases ht : t < m
    · refine ⟨fun j => c * a (t-l+j),Or.inr ⟨_,O.progression a ha (t-l) 1 one_pos,
        c,hc,fun j => by simp⟩,fun n => ?_⟩
      rw [hh',if_pos hx,if_pos ht,show t+vertexIndex A n-l = t-l+vertexIndex A n by omega]
    refine ⟨fun j => c * v (t-m+j),Or.inr ⟨_,O.progression v hv (t-m) 1 one_pos,
      c,hc,fun j => by simp⟩,fun n => ?_⟩
    rw [hh',if_pos hx,if_neg ht,show t+vertexIndex A n-m = t-m+vertexIndex A n by omega]
  exact ⟨0,Or.inl rfl,fun n => by rw [hh',if_neg hx]; rfl⟩

def boundaryCost (d : ℕ) := d+1 + 2^d*(3*(d+2))

theorem plain_blocks {U : Vertex d → Row}
    (hu : ∀ A, segments O C (U A) ∨ segments P C (U A))
    (hh : 0 < H) (hn : (K-1)*H ≤ N) :
    ∃ S : Finset (BlockPoint (d+1) K), S.card ≤ boundaryCost d * K^d ∧
      ∀ b ∉ S, ∃ W : Vertex d → Row, (∀ A, plain O C (W A) ∨ plain P C (W A)) ∧
        localProduct (H := H) N U b = segmentProduct W := by
  classical
  have he (A : Vertex d) : ∃ S : Finset (BlockPoint (d+1) K), S.card ≤ 3*(d+2)*K^d ∧
      ∀ b ∉ S, ∃ W : Row, (plain O C W ∨ plain P C W) ∧ ∀ n : BlockPoint (d+1) H,
        U A (linearIndex A (joinPoint b n)) = W (vertexIndex A n) := by
    rcases hu A with h|h
    · obtain ⟨S,hS,hw⟩ := segments_plain h A K hh
      refine ⟨S,hS,fun b hb => ?_⟩
      obtain ⟨W,hW,he⟩ := hw b hb
      exact ⟨W,Or.inl hW,he⟩
    obtain ⟨S,hS,hw⟩ := segments_plain h A K hh
    refine ⟨S,hS,fun b hb => ?_⟩
    obtain ⟨W,hW,he⟩ := hw b hb
    exact ⟨W,Or.inr hW,he⟩
  choose S hS hw using he
  refine ⟨outerBlocks d K ∪ univ.biUnion S,?_,fun b hb => ?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add (outer_count d K) (card_biUnion_le.trans
      (sum_le_sum (fun A _ => hS A)))).trans_eq
    simp [boundaryCost,Vertex]
    ring
  simp only [mem_union,mem_biUnion,mem_univ,true_and,not_or,not_exists] at hb
  choose W hW heq using fun A => hw A b (hb.2 A)
  refine ⟨W,hW,?_⟩
  funext n
  rw [localProduct,if_pos (outer_clear hb.1 hn n),segmentProduct]
  exact prod_congr rfl (fun A _ => heq A n)

end
end Liouville.Interval
