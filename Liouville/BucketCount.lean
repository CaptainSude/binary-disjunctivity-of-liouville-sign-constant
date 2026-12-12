import Liouville.ShiftGraph
namespace Liouville.Collision.Graph
open Finset
noncomputable section

variable {A : Mesh} (G : Graph A)

def index (a : Pair) := bucket G.P (G.pos a.1) a.2

def bins (A : Mesh) := range (⌊200*A.Y⌋₊+1)

theorem bins_card (h : 1 ≤ A.Y) : ((bins A).card:ℝ) ≤ 201*A.Y := by
  rw [bins,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show (0:ℝ) ≤ 200*A.Y by linarith)]

theorem index_mem {a : Pair} (ha : a ∈ A.S ×ˢ G.band) : G.index a ∈ bins A := by
  obtain ⟨hx,hq⟩ := mem_product.mp ha
  have hl := G.loc _ hx
  have hb := bucket_bound G.positive (G.dyadic _ hq).1 (A.positive.le.trans hl.1) hl.2
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hb))

theorem index_unique {a b : Pair} (ha : a ∈ A.S ×ˢ G.band) (hb : b ∈ A.S ×ˢ G.band)
    (h : G.index a = G.index b) (he : a.2 = b.2) : a = b := by
  obtain ⟨hx,hq⟩ := mem_product.mp ha
  obtain ⟨hy,_⟩ := mem_product.mp hb
  have hd := G.dyadic _ hq
  unfold index at h
  rw [← he] at h
  refine Prod.ext ?_ he
  rcases lt_trichotomy a.1 b.1 with hl|hl|hl
  · exact (bucket_distinct G.positive hd (A.positive.le.trans (G.loc _ hx).1)
      (G.apart _ hx _ hy hl) h).elim
  · exact hl
  exact (bucket_distinct G.positive hd (A.positive.le.trans (G.loc _ hy).1)
    (G.apart _ hy _ hx hl) h.symm).elim

def hits (W : Finset Pair) (j : ℕ) := (W.filter fun a => G.index a = j).card

theorem hits_le {W : Finset Pair} (hw : W ⊆ A.S ×ˢ G.band) (j : ℕ) :
    G.hits W j ≤ G.band.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun a ha => (mem_product.mp (hw (mem_filter.mp ha).1)).2
  intro a ha b hb he
  obtain ⟨ha,hj⟩ := mem_filter.mp ha
  obtain ⟨hb,hk⟩ := mem_filter.mp hb
  exact G.index_unique (hw ha) (hw hb) (hj.trans hk.symm) he

theorem hits_sum {W : Finset Pair} (hw : W ⊆ A.S ×ˢ G.band) :
    ∑ j ∈ bins A, (G.hits W j:ℝ) = W.card := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (s := W) (t := bins A)
    (f := G.index) (fun _ h => G.index_mem (hw h))).symm

def totalEdges := ∑ k ∈ G.band ×ˢ G.band, ((G.edges k).card:ℝ)

def edgeCount (j : ℕ) :=
  ∑ k ∈ G.band ×ˢ G.band, (((G.edges k).filter fun e => G.index (e.1,k.2) = j).card:ℝ)

theorem count_sum : ∑ j ∈ bins A, G.edgeCount j = G.totalEdges := by
  unfold edgeCount totalEdges
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (s := G.edges k) (t := bins A)
    (f := fun e : Pair => G.index (e.1,k.2)) (fun e h => G.index_mem (a := (e.1,k.2)) (mem_product.mpr
      ⟨(G.endpoints k hk e h).1,(mem_product.mp hk).2⟩))).symm

end
end Liouville.Collision.Graph
