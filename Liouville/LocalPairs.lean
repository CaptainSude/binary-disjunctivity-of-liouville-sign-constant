import Liouville.LocalClique
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {A : Mesh} (G : Graph A)

def records (j : ℕ) := (G.band ×ˢ G.band).sigma fun k =>
  (G.edges k).filter fun e => G.index (e.1,k.2) = j

theorem records_count (j : ℕ) : ((records G j).card:ℝ) = G.edgeCount j := by
  rw [records,card_sigma,Nat.cast_sum]
  rfl

def logs (j : ℕ) := (records G j).image fun z => ((z.2.1,z.1.2),(z.2.2,z.1.1))

theorem logs_le (j : ℕ) : ((logs G j).card:ℝ) ≤ G.edgeCount j := by
  rw [← records_count]
  exact Nat.cast_le.mpr card_image_le

def cell {η : ℝ} (D : Packet A.S η) (j : ℕ) :=
  (retained G D).filter fun a => G.index a = j

theorem log_edge {η : ℝ} {D : Packet A.S η} {j : ℕ} {x y : Pair}
    (hx : x ∈ cell G D j) (hy : y ∈ cell G D j)
    (he : (x.1,y.1) ∈ G.edges (y.2,x.2)) : (x,y) ∈ logs G j := by
  refine mem_image.mpr ⟨⟨(y.2,x.2),(x.1,y.1)⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨?_,?_⟩,
    mem_filter.mpr ⟨he,(mem_filter.mp hx).2⟩⟩,rfl⟩
  · exact (mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  · exact (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2

def Test (R : Pair → Pair → Prop) (s : Finset Pair) :=
  ∃ (n : ℕ) (f : EuclideanSpace ℂ (Fin n)) (g : Pair → EuclideanSpace ℂ (Fin n))
    (r b a e : ℝ), 0 ≤ r ∧ 0 ≤ e ∧ ‖f‖^2 ≤ a ∧
    (∀ i ∈ s, r ≤ ‖inner ℂ f (g i)‖) ∧ (∀ i ∈ s, ‖g i‖^2 ≤ b) ∧
    a*(s.card*(b+s.card*e)) < ((s.card:ℝ)*r)^2 ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j → ‖inner ℂ (g i) (g j)‖ ≤ e

theorem Test.link {R : Pair → Pair → Prop} {s : Finset Pair} (h : Test R s) : linked R s := by
  obtain ⟨n,f,g,r,b,a,e,hr,he,hf,hc,hn,hk,hd⟩ := h
  obtain ⟨i,hi,j,hj,hne,ht⟩ := pair hr he hf hc hn hk
  exact ⟨i,hi,j,hj,hne,by_contra fun hu => ht.not_ge (hd i hi j hj hne hu)⟩
end
end Liouville.LocalSieve
