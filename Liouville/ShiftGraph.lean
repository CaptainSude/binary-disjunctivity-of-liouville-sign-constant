import Liouville.PrimeBuckets
namespace Liouville.Collision
open Finset
noncomputable section

abbrev Pair := ℕ × ℕ

structure Graph (A : Mesh) where
  P : ℝ
  positive : 0 < P
  band : Finset ℕ
  populated : band.Nonempty
  dyadic : ∀ p ∈ band, P ≤ p ∧ (p:ℝ) ≤ 2*P
  pos : ℕ → ℝ
  loc : ∀ x ∈ A.S, A.Y ≤ pos x ∧ pos x ≤ 2*A.Y
  apart : ∀ x ∈ A.S, ∀ y ∈ A.S, x < y → pos x+1 ≤ pos y
  edges : Pair → Finset Pair
  endpoints : ∀ k ∈ band ×ˢ band, ∀ e ∈ edges k, e.1 ∈ A.S ∧ e.2 ∈ A.S
  aligned : ∀ k ∈ band ×ˢ band, ∀ e ∈ edges k, bucket P (pos e.1) k.2 = bucket P (pos e.2) k.1

namespace Graph
variable {A : Mesh} (G : Graph A)

def atPos (x : ℕ) := center A.Y (G.pos x)

def core (e : Pair) := Set.Icc (G.atPos e.1-1/10) (G.atPos e.1+1/10)

def tile (x i : ℕ) := Set.Icc (G.atPos x+(A.cells x).left i) (G.atPos x+(A.cells x).right i)

def paint (v : Fin A.V) := ⋃ x ∈ A.S, ⋃ i ∈ A.pieces v x, G.tile x i

def meet (k : Pair) (v : Fin A.V × Fin A.V) :=
  {t : ℝ | t ∈ G.paint v.1 ∧ t+shift A.Y k ∈ G.paint v.2}

def Colored : Prop :=
  (∀ x ∈ A.S, ∀ t : ℝ, |t-G.atPos x| ≤ 1/5 →
    ∃ v, ∃ i ∈ A.pieces v x, t ∈ G.tile x i) ∧
  ∀ k ∈ G.band ×ˢ G.band, ∀ e ∈ G.edges k,
    ∀ v w, ∀ i ∈ A.pieces v e.1, ∀ j ∈ A.pieces w e.2,
      ∀ t ∈ G.tile e.1 i, t+shift A.Y k ∈ G.tile e.2 j → (v,w) ∈ A.pairs

theorem gap {x y : ℕ} (hx : x ∈ A.S) (hy : y ∈ A.S) (hne : x ≠ y) :
    1/2 ≤ |G.atPos y-G.atPos x| := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (center_gap A.positive (G.loc x hx).1 (G.loc y hy).2
      (G.apart x hx y hy h)).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (center_gap A.positive (G.loc y hy).1 (G.loc x hx).2
    (G.apart y hy x hx h)).trans (le_abs_self _)

theorem centers {k e : Pair} (hk : k ∈ G.band ×ˢ G.band) (he : e ∈ G.edges k) :
    |G.atPos e.1+shift A.Y k-G.atPos e.2| ≤ 1/10 := by
  obtain ⟨hx,hy⟩ := G.endpoints k hk e he
  exact shift_near A.positive G.positive (G.loc _ hx).1 (G.loc _ hy).1
    ⟨(G.dyadic _ (mem_product.mp hk).1).1,(G.dyadic _ (mem_product.mp hk).2).1⟩
    (bucket_near G.positive (G.dyadic _ (mem_product.mp hk).2)
      (G.dyadic _ (mem_product.mp hk).1) (A.positive.le.trans (G.loc _ hx).1)
      (A.positive.le.trans (G.loc _ hy).1) (G.aligned k hk e he))

theorem inside {k e : Pair} {t : ℝ} (hk : k ∈ G.band ×ˢ G.band) (he : e ∈ G.edges k)
    (ht : t ∈ G.core e) :
    |t-G.atPos e.1| ≤ 1/5 ∧ |t+shift A.Y k-G.atPos e.2| ≤ 1/5 := by
  have hh := abs_le.mp (G.centers hk he)
  obtain ⟨ha,hb⟩ := ht
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem no_repeat {k : Pair} (hk : k ∈ G.band ×ˢ G.band) :
    ((G.edges k : Finset Pair) : Set Pair).PairwiseDisjoint G.core := by
  intro e he f hf hne
  apply Set.disjoint_left.mpr
  intro t hu hv
  obtain ⟨hx,hy⟩ := G.endpoints k hk e he
  obtain ⟨ha,hb⟩ := G.endpoints k hk f hf
  obtain ⟨h₁,h₂⟩ := G.inside hk he hu
  obtain ⟨h₃,h₄⟩ := G.inside hk hf hv
  apply hne
  apply Prod.ext
  · by_contra hn
    have := G.gap hx ha hn
    linarith [abs_sub_le (G.atPos f.1) t (G.atPos e.1),abs_sub_comm (G.atPos f.1) t]
  by_contra hn
  have := G.gap hy hb hn
  linarith [abs_sub_le (G.atPos f.2) (t+shift A.Y k) (G.atPos e.2),
    abs_sub_comm (G.atPos f.2) (t+shift A.Y k)]

theorem cover (hc : G.Colored) {k : Pair} (hk : k ∈ G.band ×ˢ G.band) :
    (⋃ e ∈ G.edges k, G.core e) ⊆ ⋃ v ∈ A.pairs, G.meet k v := by
  intro t ht
  obtain ⟨e,he,hu⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨hx,hy⟩ := G.endpoints k hk e he
  obtain ⟨h₁,h₂⟩ := G.inside hk he hu
  obtain ⟨v,i,hi,ha⟩ := hc.1 _ hx _ h₁
  obtain ⟨w,j,hj,hb⟩ := hc.1 _ hy _ h₂
  exact Set.mem_iUnion₂.mpr ⟨(v,w),hc.2 _ hk _ he v w i hi j hj t ha hb,
    Set.mem_iUnion₂.mpr ⟨_,hx,Set.mem_iUnion₂.mpr ⟨i,hi,ha⟩⟩,
    Set.mem_iUnion₂.mpr ⟨_,hy,Set.mem_iUnion₂.mpr ⟨j,hj,hb⟩⟩⟩

end Graph
end
end Liouville.Collision
