import Liouville.ClusterPackAssign
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {D : Finset α → Finset α}

def through (C : Finset (Finset α)) (x : α) :=
  (C.filter fun B => x ∈ B).biUnion id

def thin (D : Finset α → Finset α) (t : ℕ) (A B : Finset α) :=
  if (D A ∩ D B).card < t then D A ∩ D B else ∅

def bad (P : Finset (Finset α)) (D : Finset α → Finset α) (t : ℕ) :=
  P.biUnion fun A => (near P D A).biUnion (thin D t A)

theorem Control.bad_size (h : Control P D T V k u N) (t : ℕ) :
    u^2 * (bad P D t).card ≤ 4*t*N*V.card := by
  have ha (A) (hA : A ∈ P) : u*((near P D A).biUnion (thin D t A)).card ≤ 2*t*N := by
    have hs := card_biUnion_le (s:=near P D A) (t:=thin D t A)
    have hh := hs.trans (sum_le_card_nsmul _ _ t (by
      intro B _
      unfold thin
      split
      · omega
      simp))
    rw [smul_eq_mul] at hh
    apply (Nat.mul_le_mul_left u hh).trans
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right t (h.close hA)).trans_eq (by ring)
  have he := sum_le_card_nsmul _ _ (2*t*N) ha
  rw [← mul_sum,smul_eq_mul] at he
  have hn : u*P.card ≤ 2*V.card := (minor h.large).trans h.total
  unfold bad
  apply (Nat.mul_le_mul_left (u^2) card_biUnion_le).trans
  linarith only [Nat.mul_le_mul_left u he,Nat.mul_le_mul_right (2*t*N) hn]

theorem unambiguous (hd : Dominates k C P) (hc : ∀ A ∈ P, Clique T (shell C k A))
    (ht : Closure t T W) {x : α} (hx : x ∉ bad P (shell C k) t) : Clique W (through C x) := by
  intro y hy z hz
  obtain ⟨A,ha,hy⟩ := mem_biUnion.mp hy
  obtain ⟨B,hb,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hA,hxA⟩ := mem_filter.mp ha
  obtain ⟨hB,hxB⟩ := mem_filter.mp hb
  obtain ⟨F,hF,_,h₁⟩ := hd A hA
  obtain ⟨G,hG,_,h₂⟩ := hd B hB
  have hf := inside hA h₁
  have hg := inside hB h₂
  have hl : t ≤ (shell C k F ∩ shell C k G).card := by
    by_contra! h
    have hm : x ∈ shell C k F ∩ shell C k G := mem_inter.mpr ⟨hf hxA,hg hxB⟩
    have hn : G ∈ near P (shell C k) F := mem_filter.mpr ⟨hG,x,hm⟩
    exact hx (mem_biUnion.mpr ⟨F,hF,mem_biUnion.mpr ⟨G,hn,by rwa [thin,if_pos h]⟩⟩)
  apply ht y z _ hl
  intro v hv
  exact ⟨hc F hF y (hf hy) v (mem_inter.mp hv).1,hc G hG v (mem_inter.mp hv).2 z (hg hz)⟩

end
end Liouville.ClusterPack
