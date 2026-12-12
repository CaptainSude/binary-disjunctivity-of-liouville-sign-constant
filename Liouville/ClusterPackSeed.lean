import Liouville.ClusterPackPopular
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {d : ℕ}

def edges (R : α → α → Prop) (V : Finset α) :=
  ∑ y ∈ V, (V.filter fun x => R x y).card

theorem max_edges (R : α → α → Prop) (hv : V.card ≤ N) : edges R V ≤ N^2 := by
  apply (sum_le_card_nsmul _ _ V.card (fun _ _ => card_filter_le _ _)).trans
  rw [smul_eq_mul,← sq]
  exact Nat.pow_le_pow_left hv _

theorem seed_local (hR : ∀ x y, R x y → R y x) (hS : Closure k R S)
    (hd : 0 < d) (hv : 4*d*k ≤ V.card) (hn : 0 < V.card) (he : V.card^2 ≤ d*edges R V) :
    ∃ B ⊆ V, Clique S B ∧ V.card ≤ 2*d*(4*d)^k*B.card := by
  let f := fun y => (V.filter fun x => R x y).card
  let Y := popular V f d V.card
  have hy : V.card ≤ 2*d*Y.card :=
    many V f hn (fun _ _ => card_filter_le _ _) (by rw [← sq]; exact he)
  have hp : Y.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hy))
  have hs (y) (h : y ∈ Y) : V.card + 4*d*k ≤ 4*d*f y := by
    have hm : V.card ≤ 2*d*f y := (mem_filter.mp h).2
    linarith only [hv,hm]
  obtain ⟨A,_,B,hB,hk,hb,ha⟩ := common R (4*d) k (by positivity) hp hs
  refine ⟨B,hB.trans (filter_subset _ _),?_,?_⟩
  · intro x hx y hy
    exact hS x y A hk.ge (fun z hz => ⟨hR _ _ (ha z hz x hx),ha z hz y hy⟩)
  rw [mul_assoc (2*d)]
  exact hy.trans (Nat.mul_le_mul_left _ hb)

def cost (d k : ℕ) := d*(2*d*(4*d)^k)

theorem seed (hR : ∀ x y, R x y → R y x) (hS : Closure k R S)
    (hd : 0 < d) (hn : 0 < N) (hk : d*(4*d*k) ≤ N)
    (hv : V.card ≤ N) (he : N^2 ≤ d*edges R V) :
    ∃ B ⊆ V, Clique S B ∧ N ≤ cost d k * B.card := by
  have hl : N ≤ d*V.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [← sq,mul_assoc]
    exact he.trans (Nat.mul_le_mul_left _
      ((max_edges R (le_refl V.card)).trans (by rw [sq]; exact Nat.mul_le_mul_left _ hv)))
  have hw := Nat.le_of_mul_le_mul_left (hk.trans hl) hd
  obtain ⟨B,hb,h₁,h₂⟩ := seed_local hR hS hd hw (Nat.pos_of_mul_pos_left (hn.trans_le hl))
    ((Nat.pow_le_pow_left hv 2).trans he)
  exact ⟨B,hb,h₁,hl.trans ((Nat.mul_le_mul_left _ h₂).trans_eq (by rw [cost,mul_assoc d]))⟩

end
end Liouville.ClusterPack
