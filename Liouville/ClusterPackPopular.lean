import Liouville.ClusterPackBridge
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

variable {d : ℕ}

def popular (V : Finset α) (f : α → ℕ) (d N : ℕ) :=
  V.filter fun x => N ≤ 2*d*f x

theorem many (V : Finset α) (f : α → ℕ) (hn : 0 < N) (hu : ∀ x ∈ V, f x ≤ N)
    (h : V.card*N ≤ d*∑ x ∈ V, f x) :
    V.card ≤ 2*d*(popular V f d N).card := by
  have ht : ∑ x ∈ V, 2*d*f x ≤
      ∑ x ∈ V, (N + if N ≤ 2*d*f x then 2*d*N else 0) := by
    apply sum_le_sum
    intro x hx
    split
    · exact le_add_left (Nat.mul_le_mul_left _ (hu x hx))
    omega
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at ht
  apply Nat.le_of_mul_le_mul_right _ hn
  unfold popular
  linarith only [ht,h]

theorem average (V : Finset α) (f : α → ℕ) (hv : V.Nonempty)
    (h : V.card*N ≤ d*∑ x ∈ V, f x) :
    ∃ x ∈ V, N ≤ d*f x := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image V f hv
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hv)⟩
  apply h.trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left d (sum_le_card_nsmul _ _ _ hmax)

theorem common {X Y : Finset α} (R : α → α → Prop) (d k : ℕ) (hd : 0 < d)
    (hy : Y.Nonempty)
    (h : ∀ y ∈ Y, X.card + d*k ≤ d*(X.filter fun x => R x y).card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, A.card = k ∧ Y.card ≤ d^k*B.card ∧
      ∀ a ∈ A, ∀ b ∈ B, R a b := by
  induction k generalizing X Y with
  | zero => exact ⟨∅,empty_subset _,Y,Subset.rfl,by simp,by simp,by simp⟩
  | succ k ih =>
    have hx : X.Nonempty := by
      obtain ⟨y,hy⟩ := hy
      have ha := h y hy
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh] at ha
      simp at ha
      omega
    have he : X.card * Y.card ≤ d*∑ x ∈ X, (Y.filter (R x)).card := by
      simp only [card_filter]
      rw [sum_comm,mul_sum]
      apply le_trans _ (sum_le_sum (s:=Y) (f:=fun _ => X.card) (fun y hy => ?_))
      · simp [mul_comm]
      simpa only [card_filter] using (Nat.le_add_right _ _).trans (h y hy)
    obtain ⟨x,hx,hl⟩ := average X (fun x => (Y.filter (R x)).card) hx he
    let Z := Y.filter (R x)
    have hz : Z.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hy).trans_le hl))
    have hs (y) (hy : y ∈ Z) :
        (X.erase x).card + d*k ≤ d*((X.erase x).filter fun x => R x y).card := by
      rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hx,(mem_filter.mp hy).2⟩),
        card_erase_of_mem hx]
      have hp := h y (mem_filter.mp hy).1
      have hb : 0 < (X.filter fun x => R x y).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,(mem_filter.mp hy).2⟩⟩
      rw [Nat.mul_sub,Nat.mul_one]
      rw [Nat.mul_succ] at hp
      omega
    obtain ⟨A,ha,B,hb,hk,hn,hr⟩ := ih hz hs
    have hh : x ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
    refine ⟨insert x A,insert_subset hx (ha.trans (erase_subset x X)),B,
      hb.trans (filter_subset _ _),by rw [card_insert_of_notMem hh,hk],?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact hl.trans (Nat.mul_le_mul_left _ hn)
    intro a h b h'
    rcases mem_insert.mp h with rfl|h
    · exact (mem_filter.mp (hb h')).2
    exact hr a h b h'

end
end Liouville.ClusterPack
