import Liouville.ClusterPackMass
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

def near (P : Finset (Finset α)) (D : Finset α → Finset α) (A : Finset α) :=
  P.filter fun B => (D A ∩ D B).Nonempty

def ball (V : Finset α) (T : α → α → Prop) (x : α) :=
  V.filter fun y => ∃ z ∈ V, T x z ∧ T z y

structure Control (P : Finset (Finset α)) (D : Finset α → Finset α)
    (T : α → α → Prop) (V : Finset α) (k u N : ℕ) : Prop where
  sparse : Sparse k P
  incl : ∀ A ∈ P, A ⊆ D A
  stay : ∀ A ∈ P, D A ⊆ V
  prop : ∀ A ∈ P, Clique T (D A)
  local_size : ∀ x ∈ V, (ball V T x).card ≤ N
  large : ∀ A ∈ P, u ≤ A.card
  enough : 2*k*N ≤ u^2
  pos : 0 < u

variable {D : Finset α → Finset α}

theorem Control.close (h : Control P D T V k u N) {A : Finset α} (hA : A ∈ P) :
    u*(near P D A).card ≤ 2*N := by
  have hp := card_pos.mp (h.pos.trans_le (h.large A hA))
  obtain ⟨x,hx⟩ := hp
  have hx' := h.incl A hA hx
  have hb := h.local_size x (h.stay _ hA hx')
  have hs : Sparse k (near P D A) :=
    fun B hb C hc => h.sparse _ (mem_filter.mp hb).1 _ (mem_filter.mp hc).1
  have hu (B) (hb : B ∈ near P D A) := h.large _ (mem_filter.mp hb).1
  have hv (B) (hb' : B ∈ near P D A) : B ⊆ ball V T x := by
    obtain ⟨hB,z,hz⟩ := mem_filter.mp hb'
    obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
    intro y hy
    have hy' := h.incl B hB hy
    exact mem_filter.mpr ⟨h.stay _ hB hy',z,h.stay _ hA hz₁,
      h.prop A hA x hx' z hz₁,h.prop B hB z hz₂ y hy'⟩
  exact (minor hu).trans ((local_mass hv hs hu ((Nat.mul_le_mul_left (2*k) hb).trans
    h.enough)).trans (Nat.mul_le_mul_left 2 hb))

theorem Control.row (h : Control P D T V k u N) {A : Finset α} (ha : A ∈ P) :
    ∑ B ∈ P, (A ∩ B).card ≤ 2*A.card := by
  have he : k*(near P D A).card ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    calc
      _ = k*(u*(near P D A).card) := by ring
      _ ≤ k*(2*N) := Nat.mul_le_mul_left _ (h.close ha)
      _ = 2*k*N := by ring
      _ ≤ u*u := by simpa [sq] using h.enough
  trans ∑ B ∈ P, ((if B = A then A.card else 0) + (if B ∈ near P D A then k else 0))
  · apply sum_le_sum
    intro B hb
    by_cases h₁ : B = A
    · subst B; simp
    rw [if_neg h₁,zero_add]
    by_cases hn : (A ∩ B).Nonempty
    · have ht : B ∈ near P D A := mem_filter.mpr ⟨hb,
        hn.mono (inter_subset_inter (h.incl A ha) (h.incl B hb))⟩
      rw [if_pos ht]
      exact (h.sparse A ha B hb (Ne.symm h₁)).le
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _
  rw [sum_add_distrib,sum_ite_eq',if_pos ha,← sum_filter,
    show P.filter (fun B => B ∈ near P D A) = near P D A by
      ext B
      simp only [near,mem_filter]
      tauto,
    sum_const,smul_eq_mul,mul_comm _ k]
  have := h.large A ha
  omega

theorem Control.total (h : Control P D T V k u N) : mass P ≤ 2*V.card := by
  have hv : ∀ A ∈ P, A ⊆ V := fun A ha => (h.incl A ha).trans (h.stay A ha)
  have ht := sum_le_sum (s:=P) (fun _ ha => h.row ha)
  rw [← mul_sum] at ht
  have he := (moment hv).trans (Nat.mul_le_mul_left _ ht)
  unfold mass at *
  nlinarith

end
end Liouville.ClusterPack
