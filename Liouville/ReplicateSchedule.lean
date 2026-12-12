import Liouville.ReplicateLaws
namespace Liouville.Tower.Schedule
open Finset Replicate ClusterPack
open scoped Classical
noncomputable section
variable {V I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network V I G} {X : State D P Γ} {J u n m C K r : ℕ}
  {U Pr : Finset ℕ}
variable (A : Schedule X Pr J u n m)

def columns (j : ℕ) := (A.beds j).sets ×ˢ Pr ×ˢ Pr

def sizes (_ : ℕ) (a : Finset (V × ℕ) × ℕ × ℕ) := a.1.card

def signature (j : ℕ) := key (oriented D) (A.beds j).pick

theorem columns_bound :
    (∑ j ∈ range (2*J+1), ∑ a ∈ A.columns j, sizes j a) ≤
      4*(2*J+1)*X.A.verts.card*Pr.card^3 := by
  have h := key_capacity (range (2*J+1)) (fun j => (A.beds j).sets)
    Pr (fun _ x => x.card)
  unfold columns sizes
  rw [h]
  have hh : ∑ j ∈ range (2*J+1), mass (A.beds j).sets ≤
      (2*J+1)*(4*(X.A.verts.card*Pr.card)) := by
    simpa only [card_product,card_range,smul_eq_mul] using
      (sum_le_card_nsmul (range (2*J+1)) (fun j => mass (A.beds j).sets)
        (4*(X.A.verts ×ˢ Pr).card) (fun j _ => (A.beds j).budget))
  exact (Nat.mul_le_mul_left _ hh).trans (le_of_eq (by ring))

theorem cost_bound (C K : ℕ) (bad : ℕ → Finset (I × Bool)) :
    cost U (range (2*J+1)) X.A.verts Pr m C K n A.columns sizes bad ≤
      budget U J X.A.verts Pr m C K n bad :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right A.columns_bound _)) _

theorem propagate (H : Laws A C K) (hU : U.Nonempty) (hsub : U ⊆ Pr)
    (hm : 2*K ≤ m) (bad : ℕ → Finset (I × Bool)) :
    ∃ r ∈ U, ∃ Q ⊆ (both X.A).links, (∀ e ∈ Q, rev e ∈ Q) ∧ (∀ e ∈ Q, e ∉ bad r) ∧
      n*m^2*U.card*((both X.A).links \ Q).card ≤ 2*budget U J X.A.verts Pr m C K n bad ∧
      ∀ j ≤ 2*J, ∀ e ∈ Q, A.Passed j r e := by
  have hu : Unique (both X.A) := unique_both A.ordered H.dst H.src
  have hp := both_primes H.mem
  have hf : ∀ j ∈ range (2*J+1), ∀ r ∈ U, ∀ e ∈ (both X.A).links,
      A.signature j (r,e) ∈ A.columns j := by
    intro j _ r hr e he
    exact mem_product.mpr ⟨(A.beds j).mem _ (mem_product.mpr
      ⟨((both X.A).endpoints e he).1,hsub hr⟩),mem_product.mpr (hp e he)⟩
  have hs : ∀ j ∈ range (2*J+1), ∀ r ∈ U, ∀ e ∈ (both X.A).links,
      (fibre U (both X.A).links (A.signature j) (A.signature j (r,e))).card ≤
        (A.img j r e).card :=
    fun j _ r _ e _ => images_bound hsub hu
      (fun _ hx _ ht => (A.beds j).has _ (mem_product.mpr ⟨hx,hsub ht⟩)) r e
  obtain ⟨r,hr,Q,hq,hrev,hbad,hc,hs'⟩ := Replicate.propagate (n:=n) (cap:=sizes)
    (S₀:=fun j => A.R (j+1)) (R₀:=H.T) (D:=H.dist) (B:=A.img)
    (dst:=(oriented D).dst) (V:=X.A.verts) (P:=Pr) (C:=C)
    hU hm rev bad rev_mem (fun e _ => rev_rev e)
    (fun j hj => H.chain j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (fun _ hr j hj => A.frame H (hsub hr) j (Nat.le_of_lt_succ (mem_range.mp hj)))
    hf hs
  refine ⟨r,hr,Q,hq,hrev,hbad,?_,fun j hj => hs' j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  rw [card_sdiff_of_subset hq]
  letI : DecidableEq (I × Bool) := fun _ _ => Classical.propDecidable _
  rw [card_sdiff_of_subset hq] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (A.cost_bound C K bad))
end
end Liouville.Tower.Schedule
