import Liouville.Coupling

/-! Finite coupling by reversible exchanges, avoiding a Poisson approximation.
A uniform residue r specifies the unique offset of a multiple modulo p.
The inputs x i are independent uniform residues, one per offset. -/
namespace Liouville.Residues
open Finset
noncomputable section
variable {p B : ℕ}

abbrev Space (p B : ℕ) := Fin p × (Fin B → Fin p)

def exchange (i : Fin B) (a : Fin p) (w : Space p B) : Space p B :=
  if w.1 = a ∨ w.2 i = a then (w.2 i, Function.update w.2 i w.1) else w

theorem twice (i : Fin B) (a : Fin p) : Function.Involutive (exchange i a) := by
  intro w
  by_cases h : w.1 = a ∨ w.2 i = a
  · have hw : exchange i a w = (w.2 i, Function.update w.2 i w.1) := if_pos h
    rw [hw, exchange, if_pos]
    · simp
    · simpa only [Function.update_self] using h.symm
  · simp [exchange,h]

def swap (i : Fin B) (a : Fin p) := Function.Involutive.toPerm _ (twice i a)

theorem untouched (i j : Fin B) (a : Fin p) (w : Space p B) (h : j ≠ i) :
    (swap i a w).2 j = w.2 j := by
  change (exchange i a w).2 j = _
  unfold exchange
  split <;> simp [h]

theorem current (i : Fin B) (a : Fin p) (w : Space p B) :
    (swap i a w).1 = a ↔ w.2 i = a := by
  change (exchange i a w).1 = _ ↔ _
  unfold exchange
  split <;> simp_all

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def collision (i : Fin B) (a b : Fin p) (w : Space p B) :=
  if w.1 = a ∧ w.2 i = b then (1:ℝ) else 0

theorem collision_sum (i : Fin B) (a b : Fin p) :
    (∑ w : Space p B, collision i a b w) * (p:ℝ)^2 = Fintype.card (Space p B) := by
  let e := Equiv.piSplitAt i (fun _ => Fin p)
  let T := {j : Fin B // j ≠ i} → Fin p
  have eq : (∑ w : Space p B, collision i a b w) = (Fintype.card T : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [collision]
    rw [Finset.sum_comm]
    have h (x : Fin B → Fin p) :
        (∑ r : Fin p, if r = a ∧ x i = b then (1:ℝ) else 0) =
          if x i = b then 1 else 0 := by
      by_cases hx : x i = b <;> simp [hx]
    simp_rw [h]
    change (∑ x, if (e x).1 = b then (1:ℝ) else 0) = _
    rw [e.sum_comp (fun y => if y.1 = b then (1:ℝ) else 0), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp [T]
    · intro x _ hx; simp [hx]
    · simp
  rw [eq]
  unfold Space
  rw [Fintype.card_prod, Fintype.card_congr e, Fintype.card_prod]
  simp only [Fintype.card_fin,Nat.cast_mul]
  unfold T
  ring

theorem change_old (i : Fin B) (a b : Fin p) (hne : b ≠ a) (w : Space p B)
    (h : ¬ ((swap i a w).1 = b ↔ w.1 = b)) :
    1 ≤ collision i a b w + collision i b a w := by
  change ¬ ((exchange i a w).1 = b ↔ _) at h
  unfold exchange at h
  split at h
  · simp only at h
    unfold collision
    split_ifs <;> first | norm_num; done | grind
  · simp at h

def fails (a : Fin B → Fin p) (s : Finset (Fin B)) (e : Equiv.Perm (Space p B))
    (w : Space p B) := flag (¬ ∀ j ∈ s, (e w).1 = a j ↔ w.2 j = a j)

def damage (a : Fin B → Fin p) (s : Finset (Fin B)) (i : Fin B) (w : Space p B) :=
  ∑ j ∈ s, (collision i (a i) (a j) w + collision i (a j) (a i) w)

theorem damage_total (a : Fin B → Fin p) (s : Finset (Fin B)) (i : Fin B) :
    (∑ w, damage a s i w) * (p:ℝ)^2 = s.card * 2 * (Fintype.card (Space p B) : ℝ) := by
  unfold damage
  rw [Finset.sum_comm,Finset.sum_mul]
  simp only [Finset.sum_add_distrib, add_mul, collision_sum, Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem extend (a : Fin B → Fin p) (ha : Function.Injective a)
    (s : Finset (Fin B)) (i : Fin B) (hi : i ∉ s)
    (e : Equiv.Perm (Space p B)) (w : Space p B) (fresh : (e w).2 i = w.2 i) :
    fails a (insert i s) (e.trans (swap i (a i))) w ≤
      fails a s e w + damage a s i (e w) := by
  have hn (j : Fin B) (_ : j ∈ s) :
      0 ≤ collision i (a i) (a j) (e w) + collision i (a j) (a i) (e w) := by
    unfold collision; split_ifs <;> norm_num
  have hd : 0 ≤ damage a s i (e w) := sum_nonneg hn
  by_cases h : ∀ j ∈ s, (swap i (a i) (e w)).1 = a j ↔ (e w).1 = a j
  · have he : (∀ j ∈ insert i s, (e.trans (swap i (a i)) w).1 = a j ↔ w.2 j = a j) ↔
        ∀ j ∈ s, (e w).1 = a j ↔ w.2 j = a j := by
      rw [Finset.forall_mem_insert]
      simp only [Equiv.trans_apply, current, fresh, iff_self, true_and]
      exact forall_congr' fun j => forall_congr' fun hj => iff_congr (h j hj) Iff.rfl
    unfold fails
    rw [he]
    exact le_add_of_nonneg_right hd
  · push_neg at h
    obtain ⟨j,hj,he⟩ := h
    have hji : j ≠ i := by intro heq; exact hi (heq ▸ hj)
    have hl : 1 ≤ damage a s i (e w) :=
      (change_old i _ _ (ha.ne hji) (e w) (by tauto)).trans (single_le_sum hn hj)
    have hf : 0 ≤ fails a s e w := nn _
    unfold fails flag at *
    split_ifs at * <;> linarith

theorem couple (a : Fin B → Fin p) (ha : Function.Injective a) (s : Finset (Fin B)) :
    ∃ e : Equiv.Perm (Space p B), (∀ w j, j ∉ s → (e w).2 j = w.2 j) ∧
      (∑ w, fails a s e w) * (p:ℝ)^2 ≤
        (s.card:ℝ) * (s.card-1:ℝ) * Fintype.card (Space p B) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp, by simp [fails,flag]⟩
  | @insert i s hi ih =>
    obtain ⟨e,free,bound⟩ := ih
    refine ⟨e.trans (swap i (a i)),?_,?_⟩
    · intro w j hj
      simp only [mem_insert,not_or] at hj
      rw [Equiv.trans_apply, untouched _ _ _ _ hj.1,free w j hj.2]
    · have h := sum_le_sum (s := univ) (fun w _ => extend a ha s i hi e w (free w i hi))
      rw [sum_add_distrib,Equiv.sum_comp e (damage a s i)] at h
      refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
      rw [add_mul,damage_total,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith

theorem offset {r : Fin p} {i : ℕ} (hi : i < p) :
    p ∣ (p-r.val) + i ↔ r = ⟨i,hi⟩ := by
  have hr : (p-r.val) + r.val ≡ 0 [MOD p] := by
    rw [Nat.sub_add_cancel r.isLt.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  constructor
  · intro h
    exact Fin.ext ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
      (hr.trans (Nat.modEq_zero_iff_dvd.mpr h).symm)).eq_of_lt_of_lt r.isLt hi)
  · rintro rfl
    exact Nat.modEq_zero_iff_dvd.mp hr

/-- The common residue is uniform because e is a permutation. The independent
coordinates have exactly the right one-site marginals. The displayed sum is
the number of samples with any disagreement, normalized by cross multiplication. -/
theorem prime_block (hp : B ≤ p) :
    ∃ e : Equiv.Perm (Space p B),
      (∑ w : Space p B, flag (¬ ∀ i : Fin B, p ∣ (p-(e w).1.val) + i.val ↔
        (w.2 i).val = i.val)) * (p:ℝ)^2 ≤
      (B:ℝ) * (B-1:ℝ) * Fintype.card (Space p B) := by
  let a : Fin B → Fin p := fun i => ⟨i.val, i.isLt.trans_le hp⟩
  have inj : Function.Injective a := fun _ _ h => Fin.ext (congrArg (@Fin.val p) h)
  obtain ⟨e,_,he⟩ := couple a inj univ
  refine ⟨e,?_⟩
  simp only [fails,mem_univ,forall_const,card_univ,Fintype.card_fin] at he
  have h (i : Fin B) (r : Fin p) : p ∣ (p-r.val) + i.val ↔ r = a i :=
    offset (i.isLt.trans_le hp)
  have hv (i : Fin B) (r : Fin p) : r.val = i.val ↔ r = a i :=
    ⟨fun heq => Fin.ext heq,fun heq => congrArg Fin.val heq⟩
  simp_rw [h,hv]
  exact he
end
end Liouville.Residues
