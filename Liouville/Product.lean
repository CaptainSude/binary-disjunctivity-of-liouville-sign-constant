import Liouville.Residues

namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem lift_sum (T : I → Type) [∀ i, Fintype (T i)] (i : I)
    (f : T i → ℝ) (d : ℝ) (h : ∑ x, f x ≤ d * Fintype.card (T i)) :
    (∑ w : ∀ j, T j, f (w i)) ≤ d * Fintype.card (∀ j, T j) := by
  let e := Equiv.piSplitAt i T
  change (∑ w, f (e w).1) ≤ _
  rw [Equiv.sum_comp e (fun x => f x.1), Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by apply le_of_eq; ring)

abbrev Joint (p : I → ℕ) (B : ℕ) := ∀ j, Space (p j) B

def hit (p : ℕ) (B : ℕ) (w v : Space p B) : Prop :=
  ∀ i : Fin B, p ∣ (p-v.1.val) + i.val ↔ (w.2 i).val = i.val

omit [DecidableEq I] in
theorem union_flag (P : I → Prop) :
    flag (¬ ∀ i, P i) ≤ ∑ i, flag (¬ P i) := by
  by_cases h : ∀ i, P i
  · simp [flag,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have he : flag (¬ ∀ i, P i) = flag (¬ P i) := by simp [flag,h,hi]
    rw [he]
    exact single_le_sum (fun j _ => nn (¬ P j)) (mem_univ i)

/-- Simultaneous coupling for a finite family of independent uniform residues.
Every divisibility test on the entire block agrees outside the exceptional set. -/
theorem band (p : I → ℕ) (B : ℕ) (hp : ∀ j, 0 < p j) (hb : ∀ j, B ≤ p j) :
    ∃ e : Equiv.Perm (Joint p B),
      (∑ w : Joint p B, flag (¬ ∀ j, hit (p j) B (w j) (e w j))) ≤
      (∑ j, (B:ℝ) * (B-1:ℝ) / (p j:ℝ)^2) * Fintype.card (Joint p B) := by
  choose e he using fun j => prime_block (hb j)
  refine ⟨Equiv.piCongrRight e,?_⟩
  refine (sum_le_sum (s := univ) (fun (w : Joint p B) _ =>
    union_flag (fun j => hit (p j) B (w j) (e j (w j))))).trans ?_
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  apply lift_sum (fun i => Space (p i) B) j (fun x => flag (¬ hit (p j) B x (e j x)))
  rw [div_mul_eq_mul_div]
  have hpos : 0 < (p j:ℝ) := by exact_mod_cast hp j
  exact (le_div_iff₀ (pow_pos hpos 2)).mpr (he j)

end
end Liouville.Residues

namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {B : ℕ}

abbrev Rows (p : I → ℕ) := ∀ j, Fin (p j)

def rearrange (p : I → ℕ) (B : ℕ) : Joint p B ≃ Rows p × (Fin B → Rows p) where
  toFun w := (fun j => (w j).1, fun i j => (w j).2 i)
  invFun x := fun j => (x.1 j, fun i => x.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem row_cancel {T : Type} [Fintype T] (i : Fin B) (s : Finset (Fin B))
    (hi : i ∉ s) (f : Fin B → T → ℝ) (hc : ∑ x, f i x = 0) (a : Fin B → ℝ) :
    (∑ w : Fin B → T, f i (w i) * ∏ r ∈ s, (1+a r*f r (w r))) = 0 := by
  let e := Equiv.piSplitAt i (fun _ => T)
  rw [← Equiv.sum_comp e.symm (fun w => f i (w i) * ∏ r ∈ s, (1+a r*f r (w r))),
    Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro y _
  let g (r : Fin B) := if h : r ≠ i then 1+a r * f r (y ⟨r,h⟩) else 0
  have eq (x : T) : (∏ r ∈ s, (1+a r * f r (e.symm (x,y) r))) = ∏ r ∈ s, g r := by
    apply prod_congr rfl
    intro r hr
    have hn : r ≠ i := by rintro rfl; contradiction
    simp [e,g,Equiv.piSplitAt,hn]
  simp_rw [eq]
  rw [← sum_mul]
  simp [e,Equiv.piSplitAt,hc]

/-- The exact centered-product condition required by Block.independent on the
uniform sample space. Each site may use any centered function of its row. -/
theorem independent_rows (p : I → ℕ) (i : Fin B) (s : Finset (Fin B))
    (hi : i ∉ s) (f : Fin B → Rows p → ℝ) (hc : ∑ x, f i x = 0) (a : Fin B → ℝ) :
    (∑ w : Joint p B, f i (fun j => (w j).2 i) *
      ∏ r ∈ s, (1+a r*f r (fun j => (w j).2 r))) = 0 := by
  rw [← Equiv.sum_comp (rearrange p B).symm (fun w => f i (fun j => (w j).2 i) *
      ∏ r ∈ s, (1+a r*f r (fun j => (w j).2 r))), Fintype.sum_prod_type]
  exact sum_eq_zero (fun _ _ => row_cancel i s hi f hc a)
end
end Liouville.Residues

namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def residues (p : I → ℕ) (hp : ∀ i, 0 < p i) (x : Fin (∏ i, p i)) : Rows p :=
  fun i => ⟨x.val % p i, Nat.mod_lt _ (hp i)⟩

theorem crt (p : I → ℕ) (hp : ∀ i, 0 < p i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) :
    Function.Bijective (residues p hp) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Rows,Fintype.card_pi]⟩
  intro x y h
  have hd : (∏ i, (p i:ℤ)) ∣ (y.val:ℤ) - x.val := by
    apply Finset.prod_dvd_of_coprime
    · exact fun i _ j _ hij => (hc i j hij).isCoprime
    · intro i _
      have he : x.val ≡ y.val [MOD p i] := congrArg Fin.val (congrFun h i)
      exact he.dvd
  rw [← Nat.cast_prod] at hd
  exact Fin.ext ((Nat.modEq_iff_dvd.mpr hd).eq_of_lt_of_lt x.isLt y.isLt)

def period (p : I → ℕ) (hp : ∀ i, 0 < p i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) :=
  Equiv.ofBijective _ (crt p hp hc)

omit [DecidableEq I] in
theorem actual (p : I → ℕ) (hp : ∀ i, 0 < p i)
    (x : Fin (∏ i, p i)) (j : I) (i : ℕ) :
    p j ∣ (∏ k, p k) - x.val + i ↔
    p j ∣ p j - (residues p hp x j).val + i := by
  let r := residues p hp x j
  have hx : x.val ≡ r.val [MOD p j] := by
    change x.val % p j = r.val % p j
    rw [Nat.mod_eq_of_lt r.isLt]
    rfl
  have h : (∏ k, p k) - x.val ≡ p j - r.val [MOD p j] := by
    apply Nat.ModEq.add_right_cancel hx
    rw [Nat.sub_add_cancel x.isLt.le, Nat.sub_add_cancel r.isLt.le]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_prod_of_mem p (mem_univ j))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h₁ => (h.add_right i).symm.trans h₁,fun h₂ => (h.add_right i).trans h₂⟩
end
end Liouville.Residues

namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The first output is a uniform index x of an integer P-x in [1,P].
The input rows are independent. The equivalence certifies both marginals. -/
theorem complete_period (p : I → ℕ) (B : ℕ) (hp : ∀ j, 0 < p j)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hb : ∀ j, B ≤ p j) :
    ∃ E : Joint p B ≃ Fin (∏ j, p j) × (Fin B → Rows p),
      (∑ w : Joint p B, flag (¬ ∀ j, ∀ i : Fin B,
        p j ∣ (∏ k, p k) - (E w).1.val + i.val ↔ ((w j).2 i).val = i.val)) ≤
      (∑ j, (B:ℝ) * (B-1:ℝ) / (p j:ℝ)^2) * Fintype.card (Joint p B) := by
  obtain ⟨e,he⟩ := band p B hp hb
  let d := period p hp hc
  let E := (e.trans (rearrange p B)).trans (Equiv.prodCongr d.symm (Equiv.refl _))
  refine ⟨E,?_⟩
  have h (w : Joint p B) : residues p hp (E w).1 = fun j => (e w j).1 :=
    d.apply_symm_apply (fun j => (e w j).1)
  simp_rw [actual p hp,h]
  exact he
end
end Liouville.Residues
