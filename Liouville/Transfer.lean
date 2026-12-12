import Liouville.Harmonic

namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {B : ℕ}

def actualBlock (p : I → ℕ) (B n : ℕ) (i : Fin B) (j : I) := p j ∣ n + i.val
def randomBlock (p : I → ℕ) (B : ℕ) (w : Joint p B) (i : Fin B) (j : I) :=
  ((w j).2 i).val = i.val

def loss (p : I → ℕ) (B : ℕ) := ∑ j, (B:ℝ) * (B-1:ℝ) / (p j:ℝ)^2

omit [DecidableEq I] in
theorem periodic_block (p : I → ℕ) (n : ℕ) :
    actualBlock p B (n + ∏ j, p j) = actualBlock p B n := by
  funext i j
  unfold actualBlock
  rw [Nat.add_right_comm,← Nat.dvd_add_iff_left (dvd_prod_of_mem p (mem_univ j))]

theorem period_sum (p : I → ℕ) (hp : ∀ j, 0 < p j)
    (E : Joint p B ≃ Fin (∏ j, p j) × (Fin B → Rows p))
    (f : ℕ → ℝ) (hf : ∀ n, f (n + ∏ j, p j) = f n)
    (m : ℝ) (hm : ∑ i ∈ range (∏ j, p j), f i = (∏ j, p j : ℕ) * m) :
    ∑ w, f ((∏ j, p j) - (E w).1.val) = Fintype.card (Joint p B) * m := by
  let P := ∏ j, p j
  have hP : 0 < P := prod_pos (fun i _ => hp i)
  have h : (∑ i : Fin P, f (P-i.val)) = (P:ℝ) * m := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (P-i))]
    have he : (∑ i ∈ range P, f (P-i)) = ∑ i ∈ range P, f (P-1-i+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      congr 1; omega
    rw [he,sum_range_reflect (fun i => f (i+1))]
    have hs := sum_range_succ' f P
    rw [sum_range_succ,show f P = f 0 by simpa [P] using hf 0] at hs
    change ∑ i ∈ range P, f i = (P:ℝ)*m at hm
    linarith
  rw [Equiv.sum_comp E (fun x => f (P-x.1.val)), Fintype.sum_prod_type,
    Fintype.card_congr E, Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  rw [h]
  unfold P
  ring

def mass (X Y : ℕ) := ∑ i ∈ Ico X Y, 1/((i:ℝ)+1)
def weightedSum (X Y : ℕ) (f : ℕ → ℝ) := ∑ i ∈ Ico X Y, (1/((i:ℝ)+1))*f (i+1)

/-- Test transfer for bounded functions of all divisibility decisions. -/
theorem transfer (p : I → ℕ) (hp : ∀ j, 0 < p j)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hb : ∀ j, B ≤ p j)
    (F : (Fin B → I → Prop) → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (u : ℝ) (hu : ∑ w : Joint p B, F (randomBlock p B w) ≤ u * Fintype.card (Joint p B))
    (X Y : ℕ) :
    weightedSum X Y (fun n => F (actualBlock p B n)) ≤
      mass X Y * (u + loss p B) + (1/((X:ℝ)+1)) * (∏ j, p j : ℕ) := by
  obtain ⟨E,hE⟩ := complete_period p B hp hc hb
  let P := ∏ j, p j
  have hP : 0 < P := prod_pos (fun i _ => hp i)
  have hPr : 0 < (P:ℝ) := by exact_mod_cast hP
  let f := fun n => F (actualBlock p B n)
  have hf (n : ℕ) : f (n+P) = f n := by unfold f P; rw [periodic_block]
  let m := (∑ i ∈ range P, f i) / (P:ℝ)
  have hm : ∑ i ∈ range P, f i = P*m := (mul_div_cancel₀ _ hPr.ne').symm
  have h0 : 0 ≤ m := div_nonneg (sum_nonneg (fun i _ => (hF _).1)) hPr.le
  have h1 : m ≤ 1 := by
    apply (div_le_iff₀ hPr).mpr
    simpa using (sum_le_card_nsmul (range P) f 1 (fun i _ => (hF _).2))
  have ht := harmonic_window hP hf m hm (fun i => abs_le.mpr
    ⟨by linarith [(show 0 ≤ f i from (hF _).1)], by linarith [(show f i ≤ 1 from (hF _).2)]⟩) X Y
  have he (w : Joint p B) : f (P-(E w).1.val) ≤ F (randomBlock p B w) +
      flag (¬ ∀ j, ∀ i : Fin B, p j ∣ P - (E w).1.val + i.val ↔ ((w j).2 i).val = i.val) := by
    unfold flag
    split
    · exact (hF _).2.trans (le_add_of_nonneg_left (hF _).1)
    · rename_i hh
      have eq : actualBlock p B (P-(E w).1.val) = randomBlock p B w :=
        funext fun i => funext fun j => propext (not_not.mp hh j i)
      simp [f,eq]
  have hs := sum_le_sum (s := univ) (fun w _ => he w)
  rw [sum_add_distrib,period_sum p hp E f hf m hm] at hs
  have hcard : 0 < (Fintype.card (Joint p B):ℝ) := by
    letI : Nonempty (Joint p B) := ⟨fun j => (⟨0,hp j⟩,fun _ => ⟨0,hp j⟩)⟩
    exact_mod_cast Fintype.card_pos
  have hm' : m ≤ u + loss p B := by
    apply le_of_mul_le_mul_right _ hcard
    rw [add_mul,mul_comm m]
    exact hs.trans (add_le_add hu hE)
  have hw : 0 ≤ mass X Y := sum_nonneg (fun _ _ => by positivity)
  change |weightedSum X Y f - mass X Y*m| ≤ _ at ht
  exact (sub_le_iff_le_add'.mp (abs_le.mp ht).2).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hm' hw) _)
end
end Liouville.Residues
