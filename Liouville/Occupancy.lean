import Liouville.CountTest

namespace Liouville.Residues
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℕ}

def zeros (x : Rows p) : Finset I := univ.filter fun i => (x i).val = 0
def mark (x : Rows p) (i : I) : ℝ := if (x i).val = 0 then 1 else 0
def level (x : Rows p) (j : ℕ) : ℝ := if (zeros x).card = j then 1 else 0

theorem rowMean_formula (p : I → ℕ) (j : ℕ) :
    rowMean p j 0 = (∑ x : Rows p, level x j) / Fintype.card (Rows p) := by
  unfold rowMean
  congr 1
  apply sum_congr rfl
  intro x _
  unfold event flag level zeros
  congr 1
  congr 2
  ext k
  simp

def flipAt (p : I → ℕ) (i : I) : Equiv.Perm (Rows p × Fin (p i)) :=
  Function.Involutive.toPerm (fun w => (Function.update w.1 i w.2,w.1 i))
    (by intro w; simp)

theorem force (hp : ∀ i, 0 < p i) (i : I) (f : Rows p → ℝ) :
    ∑ x : Rows p, f (Function.update x i ⟨0,hp i⟩) =
      (p i:ℝ) * ∑ x : Rows p, mark x i * f x := by
  let z : Fin (p i) := ⟨0,hp i⟩
  have he := Equiv.sum_comp (flipAt p i)
    (fun w : Rows p × Fin (p i) => mark w.1 i * f w.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have hs (x : Rows p) : (∑ a : Fin (p i), mark (Function.update x i a) i *
      f (Function.update x i a)) = f (Function.update x i z) := by
    rw [sum_eq_single z]
    · simp [mark,z]
    · intro b _ hb
      have hn : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [mark,hn]
    · simp
  change (∑ x : Rows p, ∑ a : Fin (p i), mark (Function.update x i a) i *
      f (Function.update x i a)) = _ at he
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at he
  exact he

theorem insert_zero (hp : ∀ i, 0 < p i) (i : I) (x : Rows p) :
    zeros (Function.update x i ⟨0,hp i⟩) = insert i (zeros x) := by
  ext k
  by_cases h : k = i
  · subst k; simp [zeros]
  · simp [zeros,h]

theorem level_step (hp : ∀ i, 0 < p i) (i : I) (j : ℕ) (x : Rows p) :
    level (Function.update x i ⟨0,hp i⟩) (j+1) =
    (1-mark x i) * level x j + mark x i * level x (j+1) := by
  unfold level mark
  rw [insert_zero hp]
  by_cases h : (x i).val = 0
  · have hi : i ∈ zeros x := by simp [zeros,h]
    rw [insert_eq_of_mem hi]
    simp [h]
  · have hi : i ∉ zeros x := by simp [zeros,h]
    simp [card_insert_of_notMem hi,h]

omit [DecidableEq I] in
theorem count_marks (x : Rows p) (j : ℕ) :
    ∑ i, mark x i * level x j = j * level x j := by
  rw [← sum_mul]
  unfold mark level
  rw [sum_boole]
  split <;> simp_all [zeros]

theorem marginal (hp : ∀ i, 0 < p i) (i : I) :
    (∑ x : Rows p, mark x i) = (1/(p i:ℝ)) * Fintype.card (Rows p) := by
  have h := force hp i (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at h
  have hi : 0 < (p i:ℝ) := by exact_mod_cast hp i
  rw [div_mul_eq_mul_div,one_mul,eq_div_iff hi.ne',mul_comm]
  exact h.symm

def reciprocal (p : I → ℕ) := ∑ i, 1/(p i:ℝ)

theorem empty_lower (hp : ∀ i, 0 < p i) : 1 - reciprocal p ≤ rowMean p 0 0 := by
  letI : Nonempty (Rows p) := ⟨fun i => ⟨0,hp i⟩⟩
  have hn : 0 < (Fintype.card (Rows p):ℝ) := by exact_mod_cast Fintype.card_pos
  have h (x : Rows p) : 1 - ∑ i, mark x i ≤ level x 0 := by
    unfold mark level
    rw [sum_boole]
    change 1 - ((zeros x).card:ℝ) ≤ _
    split
    · rename_i he; simp [he]
    · rename_i he
      have hpos : 1 ≤ ((zeros x).card:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      linarith
  have hs := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_sub_distrib,sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  simp_rw [marginal hp,← sum_mul] at hs
  rw [rowMean_formula,le_div_iff₀ hn,sub_mul,one_mul]
  exact hs

def joint (p : I → ℕ) (j : ℕ) (i : I) := ∑ x : Rows p, mark x i * level x j
def ways (p : I → ℕ) (j : ℕ) := ∑ x : Rows p, level x j

theorem sum_joint (p : I → ℕ) (j : ℕ) : ∑ i, joint p j i = j * ways p j := by
  unfold joint ways
  rw [sum_comm]
  simp_rw [count_marks,← mul_sum]

theorem joint_nn (p : I → ℕ) (j : ℕ) (i : I) : 0 ≤ joint p j i := by
  apply sum_nonneg
  intro x _
  unfold mark level
  split_ifs <;> norm_num

theorem balance (hp : ∀ i, 0 < p i) (i : I) (j : ℕ) :
    joint p (j+1) i = (1/(p i:ℝ)) * (ways p j - joint p j i + joint p (j+1) i) := by
  have h := force hp i (fun x => level x (j+1))
  simp only [level_step hp,sub_mul,one_mul,sum_add_distrib,sum_sub_distrib] at h
  have hi : 0 < (p i:ℝ) := by exact_mod_cast hp i
  rw [div_mul_eq_mul_div,one_mul,eq_div_iff hi.ne',mul_comm]
  exact h.symm

theorem joint_loss (p : I → ℕ) (j : ℕ) {δ : ℝ} (small : ∀ i, 1/(p i:ℝ) ≤ δ) :
    ∑ i, 1/(p i:ℝ) * joint p j i ≤ δ * (j * ways p j) := by
  rw [← sum_joint,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (small i) (joint_nn p j i)

theorem recurrence (hp : ∀ i, 0 < p i) (j : ℕ) {δ : ℝ} (small : ∀ i, 1/(p i:ℝ) ≤ δ) :
    (reciprocal p - δ*j) * rowMean p j 0 ≤ ((j:ℝ)+1) * rowMean p (j+1) 0 ∧
    (1-δ) * (((j:ℝ)+1) * rowMean p (j+1) 0) ≤ reciprocal p * rowMean p j 0 := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => balance hp i j)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,
    sum_joint,Nat.cast_add,Nat.cast_one] at h
  have nn (r : ℕ) : 0 ≤ ∑ i, 1/(p i:ℝ) * joint p r i :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (joint_nn p r i)
  have hu := joint_loss p (j+1) small
  rw [Nat.cast_add,Nat.cast_one] at hu
  rw [rowMean_formula,rowMean_formula,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc]
  change (_ * ways p j / _ ≤ _ * ways p (j+1) / _) ∧
    (_ * (_ * ways p (j+1)) / _ ≤ _ * ways p j / _)
  unfold reciprocal
  constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
    linarith [nn j,nn (j+1),joint_loss p j small]

def floorMass (j : ℕ) : ℝ := (1/4:ℝ)^(j+1) / j.factorial

theorem floorMass_pos (j : ℕ) : 0 < floorMass j := by
  unfold floorMass
  exact div_pos (by positivity) (by exact_mod_cast Nat.factorial_pos j)

theorem fixed_lower (hp : ∀ i, 0 < p i) (lo : 1/2 ≤ reciprocal p)
    (hi : reciprocal p ≤ 3/4) (j : ℕ) (big : ∀ i, 4*j ≤ p i) :
    floorMass j ≤ rowMean p j 0 := by
  induction j with
  | zero =>
    have h := empty_lower hp
    norm_num [floorMass]
    linarith
  | succ j ih =>
    have he := ih (fun i => by have := big i; omega)
    let δ : ℝ := 1/(4*((j:ℝ)+1))
    have hs (i : I) : 1/(p i:ℝ) ≤ δ := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast big i
    have hd : δ*j ≤ 1/4 := by
      unfold δ
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ha : (1/4:ℝ) * floorMass j ≤ ((j:ℝ)+1) * rowMean p (j+1) 0 :=
      (mul_le_mul (by linarith : (1/4:ℝ) ≤ reciprocal p - δ*j) he
        (floorMass_pos j).le (by linarith)).trans (recurrence hp j hs).1
    have hf : ((j:ℝ)+1)*floorMass (j+1) = (1/4:ℝ)*floorMass j := by
      unfold floorMass
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ _ (j+1)]
      have hfac : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
      field_simp
    exact le_of_mul_le_mul_left (hf.le.trans ha) (by positivity)
end
end Liouville.Residues
