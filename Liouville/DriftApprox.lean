import Liouville.DriftLabels
namespace Liouville.Collision
open Finset
noncomputable section

variable {b N : ℕ}

theorem same_box (v : Fin b → ℝ) (hN : 0 < N) :
    ∃ j k : Fin (N^b+1), k < j ∧ ∀ i, |Int.fract (j.val*v i) - Int.fract (k.val*v i)| ≤ 1/(N:ℝ) := by
  let f (j : Fin (N^b+1)) (i : Fin b) := Int.fract (j.val*v i)
  have hn (j i) : 0 ≤ (N:ℝ)*f j i := mul_nonneg (by positivity) (Int.fract_nonneg _)
  let box (j : Fin (N^b+1)) (i : Fin b) : Fin N := ⟨⌊(N:ℝ)*f j i⌋₊,
    (Nat.floor_lt (hn j i)).mpr (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))⟩
  obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by
    simp only [Fintype.card_fin,Fintype.card_fun]; omega)
  have hd (i : Fin b) : |f j i - f k i| ≤ 1/(N:ℝ) := by
    have hh : ⌊(N:ℝ)*f j i⌋₊ = ⌊(N:ℝ)*f k i⌋₊ := congrArg Fin.val (congrFun he i)
    have ha := Nat.floor_le (hn j i)
    have hb := Nat.lt_floor_add_one ((N:ℝ)*f j i)
    rw [hh] at ha hb
    rw [abs_le]
    constructor
    · rw [← neg_div,div_le_iff₀ (by positivity)]
      linarith [Nat.lt_floor_add_one ((N:ℝ)*f k i)]
    rw [le_div_iff₀ (by positivity)]
    linarith [Nat.floor_le (hn k i)]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨k,j,h,fun i => (abs_sub_comm _ _).le.trans (hd i)⟩
  exact ⟨j,k,h,hd⟩

theorem direction_character (v : Fin b → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (hu : ∃ i, |v i| = 1) (hN : 2 ≤ N) :
    ∃ (q : ℝ) (m : Fin b → ℤ), 1 ≤ q ∧ q ≤ (N:ℝ)^b ∧ m ≠ 0 ∧
      (∀ i, |(m i:ℝ)| ≤ (N:ℝ)^b+1) ∧ ∀ i, |(m i:ℝ)-q*v i| ≤ 1/(N:ℝ) := by
  obtain ⟨j,k,hjk,hd⟩ := same_box v (by omega : 0 < N)
  let q : ℝ := j.val - (k.val:ℝ)
  let m := fun i => ⌊j.val*v i⌋ - ⌊k.val*v i⌋
  have hq : 1 ≤ q := by
    unfold q
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+k.val ≤ j.val by omega)
  have hb : q ≤ (N:ℝ)^b := by
    unfold q
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast (show j.val ≤ N^b by omega))
  have he (i) : |(m i:ℝ)-q*v i| ≤ 1/(N:ℝ) := by
    rw [abs_sub_comm]
    apply le_trans _ (hd i)
    unfold m q
    rw [Int.cast_sub,← Int.self_sub_floor,← Int.self_sub_floor]
    exact le_of_eq (by congr 1; ring)
  have h1 : 1/(N:ℝ) < 1 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨q,m,hq,hb,?_,?_,he⟩
  · intro hz
    obtain ⟨i,hi⟩ := hu
    have hh := he i
    rw [hz,Pi.zero_apply,Int.cast_zero,zero_sub,abs_neg,abs_mul,hi,mul_one] at hh
    linarith [le_abs_self q]
  intro i
  have ht := abs_sub_abs_le_abs_sub (m i:ℝ) (q*v i)
  rw [abs_mul,abs_of_pos (by linarith : 0 < q)] at ht
  linarith [he i,mul_le_of_le_one_right (by linarith : 0 ≤ q) (hv i)]

end
end Liouville.Collision
