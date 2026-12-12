import Liouville.TestOrbits
namespace Liouville
open Finset Residues Residues.Cyclic
noncomputable section

def realign (b T U : ℕ) (v : ℕ → ℕ → ℝ) (t : ℕ) :=
  let m := t/U*U-b
  v (m/T) (m%T+t%U)

theorem realign_read {b T U : ℕ} (v : ℕ → ℕ → ℝ) (hu : 0 < U) (j i : ℕ)
    (hi : U ≤ i) (ht : i < T) : realign b T U v (b+T*j+i) = v j i := by
  let t := b+T*j+i
  have h0 : t/U*U+t%U = t := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h1 := Nat.mod_lt t hu
  have h2 : t/U*U-b = i-t%U+T*j := by
    have : t = b+T*j+i := rfl
    omega
  have h3 : i-t%U < T := by omega
  change v ((t/U*U-b)/T) ((t/U*U-b)%T+t%U) = v j i
  rw [h2,Nat.add_mul_div_left _ _ (by omega : 0 < T),Nat.div_eq_of_lt h3,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h3,Nat.sub_add_cancel (by omega)]

theorem realign_tiles {O : OrbitClass} {v : ℕ → ℕ → ℝ} (hv : ∀ j, v j ∈ O.family)
    (b T : ℕ) {U : ℕ} (hu : 0 < U) : O.onTiles U (realign b T U v) := by
  intro q
  let m := q*U-b
  refine ⟨_,O.progression _ (hv (m/T)) (m%T) 1 one_pos,?_⟩
  intro i hi
  unfold realign
  rw [Nat.add_comm (q*U),Nat.add_mul_div_right _ _ hu,Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,one_mul]

theorem realign_cost {b T U : ℕ} {Q : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (hq : ∀ t, |Q t| ≤ 1) (hv : ∀ j t, |v j t| ≤ 1) (hu : 0 < U) (j : ℕ) :
    ∑ i ∈ range T, |Q (b+T*j+i)-realign b T U v (b+T*j+i)| ≤
      (∑ i ∈ range T, |Q (b+T*j+i)-v j i|) + 2*U := by
  have hb (i : ℕ) (hi : i ∈ range T) :
      |Q (b+T*j+i)-realign b T U v (b+T*j+i)| ≤
        |Q (b+T*j+i)-v j i| + (if i < U then 2 else 0) := by
    split
    · exact ((abs_sub _ _).trans (add_le_add (hq _) (show |realign b T U v (b+T*j+i)| ≤ 1
        from hv _ _))).trans (by linarith [abs_nonneg (Q (b+T*j+i)-v j i)])
    · rename_i h
      rw [realign_read v hu j i (le_of_not_gt h) (mem_range.mp hi),add_zero]
  apply (sum_le_sum hb).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm (2:ℝ)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have hs : (range T).filter (fun i => i < U) ⊆ range U :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  exact_mod_cast (by simpa using card_le_card hs)

end
end Liouville
