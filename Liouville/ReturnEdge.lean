import Liouville.ReturnDyadic
namespace Liouville.Sliding
open Residues Finset
noncomputable section
variable {x T B : ℕ} {e : ℝ}

def edge (T B n : ℕ) : ℝ := if T < n%T+B then 1 else 0

theorem edge_sum (ht : 0 < T) (n : ℕ) :
    ∑ i ∈ range T, edge T B (n+i) ≤ B := by
  let A := (range T).filter fun i => T < (n+i)%T+B
  have h : A.card ≤ (Ico (T-B) T).card := by
    apply card_le_card_of_injOn (fun i => (n+i)%T)
    · intro i hi
      exact mem_Ico.mpr ⟨by change T-B ≤ (n+i)%T; have : T < (n+i)%T+B := (mem_filter.mp hi).2; omega,Nat.mod_lt _ ht⟩
    intro i hi j hj he
    have hm : i ≡ j [MOD T] := Nat.ModEq.add_left_cancel' n he
    exact (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)).symm.trans
      (Eq.trans hm (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)))
  rw [Nat.card_Ico] at h
  simp only [edge,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show A.card ≤ B by omega)

theorem edge_mean (hx : 2 ≤ x) (ht : 0 < T) (he : 0 ≤ e)
    (hb : (B:ℝ) ≤ T*e) (hs : 1/((x:ℝ)+1)*T ≤ mass x (x^2)*e) :
    meanOn x (edge T B) ≤ e+e := by
  apply Cyclic.tile_harmonic hx ht he _ _ hs
  · intro i
    unfold edge
    split <;> norm_num
  intro j
  exact (edge_sum ht _).trans hb

end
end Liouville.Sliding
