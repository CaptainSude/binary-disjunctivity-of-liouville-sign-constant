import Liouville.TileForms
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {N k M W T : ℕ} [NeZero N]

def inside (k T a q : ℕ) := ∀ i : Fin k, a+i.val*q < T
instance (k T a q : ℕ) : Decidable (inside k T a q) := by unfold inside; infer_instance

def piece (T : ℕ) (b : Fin k → ℕ → ℝ) (a q : ℕ) :=
  if inside k T a q then ∏ i, b i (a+i.val*q) else 0

theorem read_piece (hk : 0 < k) (hn : T+k*(2*M) ≤ N) {q : ℕ} (hq : q ≤ 2*M)
    (b : Fin k → ℕ → ℝ) (x : ZMod N) :
    (∏ i, pad T (b i) (x+(i.val:ZMod N)*(q:ZMod N))) = pad T (fun a => piece T b a q) x := by
  by_cases hx : x.val < T
  · have e (i : Fin k) : (x+(i.val:ZMod N)*(q:ZMod N)).val = x.val+i.val*q := by
      have h := Nat.mul_le_mul i.isLt.le hq
      simpa using ZMod.val_natCast_of_lt (show x.val+i.val*q < N by omega)
    simp only [pad,e,if_pos hx,piece]
    split
    next h => exact prod_congr rfl fun i _ => if_pos (h i)
    next h =>
      unfold inside at h
      push_neg at h
      obtain ⟨i,hi⟩ := h
      exact prod_eq_zero (mem_univ i) (if_neg (not_lt.mpr hi))
  · rw [pad,if_neg hx]
    apply prod_eq_zero (mem_univ (⟨0,hk⟩ : Fin k))
    simp [pad,hx]

def steps (M W : ℕ) (N : ℕ) := (reduced M W).image (fun r => ((M+1+r:ℕ):ZMod N))

def cut (M W : ℕ) (q : ZMod N) : ℝ := if q ∈ steps M W N then 1 else 0

omit [NeZero N] in
theorem cut_unit (M W : ℕ) (q : ZMod N) : |cut M W q| ≤ 1 := by
  unfold cut
  split <;> simp

def tileSum (T M W : ℕ) (b : Fin k → ℕ → ℝ) :=
  ∑ r ∈ reduced M W, ∑ a ∈ range T, piece T b a (M+1+r)

theorem tile_embed (hk : 0 < k) (hn : T+k*(2*M) ≤ N) (ht : 0 < T)
    (W : ℕ) (b : Fin k → ℕ → ℝ) :
    progression (cut M W : ZMod N → ℝ) (fun i => pad T (b i)) = tileSum T M W b / N / N := by
  have hq (r : ℕ) (hr : r ∈ reduced M W) : M+1+r ≤ 2*M := by
    have := mem_range.mp (mem_filter.mp hr).1
    omega
  have hm : 2*M < N := by have := Nat.le_mul_of_pos_left (2*M) hk; omega
  unfold progression
  change (∑ q : ZMod N, (∑ x : ZMod N, cut M W q * ∏ i, pad T (b i)
    (x+(i.val:ZMod N)*q)) / Fintype.card (ZMod N)) / Fintype.card (ZMod N) = _
  rw [ZMod.card,← sum_div]
  congr 2
  simp only [← mul_sum]
  simp only [cut,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold steps tileSum
  rw [sum_image]
  · apply sum_congr rfl
    intro r hr
    simp only [Nat.cast_add,Nat.cast_one]
    have h := read_piece hk hn (hq r hr) b (N := N)
    push_cast at h
    simp_rw [h]
    exact sum_pad (by omega) _
  · intro r hr s hs he
    have e := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt ((hq r hr).trans_lt hm),
      ZMod.val_natCast_of_lt ((hq s hs).trans_lt hm)] at e
    omega

end
end Liouville.Residues.Cyclic
